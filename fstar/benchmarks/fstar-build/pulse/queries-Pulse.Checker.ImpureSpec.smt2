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
(set-option :smt.arith.nl false)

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

(declare-fun FStar.Char.char (Dummy_sort) Term)
(declare-fun FStar.List.Tot.Base.append (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.List.Tot.Base.append.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At (Universe Term Term Term) Term)
(declare-fun FStar.List.Tot.Base.op_At@tok (Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Inl (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inl_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inl_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inl_@v (Term) Term)
; Constructor
(declare-fun FStar.Pervasives.Inr (Universe Universe Term Term Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@0 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inr_@1 (Term) Universe)
; Projector
(declare-fun FStar.Pervasives.Inr_@a (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@b (Term) Term)
; Projector
(declare-fun FStar.Pervasives.Inr_@v (Term) Term)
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
(declare-fun FStar.Pervasives.Native.fst (Universe Universe Term Term Term) Term)
(declare-fun FStar.Pervasives.Native.fst@tok (Universe Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple2 (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple2@tok (Universe Universe) Term)
; Constructor
(declare-fun FStar.Pervasives.Native.tuple3 (Universe Universe Universe Term Term Term) Term)
; token
(declare-fun FStar.Pervasives.Native.tuple3@tok (Universe Universe Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
; Constructor
(declare-fun FStar.Pervasives.either (Universe Universe Term Term) Term)
; token
(declare-fun FStar.Pervasives.either@tok (Universe Universe) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Range.range_0 (Dummy_sort) Term)
(declare-fun FStar.Reflection.Const.squash_qn (Dummy_sort) Term)
(declare-fun FStar.Reflection.Typing.mk_binder (Term Term Term) Term)
(declare-fun FStar.Reflection.Typing.pp_name_t () Term)
(declare-fun FStar.Reflection.V2.Collect.collect_app_ln (Term) Term)
(declare-fun FStar.Reflection.V2.Collect.collect_app_ln_ (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.Reflection.V2.Collect.inspect_ln_unascribe (Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented (Fuel Term) Term)
(declare-fun FStar.Reflection.V2.Derived.mk_app (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Reflection.V2.Derived.mk_app.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.is_sealed (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.seal (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed (Universe Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed_ (Universe Term Term) Term)
(declare-fun FStar.Sealed.seal (Universe Term Term) Term)
(declare-fun FStar.Sealed.sealed (Universe Term) Term)
(declare-fun FStar.Stubs.Reflection.Types.binder () Term)
(declare-fun FStar.Stubs.Reflection.Types.bv () Term)
(declare-fun FStar.Stubs.Reflection.Types.comp () Term)
(declare-fun FStar.Stubs.Reflection.Types.ctx_uvar_and_subst () Term)
(declare-fun FStar.Stubs.Reflection.Types.fv () Term)
(declare-fun FStar.Stubs.Reflection.Types.name (Dummy_sort) Term)
(declare-fun FStar.Stubs.Reflection.Types.namedv () Term)
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
(declare-fun FStar.Stubs.Reflection.Types.typ () Term)
(declare-fun FStar.Stubs.Reflection.Types.universe () Term)
(declare-fun FStar.Stubs.Reflection.V2.Builtins.inspect_binder (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Builtins.inspect_fv (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Builtins.inspect_ln (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Builtins.pack_binder (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Builtins.pack_fv (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Builtins.pack_ln (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Char (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Char_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_False () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.C_False
(declare-fun FStar.Stubs.Reflection.V2.Data.C_False@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Int (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Int_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Range (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Range_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Real (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Real_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Reflect (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Reflect_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Reify () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.C_Reify
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Reify@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_String (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.C_String_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_True () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.C_True
(declare-fun FStar.Stubs.Reflection.V2.Data.C_True@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Unit () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.C_Unit
(declare-fun FStar.Stubs.Reflection.V2.Data.C_Unit@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbinder_view (Term Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@attrs (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@ppname (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@qual (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@sort (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Cons (Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Cons_@head (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Cons_@subpats (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Cons_@univs (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Constant (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Constant_@c (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term_@t (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Var (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Var_@ppname (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Pat_Var_@sort (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Equality () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Q_Equality
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Equality@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Explicit () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Q_Explicit
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Implicit () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Q_Implicit
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Meta (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Abs (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Abs_@body (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_App (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_App_@a (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_App_@hd (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Arrow (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Arrow_@bv (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Arrow_@c (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_AscribedC (Term Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@c (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@e (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@tac (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@use_eq (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_AscribedT (Term Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@e (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@t (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@tac (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@use_eq (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_BVar (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_BVar_@v (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Const (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Const_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_FVar (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Let (Term Term Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Let_@attrs (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Let_@b (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Let_@body (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Let_@def (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Let_@recf (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Match (Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Match_@brs (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Match_@ret (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Match_@scrutinee (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Refine (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Refine_@b (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Refine_@ref (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Type (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Type_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_UInst (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_UInst_@us (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_UInst_@v (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Unknown () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Tv_Unknown
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Unknown@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Unsupp () Term)
; data constructor proxy: FStar.Stubs.Reflection.V2.Data.Tv_Unsupp
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Unsupp@tok () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Uvar (Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Uvar_@_0 (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Uvar_@_1 (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Var (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Tv_Var_@v (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__attrs (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.aqualv () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.argv () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.binder_is_simple (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.binder_view () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.branch () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.notAscription (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.pattern () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.ppname_t () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.simple_binder () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.term_view () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.universes () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Unsupp (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Var (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.vconst () Term)
(declare-fun FStar.Stubs.Syntax.Syntax.match_returns_ascription () Term)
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
(declare-fun FStar.Tactics.NamedView.term () Term)
; Constructor
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial () Term)
; Constructor base
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
(declare-fun Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144 (Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.l_and (Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_BarBar (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.string () Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p (Term) Term)
(declare-fun Pulse.Elaborate.Pure.elab_qual_for_application (Term) Term)
(declare-fun Pulse.Reflection.Util.binder_of_t_q_s (Term Term Term) Term)
(declare-fun Pulse.Reflection.Util.emp_inames_lid (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.emp_lid (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.exists_lid (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.forall_lid (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.inames_lid (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.inv_lid (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.is_unreachable_lid (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.mk_abs_with_name (Term Term Term Term) Term)
(declare-fun Pulse.Reflection.Util.mk_abs_with_name_and_range (Term Term Term Term Term) Term)
(declare-fun Pulse.Reflection.Util.mk_exists (Term Term Term) Term)
(declare-fun Pulse.Reflection.Util.mk_forall (Term Term Term) Term)
(declare-fun Pulse.Reflection.Util.mk_pulse_lib_core_lid (Term) Term)
(declare-fun Pulse.Reflection.Util.mk_pulse_lib_forall_lid (Term) Term)
(declare-fun Pulse.Reflection.Util.mk_star (Term Term) Term)
(declare-fun Pulse.Reflection.Util.mk_with_pure (Term Term) Term)
(declare-fun Pulse.Reflection.Util.pulse_lib_core (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.pulse_lib_forall (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.pure_lid (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.slprop_lid (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.star_lid (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.tm_is_unreachable (Dummy_sort) Term)
(declare-fun Pulse.Reflection.Util.with_pure_lid (Dummy_sort) Term)
(declare-fun Pulse.RuntimeUtils.binder_range (Term) Term)
(declare-fun Pulse.RuntimeUtils.binder_set_range (Term Term) Term)
(declare-fun Pulse.RuntimeUtils.range () Term)
(declare-fun Pulse.RuntimeUtils.range_of_term (Term) Term)
(declare-fun Pulse.RuntimeUtils.set_range (Term Term) Term)
(declare-fun Pulse.RuntimeUtils.union_ranges (Term Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Implicit () Term)
; data constructor proxy: Pulse.Syntax.Base.Implicit
(declare-fun Pulse.Syntax.Base.Implicit@tok () Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Meta (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Meta_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Mkbinder (Term Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkbinder_@binder_attrs (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkbinder_@binder_ppname (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkbinder_@binder_ty (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Mkfv (Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkfv_@fv_name (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkfv_@fv_range (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Mkppname0 (Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkppname0_@name (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkppname0_@range (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.TcArg () Term)
; data constructor proxy: Pulse.Syntax.Base.TcArg
(declare-fun Pulse.Syntax.Base.TcArg@tok () Term)
(declare-fun Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname (Term) Term)
(declare-fun Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty (Term) Term)
(declare-fun Pulse.Syntax.Base.__proj__Mkfv__item__fv_name (Term) Term)
(declare-fun Pulse.Syntax.Base.__proj__Mkfv__item__fv_range (Term) Term)
(declare-fun Pulse.Syntax.Base.__proj__Mkppname0__item__name (Term) Term)
(declare-fun Pulse.Syntax.Base.__proj__Mkppname0__item__range (Term) Term)
(declare-fun Pulse.Syntax.Base.as_fv (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.binder () Term)
(declare-fun Pulse.Syntax.Base.binder_attrs_default (Universe Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.fv () Term)
(declare-fun Pulse.Syntax.Base.mk_binder_ppname (Term Term) Term)
(declare-fun Pulse.Syntax.Base.mk_binder_with_attrs (Term Term Term) Term)
(declare-fun Pulse.Syntax.Base.mk_ppname (Term Term) Term)
(declare-fun Pulse.Syntax.Base.ppname () Term)
; Constructor
(declare-fun Pulse.Syntax.Base.ppname0 () Term)
; Constructor
(declare-fun Pulse.Syntax.Base.qualifier () Term)
(declare-fun Pulse.Syntax.Base.range () Term)
(declare-fun Pulse.Syntax.Base.range_0 (Dummy_sort) Term)
(declare-fun Pulse.Syntax.Base.slprop () Term)
(declare-fun Pulse.Syntax.Base.term () Term)
(declare-fun Pulse.Syntax.Base.typ () Term)
(declare-fun Pulse.Syntax.Base.universe () Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_Emp () Term)
; data constructor proxy: Pulse.Syntax.Pure.Tm_Emp
(declare-fun Pulse.Syntax.Pure.Tm_Emp@tok () Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_EmpInames () Term)
; data constructor proxy: Pulse.Syntax.Pure.Tm_EmpInames
(declare-fun Pulse.Syntax.Pure.Tm_EmpInames@tok () Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_ExistsSL (Term Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_ExistsSL_@b (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_ExistsSL_@body (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_ExistsSL_@u (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_FStar (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_FStar_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_ForallSL (Term Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_ForallSL_@b (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_ForallSL_@body (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_ForallSL_@u (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_Inames () Term)
; data constructor proxy: Pulse.Syntax.Pure.Tm_Inames
(declare-fun Pulse.Syntax.Pure.Tm_Inames@tok () Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_Inv (Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_Inv_@iname (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_Inv_@p (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_IsUnreachable () Term)
; data constructor proxy: Pulse.Syntax.Pure.Tm_IsUnreachable
(declare-fun Pulse.Syntax.Pure.Tm_IsUnreachable@tok () Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_Pure (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_Pure_@p (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_SLProp () Term)
; data constructor proxy: Pulse.Syntax.Pure.Tm_SLProp
(declare-fun Pulse.Syntax.Pure.Tm_SLProp@tok () Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_Star (Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_Star_@l (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_Star_@r (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_Unknown () Term)
; data constructor proxy: Pulse.Syntax.Pure.Tm_Unknown
(declare-fun Pulse.Syntax.Pure.Tm_Unknown@tok () Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.Tm_WithPure (Term Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_WithPure_@body (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_WithPure_@n (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Pure.Tm_WithPure_@pred (Term) Term)
(declare-fun Pulse.Syntax.Pure.inspect_term (Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Syntax.Pure.inspect_term.fuel_instrumented (Fuel Term) Term)
(declare-fun Pulse.Syntax.Pure.is_view_of (Term Term) Term)
(declare-fun Pulse.Syntax.Pure.mk_squash (Term) Term)
(declare-fun Pulse.Syntax.Pure.pack_term_view (Term Term) Term)
(declare-fun Pulse.Syntax.Pure.pack_term_view_wr (Term Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Pure.term_view () Term)
(declare-fun Pulse.Syntax.Pure.tm_emp (Dummy_sort) Term)
(declare-fun Pulse.Syntax.Pure.tm_emp_inames (Dummy_sort) Term)
(declare-fun Pulse.Syntax.Pure.tm_exists_sl (Term Term Term) Term)
(declare-fun Pulse.Syntax.Pure.tm_forall_sl (Term Term Term) Term)
(declare-fun Pulse.Syntax.Pure.tm_fvar (Term) Term)
(declare-fun Pulse.Syntax.Pure.tm_inames (Dummy_sort) Term)
(declare-fun Pulse.Syntax.Pure.tm_inv (Term Term) Term)
(declare-fun Pulse.Syntax.Pure.tm_pure (Term) Term)
(declare-fun Pulse.Syntax.Pure.tm_pureapp (Term Term Term) Term)
(declare-fun Pulse.Syntax.Pure.tm_slprop (Dummy_sort) Term)
(declare-fun Pulse.Syntax.Pure.tm_star (Term Term) Term)
(declare-fun Pulse.Syntax.Pure.tm_unknown (Dummy_sort) Term)
(declare-fun Pulse.Syntax.Pure.tm_with_pure (Term Term Term) Term)
(declare-fun Pulse.Syntax.Pure.uu___is_Tm_ExistsSL (Term) Term)
(declare-fun Pulse.Syntax.Pure.uu___is_Tm_Pure (Term) Term)
(declare-fun Pulse.Syntax.Pure.uu___is_Tm_Star (Term) Term)
(declare-fun Pulse.Syntax.Pure.wr (Term Term) Term)
(declare-fun Pulse.Typing.Env.env () Term)
; projectee: 'a & 'b -> 'a
(declare-fun Tm_arrow_ce39e16b8bf09895882542d44037788d (Universe Universe) Term)
; l: Prims.list 'a -> acc: Prims.list 'a -> Prims.list 'a
(declare-fun Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 (Universe) Term)
(declare-fun Tm_refine_0eeb5b6339b7f297859793f1f752562c (Term) Term)
(declare-fun Tm_refine_29d72ba759bb35d182f146fcca2260a6 (Term) Term)
(declare-fun Tm_refine_47c09a37d635981afecac162f584abde (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659 (Term) Term)
(declare-fun Tm_refine_7e75d739e79b03c778243bc861740e44 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a8284b5e442b1496d78105f043903ddc () Term)
(declare-fun Tm_refine_df35b6bfe4d1f2974699760561354591 (Term) Term)
(declare-fun Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db (Term) Term)
; Discriminator definition
(define-fun is-FStar.Pervasives.Inl ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 448)
  (=
   __@x0
   (FStar.Pervasives.Inl
    (FStar.Pervasives.Inl_@0 __@x0)
    (FStar.Pervasives.Inl_@1 __@x0)
    (FStar.Pervasives.Inl_@a __@x0)
    (FStar.Pervasives.Inl_@b __@x0)
    (FStar.Pervasives.Inl_@v __@x0)))))
; Discriminator definition
(define-fun is-FStar.Pervasives.Inr ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 453)
  (=
   __@x0
   (FStar.Pervasives.Inr
    (FStar.Pervasives.Inr_@0 __@x0)
    (FStar.Pervasives.Inr_@1 __@x0)
    (FStar.Pervasives.Inr_@a __@x0)
    (FStar.Pervasives.Inr_@b __@x0)
    (FStar.Pervasives.Inr_@v __@x0)))))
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
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Char ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 142)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.C_Char (FStar.Stubs.Reflection.V2.Data.C_Char_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_False ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 118) (= __@x0 FStar.Stubs.Reflection.V2.Data.C_False)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Int ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 111)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.C_Int (FStar.Stubs.Reflection.V2.Data.C_Int_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Range ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 125)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.C_Range (FStar.Stubs.Reflection.V2.Data.C_Range_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Real ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 137)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.C_Real (FStar.Stubs.Reflection.V2.Data.C_Real_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Reflect ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.C_Reflect (FStar.Stubs.Reflection.V2.Data.C_Reflect_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Reify ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 130) (= __@x0 FStar.Stubs.Reflection.V2.Data.C_Reify)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_String ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 120)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.C_String (FStar.Stubs.Reflection.V2.Data.C_String_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_True ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 116) (= __@x0 FStar.Stubs.Reflection.V2.Data.C_True)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.C_Unit ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 FStar.Stubs.Reflection.V2.Data.C_Unit)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Mkbinder_view ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 317)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Mkbinder_view
    (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@sort __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@qual __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@attrs __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@ppname __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Pat_Cons ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 201)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Pat_Cons
    (FStar.Stubs.Reflection.V2.Data.Pat_Cons_@head __@x0)
    (FStar.Stubs.Reflection.V2.Data.Pat_Cons_@univs __@x0)
    (FStar.Stubs.Reflection.V2.Data.Pat_Cons_@subpats __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Pat_Constant ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 196)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Pat_Constant
    (FStar.Stubs.Reflection.V2.Data.Pat_Constant_@c __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 211)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term
    (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term_@t __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Pat_Var ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 206)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Pat_Var
    (FStar.Stubs.Reflection.V2.Data.Pat_Var_@sort __@x0)
    (FStar.Stubs.Reflection.V2.Data.Pat_Var_@ppname __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Equality ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 261) (= __@x0 FStar.Stubs.Reflection.V2.Data.Q_Equality)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Explicit ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 259) (= __@x0 FStar.Stubs.Reflection.V2.Data.Q_Explicit)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Implicit ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 257) (= __@x0 FStar.Stubs.Reflection.V2.Data.Q_Implicit)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Q_Meta ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 263)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.Q_Meta (FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Abs ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 447)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_Abs
    (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@body __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_App ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 442)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_App
    (FStar.Stubs.Reflection.V2.Data.Tv_App_@hd __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_App_@a __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Arrow ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 452)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_Arrow
    (FStar.Stubs.Reflection.V2.Data.Tv_Arrow_@bv __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_Arrow_@c __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_AscribedC ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 492)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC
    (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@e __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@c __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@tac __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@use_eq __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_AscribedT ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 487)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT
    (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@e __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@t __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@tac __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@use_eq __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_BVar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 427)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_BVar (FStar.Stubs.Reflection.V2.Data.Tv_BVar_@v __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Const ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 467)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_Const (FStar.Stubs.Reflection.V2.Data.Tv_Const_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_FVar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 432)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_FVar (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Let ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 477)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_Let
    (FStar.Stubs.Reflection.V2.Data.Tv_Let_@recf __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_Let_@attrs __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_Let_@b __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_Let_@def __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_Let_@body __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Match ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 482)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_Match
    (FStar.Stubs.Reflection.V2.Data.Tv_Match_@scrutinee __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_Match_@ret __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_Match_@brs __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Refine ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 462)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_Refine
    (FStar.Stubs.Reflection.V2.Data.Tv_Refine_@b __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_Refine_@ref __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Type ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 457)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_Type (FStar.Stubs.Reflection.V2.Data.Tv_Type_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_UInst ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 437)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_UInst
    (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@v __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@us __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Unknown ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 497) (= __@x0 FStar.Stubs.Reflection.V2.Data.Tv_Unknown)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Unsupp ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 499) (= __@x0 FStar.Stubs.Reflection.V2.Data.Tv_Unsupp)))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Uvar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 472)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Tv_Uvar
    (FStar.Stubs.Reflection.V2.Data.Tv_Uvar_@_0 __@x0)
    (FStar.Stubs.Reflection.V2.Data.Tv_Uvar_@_1 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Stubs.Reflection.V2.Data.Tv_Var ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 422)
  (= __@x0 (FStar.Stubs.Reflection.V2.Data.Tv_Var (FStar.Stubs.Reflection.V2.Data.Tv_Var_@v __@x0)))))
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
(define-fun is-Pulse.Syntax.Base.Implicit ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 153) (= __@x0 Pulse.Syntax.Base.Implicit)))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.Meta ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 157)
  (= __@x0 (Pulse.Syntax.Base.Meta (Pulse.Syntax.Base.Meta_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.Mkbinder ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 193)
  (=
   __@x0
   (Pulse.Syntax.Base.Mkbinder
    (Pulse.Syntax.Base.Mkbinder_@binder_ty __@x0)
    (Pulse.Syntax.Base.Mkbinder_@binder_ppname __@x0)
    (Pulse.Syntax.Base.Mkbinder_@binder_attrs __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.Mkfv ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 177)
  (=
   __@x0
   (Pulse.Syntax.Base.Mkfv
    (Pulse.Syntax.Base.Mkfv_@fv_name __@x0)
    (Pulse.Syntax.Base.Mkfv_@fv_range __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.Mkppname0 ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 107)
  (=
   __@x0
   (Pulse.Syntax.Base.Mkppname0
    (Pulse.Syntax.Base.Mkppname0_@name __@x0)
    (Pulse.Syntax.Base.Mkppname0_@range __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.TcArg ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 155) (= __@x0 Pulse.Syntax.Base.TcArg)))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_Emp ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 181) (= __@x0 Pulse.Syntax.Pure.Tm_Emp)))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_EmpInames ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 219) (= __@x0 Pulse.Syntax.Pure.Tm_EmpInames)))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_ExistsSL ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 195)
  (=
   __@x0
   (Pulse.Syntax.Pure.Tm_ExistsSL
    (Pulse.Syntax.Pure.Tm_ExistsSL_@u __@x0)
    (Pulse.Syntax.Pure.Tm_ExistsSL_@b __@x0)
    (Pulse.Syntax.Pure.Tm_ExistsSL_@body __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_FStar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 223)
  (= __@x0 (Pulse.Syntax.Pure.Tm_FStar (Pulse.Syntax.Pure.Tm_FStar_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_ForallSL ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 200)
  (=
   __@x0
   (Pulse.Syntax.Pure.Tm_ForallSL
    (Pulse.Syntax.Pure.Tm_ForallSL_@u __@x0)
    (Pulse.Syntax.Pure.Tm_ForallSL_@b __@x0)
    (Pulse.Syntax.Pure.Tm_ForallSL_@body __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_Inames ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 217) (= __@x0 Pulse.Syntax.Pure.Tm_Inames)))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_Inv ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 212)
  (=
   __@x0
   (Pulse.Syntax.Pure.Tm_Inv
    (Pulse.Syntax.Pure.Tm_Inv_@iname __@x0)
    (Pulse.Syntax.Pure.Tm_Inv_@p __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_IsUnreachable ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 183) (= __@x0 Pulse.Syntax.Pure.Tm_IsUnreachable)))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_Pure ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 185)
  (= __@x0 (Pulse.Syntax.Pure.Tm_Pure (Pulse.Syntax.Pure.Tm_Pure_@p __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_SLProp ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 210) (= __@x0 Pulse.Syntax.Pure.Tm_SLProp)))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_Star ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 190)
  (=
   __@x0
   (Pulse.Syntax.Pure.Tm_Star
    (Pulse.Syntax.Pure.Tm_Star_@l __@x0)
    (Pulse.Syntax.Pure.Tm_Star_@r __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_Unknown ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 221) (= __@x0 Pulse.Syntax.Pure.Tm_Unknown)))
; Discriminator definition
(define-fun is-Pulse.Syntax.Pure.Tm_WithPure ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 205)
  (=
   __@x0
   (Pulse.Syntax.Pure.Tm_WithPure
    (Pulse.Syntax.Pure.Tm_WithPure_@pred __@x0)
    (Pulse.Syntax.Pure.Tm_WithPure_@n __@x0)
    (Pulse.Syntax.Pure.Tm_WithPure_@body __@x0)))))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3)
     (FStar.List.Tot.Base.append.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Reflection.V2.Collect.collect_app_ln'; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(29,8-29,23); use=FStar.Reflection.V2.Collect.fst(29,8-29,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Reflection.V2.Collect.collect_app_ln_ @x0 @x1)
     (FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.Reflection.V2.Collect.collect_app_ln_ @x0 @x1))
    :qid @fuel_correspondence_FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented))
  :named @fuel_correspondence_FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Reflection.V2.Collect.inspect_ln_unascribe; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(22,8-22,28); use=FStar.Reflection.V2.Collect.fst(22,8-22,28)
  (forall ((@x0 Term))
   (! (=
     (FStar.Reflection.V2.Collect.inspect_ln_unascribe @x0)
     (FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented MaxFuel @x0))
    :pattern ((FStar.Reflection.V2.Collect.inspect_ln_unascribe @x0))
    :qid @fuel_correspondence_FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented))
  :named @fuel_correspondence_FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name FStar.Reflection.V2.Derived.mk_app; Namespace FStar.Reflection.V2.Derived
(assert
 (! ;; def=FStar.Reflection.V2.Derived.fst(91,8-91,14); use=FStar.Reflection.V2.Derived.fst(91,8-91,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Reflection.V2.Derived.mk_app @x0 @x1)
     (FStar.Reflection.V2.Derived.mk_app.fuel_instrumented MaxFuel @x0 @x1))
    :pattern ((FStar.Reflection.V2.Derived.mk_app @x0 @x1))
    :qid @fuel_correspondence_FStar.Reflection.V2.Derived.mk_app.fuel_instrumented))
  :named @fuel_correspondence_FStar.Reflection.V2.Derived.mk_app.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Syntax.Pure.inspect_term; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(403,8-403,20); use=Pulse.Syntax.Pure.fst(403,8-403,20)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Pure.inspect_term @x0)
     (Pulse.Syntax.Pure.inspect_term.fuel_instrumented MaxFuel @x0))
    :pattern ((Pulse.Syntax.Pure.inspect_term @x0))
    :qid @fuel_correspondence_Pulse.Syntax.Pure.inspect_term.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Syntax.Pure.inspect_term.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
  :named @fuel_irrelevance_FStar.List.Tot.Base.append.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Reflection.V2.Collect.collect_app_ln'; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(29,8-29,23); use=FStar.Reflection.V2.Collect.fst(29,8-29,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Reflection.V2.Collect.inspect_ln_unascribe; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(22,8-22,28); use=FStar.Reflection.V2.Collect.fst(22,8-22,28)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (=
     (FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented (SFuel @u0) @x1)
     (FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented ZFuel @x1))
    :pattern ((FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name FStar.Reflection.V2.Derived.mk_app; Namespace FStar.Reflection.V2.Derived
(assert
 (! ;; def=FStar.Reflection.V2.Derived.fst(91,8-91,14); use=FStar.Reflection.V2.Derived.fst(91,8-91,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Reflection.V2.Derived.mk_app.fuel_instrumented (SFuel @u0) @x1 @x2)
     (FStar.Reflection.V2.Derived.mk_app.fuel_instrumented ZFuel @x1 @x2))
    :pattern ((FStar.Reflection.V2.Derived.mk_app.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid @fuel_irrelevance_FStar.Reflection.V2.Derived.mk_app.fuel_instrumented))
  :named @fuel_irrelevance_FStar.Reflection.V2.Derived.mk_app.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Syntax.Pure.inspect_term; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(403,8-403,20); use=Pulse.Syntax.Pure.fst(403,8-403,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (=
     (Pulse.Syntax.Pure.inspect_term.fuel_instrumented (SFuel @u0) @x1)
     (Pulse.Syntax.Pure.inspect_term.fuel_instrumented ZFuel @x1))
    :pattern ((Pulse.Syntax.Pure.inspect_term.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Pulse.Syntax.Pure.inspect_term.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Syntax.Pure.inspect_term.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name FStar.Reflection.Typing.close_term_bs; Namespace FStar.Reflection.Typing
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.fst@tok @u0 @u1) @x2) @x3) @x4))
    :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
    :qid @kick_partial_app_2a39b34ef69d720d1741f4febcc0bb30))
  :named @kick_partial_app_2a39b34ef69d720d1741f4febcc0bb30))
; kick_partial_app
;;; Fact-ids: Name FStar.Tactics.V2.Derived.op_At; Namespace FStar.Tactics.V2.Derived
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3)
     (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.op_At@tok @u0) @x1) @x2) @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid @kick_partial_app_d846768c805ec64bea82a13212ce005f))
  :named @kick_partial_app_d846768c805ec64bea82a13212ce005f))
; interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u1))
     (and
      ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Prims.list @u1 @x2))
          (HasType @x4 (Prims.list @u1 @x2)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) (Prims.list @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17.1))
      (IsTotFun @x0)
      ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17.2))
      ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Prims.list @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u1)))
    :qid FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
  :named FStar.List.Tot.Base_interpretation_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
; interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ce39e16b8bf09895882542d44037788d @u1 @u2))
     (and
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_type @u1))
          (HasType @x4 (Tm_type @u2))
          (HasType @x5 (FStar.Pervasives.Native.tuple2 @u1 @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5) @x3))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x3) @x4) @x5))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.1))
      (IsTotFun @x0)
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.2))
      ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 (Tm_type @u1)) (HasType @x4 (Tm_type @u2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ce39e16b8bf09895882542d44037788d @u1 @u2)))
    :qid FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d))
  :named FStar.Pervasives.Native_interpretation_Tm_arrow_ce39e16b8bf09895882542d44037788d))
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
; Assumption: FStar.Pervasives.either__uu___haseq
;;; Fact-ids: Name FStar.Pervasives.either__uu___haseq; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (forall ((@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x2 (Tm_type @u0))
        (HasType @x3 (Tm_type @u1))
        (Valid (Prims.hasEq @u0 @x2))
        (Valid (Prims.hasEq @u1 @x3)))
       (Valid (Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3))))
      :pattern ((Prims.hasEq (U_max @u0 @u1) (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
      :qid assumption_FStar.Pervasives.either__uu___haseq.1))
    :qid assumption_FStar.Pervasives.either__uu___haseq))
  :named assumption_FStar.Pervasives.either__uu___haseq))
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
;;; Fact-ids: Name FStar.Char.char; Namespace FStar.Char
(assert
 (! ;; def=FStar.Char.fsti(33,4-33,8); use=FStar.Char.fsti(33,4-33,8)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Char.char @u0)))
    :pattern ((FStar.Char.char @u0))
    :qid constructor_distinct_FStar.Char.char))
  :named constructor_distinct_FStar.Char.char))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 448 (Term_constr_id (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inl))
  :named constructor_distinct_FStar.Pervasives.Inl))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 453 (Term_constr_id (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Pervasives.Inr))
  :named constructor_distinct_FStar.Pervasives.Inr))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(60,5-60,11); use=FStar.Pervasives.Native.fst(60,5-60,11)
  (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 146 (Term_constr_id (FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5)))
    :pattern ((FStar.Pervasives.Native.tuple3 @u0 @u1 @u2 @x3 @x4 @x5))
    :qid constructor_distinct_FStar.Pervasives.Native.tuple3))
  :named constructor_distinct_FStar.Pervasives.Native.tuple3))
; Constructor distinct
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 441 (Term_constr_id (FStar.Pervasives.either @u0 @u1 @x2 @x3)))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid constructor_distinct_FStar.Pervasives.either))
  :named constructor_distinct_FStar.Pervasives.either))
; Constructor distinct
;;; Fact-ids: Name FStar.Sealed.sealed; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(34,9-34,15); use=FStar.Sealed.fsti(34,9-34,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Sealed.sealed @u0 @x1)))
    :pattern ((FStar.Sealed.sealed @u0 @x1))
    :qid constructor_distinct_FStar.Sealed.sealed))
  :named constructor_distinct_FStar.Sealed.sealed))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.binder; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 107 (Term_constr_id FStar.Stubs.Reflection.Types.binder))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.binder))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.bv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 104 (Term_constr_id FStar.Stubs.Reflection.Types.bv))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.bv))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.comp; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 119 (Term_constr_id FStar.Stubs.Reflection.Types.comp))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.comp))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ctx_uvar_and_subst; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 125 (Term_constr_id FStar.Stubs.Reflection.Types.ctx_uvar_and_subst))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.ctx_uvar_and_subst))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 116 (Term_constr_id FStar.Stubs.Reflection.Types.fv))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.fv))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.namedv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 101 (Term_constr_id FStar.Stubs.Reflection.Types.namedv))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.namedv))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 110 (Term_constr_id FStar.Stubs.Reflection.Types.term))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.term))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= 137 (Term_constr_id FStar.Stubs.Reflection.Types.universe))
  :named constructor_distinct_FStar.Stubs.Reflection.Types.universe))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@x0 Term))
   (! (= 142 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Char @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Char @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Char))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Char))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 118 (Term_constr_id FStar.Stubs.Reflection.V2.Data.C_False))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_False))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@x0 Term))
   (! (= 111 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Int @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Int @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Int))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Int))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@x0 Term))
   (! (= 125 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Range @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Range @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Range))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Range))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@x0 Term))
   (! (= 137 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Real @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Real @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Real))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Real))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@x0 Term))
   (! (= 132 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_Reflect @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Reflect @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Reflect))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Reflect))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 130 (Term_constr_id FStar.Stubs.Reflection.V2.Data.C_Reify))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Reify))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@x0 Term))
   (! (= 120 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.C_String @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_String @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_String))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_String))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 116 (Term_constr_id FStar.Stubs.Reflection.V2.Data.C_True))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_True))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 109 (Term_constr_id FStar.Stubs.Reflection.V2.Data.C_Unit))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.C_Unit))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16); use=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 317 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x0 @x1 @x2 @x3)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mkbinder_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mkbinder_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11); use=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 201 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x0 @x1 @x2)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Cons @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Pat_Cons))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Pat_Cons))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(47,3-47,15); use=FStar.Stubs.Reflection.V2.Data.fsti(47,3-47,15)
  (forall ((@x0 Term))
   (! (= 196 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Pat_Constant @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Constant @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Pat_Constant))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Pat_Constant))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(70,3-70,15); use=FStar.Stubs.Reflection.V2.Data.fsti(70,3-70,15)
  (forall ((@x0 Term))
   (! (= 211 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10); use=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 206 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Pat_Var @x0 @x1)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Var @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Pat_Var))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Pat_Var))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 261 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Q_Equality))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Equality))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 259 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Q_Explicit))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Explicit))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 257 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Q_Implicit))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Implicit))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@x0 Term))
   (! (= 263 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Q_Meta @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Q_Meta @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Meta))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Q_Meta))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10); use=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 447 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x0 @x1)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Abs @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Abs))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Abs))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10); use=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 442 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_App @x0 @x1)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_App @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_App))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_App))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12); use=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 452 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x0 @x1)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Arrow))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Arrow))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16); use=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 492 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0 @x1 @x2 @x3)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16); use=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 487 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0 @x1 @x2 @x3)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(143,4-143,11); use=FStar.Stubs.Reflection.V2.Data.fsti(143,4-143,11)
  (forall ((@x0 Term))
   (! (= 427 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_BVar @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_BVar @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_BVar))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_BVar))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(151,4-151,12); use=FStar.Stubs.Reflection.V2.Data.fsti(151,4-151,12)
  (forall ((@x0 Term))
   (! (= 467 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_Const @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Const @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Const))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Const))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11); use=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11)
  (forall ((@x0 Term))
   (! (= 432 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_FVar @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_FVar @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_FVar))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_FVar))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10); use=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 477 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Let))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Let))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12); use=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 482 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_Match @x0 @x1 @x2)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Match @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Match))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Match))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13); use=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 462 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x0 @x1)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Refine @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Refine))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Refine))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(149,4-149,11); use=FStar.Stubs.Reflection.V2.Data.fsti(149,4-149,11)
  (forall ((@x0 Term))
   (! (= 457 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_Type @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Type @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Type))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Type))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12); use=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 437 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x0 @x1)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_UInst @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_UInst))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_UInst))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 497 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Tv_Unknown))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Unknown))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 499 (Term_constr_id FStar.Stubs.Reflection.V2.Data.Tv_Unsupp))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Unsupp))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11); use=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 472 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x0 @x1)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x0 @x1))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Uvar))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Uvar))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10); use=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10)
  (forall ((@x0 Term))
   (! (= 422 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Tv_Var @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Var @x0))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Var))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Tv_Var))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 251 (Term_constr_id FStar.Stubs.Reflection.V2.Data.aqualv))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.aqualv))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 311 (Term_constr_id FStar.Stubs.Reflection.V2.Data.binder_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.binder_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 190 (Term_constr_id FStar.Stubs.Reflection.V2.Data.pattern))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.pattern))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 416 (Term_constr_id FStar.Stubs.Reflection.V2.Data.term_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.term_view))
; Constructor distinct
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 103 (Term_constr_id FStar.Stubs.Reflection.V2.Data.vconst))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.vconst))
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
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! (= 153 (Term_constr_id Pulse.Syntax.Base.Implicit))
  :named constructor_distinct_Pulse.Syntax.Base.Implicit))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(76,4-76,8); use=Pulse.Syntax.Base.fsti(76,4-76,8)
  (forall ((@x0 Term))
   (! (= 157 (Term_constr_id (Pulse.Syntax.Base.Meta @x0)))
    :pattern ((Pulse.Syntax.Base.Meta @x0))
    :qid constructor_distinct_Pulse.Syntax.Base.Meta))
  :named constructor_distinct_Pulse.Syntax.Base.Meta))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 193 (Term_constr_id (Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2)))
    :pattern ((Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Syntax.Base.Mkbinder))
  :named constructor_distinct_Pulse.Syntax.Base.Mkbinder))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.fv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkfv; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(79,5-79,7); use=Pulse.Syntax.Base.fsti(79,5-79,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 177 (Term_constr_id (Pulse.Syntax.Base.Mkfv @x0 @x1)))
    :pattern ((Pulse.Syntax.Base.Mkfv @x0 @x1))
    :qid constructor_distinct_Pulse.Syntax.Base.Mkfv))
  :named constructor_distinct_Pulse.Syntax.Base.Mkfv))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 107 (Term_constr_id (Pulse.Syntax.Base.Mkppname0 @x0 @x1)))
    :pattern ((Pulse.Syntax.Base.Mkppname0 @x0 @x1))
    :qid constructor_distinct_Pulse.Syntax.Base.Mkppname0))
  :named constructor_distinct_Pulse.Syntax.Base.Mkppname0))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! (= 155 (Term_constr_id Pulse.Syntax.Base.TcArg))
  :named constructor_distinct_Pulse.Syntax.Base.TcArg))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! (= 187 (Term_constr_id Pulse.Syntax.Base.binder))
  :named constructor_distinct_Pulse.Syntax.Base.binder))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.fv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkfv; Namespace Pulse.Syntax.Base
(assert
 (! (= 171 (Term_constr_id Pulse.Syntax.Base.fv)) :named constructor_distinct_Pulse.Syntax.Base.fv))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! (= 101 (Term_constr_id Pulse.Syntax.Base.ppname0))
  :named constructor_distinct_Pulse.Syntax.Base.ppname0))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! (= 147 (Term_constr_id Pulse.Syntax.Base.qualifier))
  :named constructor_distinct_Pulse.Syntax.Base.qualifier))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= 181 (Term_constr_id Pulse.Syntax.Pure.Tm_Emp))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_Emp))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= 219 (Term_constr_id Pulse.Syntax.Pure.Tm_EmpInames))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_EmpInames))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(280,4-280,15); use=Pulse.Syntax.Pure.fst(280,4-280,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 195 (Term_constr_id (Pulse.Syntax.Pure.Tm_ExistsSL @x0 @x1 @x2)))
    :pattern ((Pulse.Syntax.Pure.Tm_ExistsSL @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Syntax.Pure.Tm_ExistsSL))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_ExistsSL))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(288,4-288,12); use=Pulse.Syntax.Pure.fst(288,4-288,12)
  (forall ((@x0 Term))
   (! (= 223 (Term_constr_id (Pulse.Syntax.Pure.Tm_FStar @x0)))
    :pattern ((Pulse.Syntax.Pure.Tm_FStar @x0))
    :qid constructor_distinct_Pulse.Syntax.Pure.Tm_FStar))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_FStar))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(281,4-281,15); use=Pulse.Syntax.Pure.fst(281,4-281,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 200 (Term_constr_id (Pulse.Syntax.Pure.Tm_ForallSL @x0 @x1 @x2)))
    :pattern ((Pulse.Syntax.Pure.Tm_ForallSL @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Syntax.Pure.Tm_ForallSL))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_ForallSL))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= 217 (Term_constr_id Pulse.Syntax.Pure.Tm_Inames))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_Inames))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(284,4-284,10); use=Pulse.Syntax.Pure.fst(284,4-284,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 212 (Term_constr_id (Pulse.Syntax.Pure.Tm_Inv @x0 @x1)))
    :pattern ((Pulse.Syntax.Pure.Tm_Inv @x0 @x1))
    :qid constructor_distinct_Pulse.Syntax.Pure.Tm_Inv))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_Inv))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= 183 (Term_constr_id Pulse.Syntax.Pure.Tm_IsUnreachable))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_IsUnreachable))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(278,4-278,11); use=Pulse.Syntax.Pure.fst(278,4-278,11)
  (forall ((@x0 Term))
   (! (= 185 (Term_constr_id (Pulse.Syntax.Pure.Tm_Pure @x0)))
    :pattern ((Pulse.Syntax.Pure.Tm_Pure @x0))
    :qid constructor_distinct_Pulse.Syntax.Pure.Tm_Pure))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_Pure))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= 210 (Term_constr_id Pulse.Syntax.Pure.Tm_SLProp))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_SLProp))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(279,4-279,11); use=Pulse.Syntax.Pure.fst(279,4-279,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 190 (Term_constr_id (Pulse.Syntax.Pure.Tm_Star @x0 @x1)))
    :pattern ((Pulse.Syntax.Pure.Tm_Star @x0 @x1))
    :qid constructor_distinct_Pulse.Syntax.Pure.Tm_Star))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_Star))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= 221 (Term_constr_id Pulse.Syntax.Pure.Tm_Unknown))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_Unknown))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(282,4-282,15); use=Pulse.Syntax.Pure.fst(282,4-282,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 205 (Term_constr_id (Pulse.Syntax.Pure.Tm_WithPure @x0 @x1 @x2)))
    :pattern ((Pulse.Syntax.Pure.Tm_WithPure @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Syntax.Pure.Tm_WithPure))
  :named constructor_distinct_Pulse.Syntax.Pure.Tm_WithPure))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= 175 (Term_constr_id Pulse.Syntax.Pure.term_view))
  :named constructor_distinct_Pulse.Syntax.Pure.term_view))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x6)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inl))
  :named data_elim_FStar.Pervasives.Inl))
; data constructor typing elim
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x7 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid data_elim_FStar.Pervasives.Inr))
  :named data_elim_FStar.Pervasives.Inr))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 (FStar.Char.char Dummy_value)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Char))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Char))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 Prims.int))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Int))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Int))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 (FStar.Range.range Dummy_value)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Range))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Range))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Real))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Real))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_Reflect))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_Reflect))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_String @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel @u0 @x1 Prims.string))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_String @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.C_String))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.C_String))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16); use=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1 @x2 @x3 @x4)
      FStar.Stubs.Reflection.V2.Data.binder_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.aqualv)
      (HasTypeFuel @u0 @x3 (Prims.list U_zero FStar.Stubs.Reflection.Types.term))
      (HasTypeFuel @u0 @x4 FStar.Stubs.Reflection.V2.Data.ppname_t)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1 @x2 @x3 @x4)
       FStar.Stubs.Reflection.V2.Data.binder_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Mkbinder_view))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Mkbinder_view))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11); use=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.pattern)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.V2.Data.universes))
      (HasTypeFuel
       @u0
       @x3
       (Prims.list
        U_zero
        (FStar.Pervasives.Native.tuple2
         U_zero
         U_zero
         FStar.Stubs.Reflection.V2.Data.pattern
         Prims.bool)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Pat_Cons))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Pat_Cons))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(47,3-47,15); use=FStar.Stubs.Reflection.V2.Data.fsti(47,3-47,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Pat_Constant @x1)
      FStar.Stubs.Reflection.V2.Data.pattern)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Pat_Constant @x1)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Pat_Constant))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Pat_Constant))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(70,3-70,15); use=FStar.Stubs.Reflection.V2.Data.fsti(70,3-70,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x1)
      FStar.Stubs.Reflection.V2.Data.pattern)
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x1)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10); use=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Pat_Var @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.pattern)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.term))
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.ppname_t)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Pat_Var @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Pat_Var))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Pat_Var))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
      FStar.Stubs.Reflection.V2.Data.aqualv)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Q_Meta))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Q_Meta))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10); use=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.binder)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Abs))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Abs))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10); use=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_App @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.argv)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_App @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_App))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_App))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12); use=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.binder)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.comp)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Arrow))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Arrow))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16); use=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1 @x2 @x3 @x4)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.comp)
      (HasTypeFuel @u0 @x3 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
      (HasTypeFuel @u0 @x4 Prims.bool)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1 @x2 @x3 @x4)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16); use=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1 @x2 @x3 @x4)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x3 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
      (HasTypeFuel @u0 @x4 Prims.bool)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1 @x2 @x3 @x4)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(143,4-143,11); use=FStar.Stubs.Reflection.V2.Data.fsti(143,4-143,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_BVar @x1)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.bv))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_BVar @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_BVar))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_BVar))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(151,4-151,12); use=FStar.Stubs.Reflection.V2.Data.fsti(151,4-151,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Const @x1)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Const @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Const))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Const))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11); use=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_FVar @x1)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_FVar @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_FVar))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_FVar))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10); use=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Stubs.Reflection.Types.term))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.simple_binder)
      (HasTypeFuel @u0 @x4 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x5 FStar.Stubs.Reflection.Types.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Let))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Let))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12); use=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Match @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.option U_zero FStar.Stubs.Syntax.Syntax.match_returns_ascription))
      (HasTypeFuel @u0 @x3 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.branch))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Match @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Match))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Match))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13); use=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.simple_binder)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Refine))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Refine))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(149,4-149,11); use=FStar.Stubs.Reflection.V2.Data.fsti(149,4-149,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Type @x1)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Type @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Type))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Type))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12); use=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.universes)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_UInst))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_UInst))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11); use=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.ctx_uvar_and_subst)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Uvar))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Uvar))
; data constructor typing elim
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10); use=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Var @x1)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.namedv))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Var @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Var))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Tv_Var))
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
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(76,4-76,8); use=Pulse.Syntax.Base.fsti(76,4-76,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Meta @x1) Pulse.Syntax.Base.qualifier)
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Meta @x1) Pulse.Syntax.Base.qualifier))
    :qid data_elim_Pulse.Syntax.Base.Meta))
  :named data_elim_Pulse.Syntax.Base.Meta))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x3 (Prims.list U_zero Pulse.Syntax.Base.term))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder))
    :qid data_elim_Pulse.Syntax.Base.Mkbinder))
  :named data_elim_Pulse.Syntax.Base.Mkbinder))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Base.fv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkfv; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(79,5-79,7); use=Pulse.Syntax.Base.fsti(79,5-79,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkfv @x1 @x2) Pulse.Syntax.Base.fv)
     (and
      (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.range)))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkfv @x1 @x2) Pulse.Syntax.Base.fv))
    :qid data_elim_Pulse.Syntax.Base.Mkfv))
  :named data_elim_Pulse.Syntax.Base.Mkfv))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0)
     (and
      (HasTypeFuel @u0 @x1 FStar.Reflection.Typing.pp_name_t)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.range)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0))
    :qid data_elim_Pulse.Syntax.Base.Mkppname0))
  :named data_elim_Pulse.Syntax.Base.Mkppname0))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(280,4-280,15); use=Pulse.Syntax.Pure.fst(280,4-280,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Syntax.Pure.Tm_ExistsSL @x1 @x2 @x3)
      Pulse.Syntax.Pure.term_view)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.universe)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.binder)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.slprop)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Syntax.Pure.Tm_ExistsSL @x1 @x2 @x3)
       Pulse.Syntax.Pure.term_view))
    :qid data_elim_Pulse.Syntax.Pure.Tm_ExistsSL))
  :named data_elim_Pulse.Syntax.Pure.Tm_ExistsSL))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(288,4-288,12); use=Pulse.Syntax.Pure.fst(288,4-288,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_FStar @x1) Pulse.Syntax.Pure.term_view)
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_FStar @x1) Pulse.Syntax.Pure.term_view))
    :qid data_elim_Pulse.Syntax.Pure.Tm_FStar))
  :named data_elim_Pulse.Syntax.Pure.Tm_FStar))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(281,4-281,15); use=Pulse.Syntax.Pure.fst(281,4-281,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Syntax.Pure.Tm_ForallSL @x1 @x2 @x3)
      Pulse.Syntax.Pure.term_view)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.universe)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.binder)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.slprop)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Syntax.Pure.Tm_ForallSL @x1 @x2 @x3)
       Pulse.Syntax.Pure.term_view))
    :qid data_elim_Pulse.Syntax.Pure.Tm_ForallSL))
  :named data_elim_Pulse.Syntax.Pure.Tm_ForallSL))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(284,4-284,10); use=Pulse.Syntax.Pure.fst(284,4-284,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Inv @x1 @x2) Pulse.Syntax.Pure.term_view)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.slprop)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Inv @x1 @x2) Pulse.Syntax.Pure.term_view))
    :qid data_elim_Pulse.Syntax.Pure.Tm_Inv))
  :named data_elim_Pulse.Syntax.Pure.Tm_Inv))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(278,4-278,11); use=Pulse.Syntax.Pure.fst(278,4-278,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Pure @x1) Pulse.Syntax.Pure.term_view)
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Pure @x1) Pulse.Syntax.Pure.term_view))
    :qid data_elim_Pulse.Syntax.Pure.Tm_Pure))
  :named data_elim_Pulse.Syntax.Pure.Tm_Pure))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(279,4-279,11); use=Pulse.Syntax.Pure.fst(279,4-279,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Star @x1 @x2) Pulse.Syntax.Pure.term_view)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.slprop)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.slprop)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Star @x1 @x2) Pulse.Syntax.Pure.term_view))
    :qid data_elim_Pulse.Syntax.Pure.Tm_Star))
  :named data_elim_Pulse.Syntax.Pure.Tm_Star))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(282,4-282,15); use=Pulse.Syntax.Pure.fst(282,4-282,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Syntax.Pure.Tm_WithPure @x1 @x2 @x3)
      Pulse.Syntax.Pure.term_view)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.slprop)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Syntax.Pure.Tm_WithPure @x1 @x2 @x3)
       Pulse.Syntax.Pure.term_view))
    :qid data_elim_Pulse.Syntax.Pure.Tm_WithPure))
  :named data_elim_Pulse.Syntax.Pure.Tm_WithPure))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Inl@tok))
  :named data_typing_intro_FStar.Pervasives.Inl@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x4))
     (HasTypeFuel
      @u0
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_FStar.Pervasives.Inr@tok))
  :named data_typing_intro_FStar.Pervasives.Inr@tok))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Char.char Dummy_value))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Char@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Char@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(31,4-31,11); use=FStar.Stubs.Reflection.V2.Data.fsti(31,4-31,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_False FStar.Stubs.Reflection.V2.Data.vconst)
    :pattern
     ((HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_False FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_False@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_False@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.int)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Int@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Int@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Range.range Dummy_value))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Range@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Range@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Real@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Real@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Reflect@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Reflect@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(34,4-34,11); use=FStar.Stubs.Reflection.V2.Data.fsti(34,4-34,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_Reify FStar.Stubs.Reflection.V2.Data.vconst)
    :pattern
     ((HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_Reify FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Reify@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Reify@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Prims.string)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.C_String @x1)
      FStar.Stubs.Reflection.V2.Data.vconst))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.C_String @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_String@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_String@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(30,4-30,10); use=FStar.Stubs.Reflection.V2.Data.fsti(30,4-30,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_True FStar.Stubs.Reflection.V2.Data.vconst)
    :pattern
     ((HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_True FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_True@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_True@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(28,4-28,10); use=FStar.Stubs.Reflection.V2.Data.fsti(28,4-28,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_Unit FStar.Stubs.Reflection.V2.Data.vconst)
    :pattern
     ((HasTypeFuel @u0 FStar.Stubs.Reflection.V2.Data.C_Unit FStar.Stubs.Reflection.V2.Data.vconst))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Unit@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.C_Unit@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16); use=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.typ)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.aqualv)
      (HasTypeFuel @u0 @x3 (Prims.list U_zero FStar.Stubs.Reflection.Types.term))
      (HasTypeFuel @u0 @x4 FStar.Stubs.Reflection.V2.Data.ppname_t))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1 @x2 @x3 @x4)
      FStar.Stubs.Reflection.V2.Data.binder_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1 @x2 @x3 @x4)
       FStar.Stubs.Reflection.V2.Data.binder_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mkbinder_view@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mkbinder_view@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11); use=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.V2.Data.universes))
      (HasTypeFuel
       @u0
       @x3
       (Prims.list
        U_zero
        (FStar.Pervasives.Native.tuple2
         U_zero
         U_zero
         FStar.Stubs.Reflection.V2.Data.pattern
         Prims.bool))))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.pattern))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Pat_Cons@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Pat_Cons@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(47,3-47,15); use=FStar.Stubs.Reflection.V2.Data.fsti(47,3-47,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Pat_Constant @x1)
      FStar.Stubs.Reflection.V2.Data.pattern))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Pat_Constant @x1)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Pat_Constant@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Pat_Constant@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(70,3-70,15); use=FStar.Stubs.Reflection.V2.Data.fsti(70,3-70,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x1)
      FStar.Stubs.Reflection.V2.Data.pattern))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x1)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10); use=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.term))
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.ppname_t))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Pat_Var @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.pattern))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Pat_Var @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Pat_Var@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Pat_Var@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(80,4-80,14); use=FStar.Stubs.Reflection.V2.Data.fsti(80,4-80,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Q_Equality
     FStar.Stubs.Reflection.V2.Data.aqualv)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Q_Equality
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14); use=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Q_Explicit
     FStar.Stubs.Reflection.V2.Data.aqualv)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Q_Explicit
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(78,4-78,14); use=FStar.Stubs.Reflection.V2.Data.fsti(78,4-78,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Q_Implicit
     FStar.Stubs.Reflection.V2.Data.aqualv)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Q_Implicit
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
      FStar.Stubs.Reflection.V2.Data.aqualv))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Meta@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Q_Meta@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10); use=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.binder)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Abs@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Abs@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10); use=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.argv))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_App @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_App @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_App@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_App@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12); use=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.binder)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.comp))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Arrow@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Arrow@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16); use=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.comp)
      (HasTypeFuel @u0 @x3 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
      (HasTypeFuel @u0 @x4 Prims.bool))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1 @x2 @x3 @x4)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1 @x2 @x3 @x4)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16); use=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x3 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
      (HasTypeFuel @u0 @x4 Prims.bool))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1 @x2 @x3 @x4)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1 @x2 @x3 @x4)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(143,4-143,11); use=FStar.Stubs.Reflection.V2.Data.fsti(143,4-143,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.bv)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_BVar @x1)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_BVar @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_BVar@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_BVar@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(151,4-151,12); use=FStar.Stubs.Reflection.V2.Data.fsti(151,4-151,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.vconst)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_Const @x1)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_Const @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Const@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Const@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11); use=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_FVar @x1)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_FVar @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_FVar@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_FVar@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10); use=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      (HasTypeFuel @u0 @x2 (Prims.list U_zero FStar.Stubs.Reflection.Types.term))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.simple_binder)
      (HasTypeFuel @u0 @x4 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel @u0 @x5 FStar.Stubs.Reflection.Types.term))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Let@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Let@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12); use=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
      (HasTypeFuel
       @u0
       @x2
       (FStar.Pervasives.Native.option U_zero FStar.Stubs.Syntax.Syntax.match_returns_ascription))
      (HasTypeFuel @u0 @x3 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.branch)))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_Match @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_Match @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Match@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Match@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13); use=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.simple_binder)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.term))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Refine@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Refine@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(149,4-149,11); use=FStar.Stubs.Reflection.V2.Data.fsti(149,4-149,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.universe)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_Type @x1)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_Type @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Type@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Type@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12); use=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.fv)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.V2.Data.universes))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_UInst@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_UInst@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(157,4-157,14); use=FStar.Stubs.Reflection.V2.Data.fsti(157,4-157,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Tv_Unknown
     FStar.Stubs.Reflection.V2.Data.term_view)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Tv_Unknown
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Unknown@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Unknown@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(158,4-158,13); use=FStar.Stubs.Reflection.V2.Data.fsti(158,4-158,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel
     @u0
     FStar.Stubs.Reflection.V2.Data.Tv_Unsupp
     FStar.Stubs.Reflection.V2.Data.term_view)
    :pattern
     ((HasTypeFuel
       @u0
       FStar.Stubs.Reflection.V2.Data.Tv_Unsupp
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Unsupp@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Unsupp@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11); use=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 FStar.Stubs.Reflection.Types.ctx_uvar_and_subst))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Uvar@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Uvar@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10); use=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.namedv)
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Tv_Var @x1)
      FStar.Stubs.Reflection.V2.Data.term_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Tv_Var @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Var@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Tv_Var@tok))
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
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(74,4-74,12); use=Pulse.Syntax.Base.fsti(74,4-74,12)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Syntax.Base.Implicit Pulse.Syntax.Base.qualifier)
    :pattern ((HasTypeFuel @u0 Pulse.Syntax.Base.Implicit Pulse.Syntax.Base.qualifier))
    :qid data_typing_intro_Pulse.Syntax.Base.Implicit@tok))
  :named data_typing_intro_Pulse.Syntax.Base.Implicit@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(76,4-76,8); use=Pulse.Syntax.Base.fsti(76,4-76,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.term)
     (HasTypeFuel @u0 (Pulse.Syntax.Base.Meta @x1) Pulse.Syntax.Base.qualifier))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.Meta @x1) Pulse.Syntax.Base.qualifier))
    :qid data_typing_intro_Pulse.Syntax.Base.Meta@tok))
  :named data_typing_intro_Pulse.Syntax.Base.Meta@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x3 (Prims.list U_zero Pulse.Syntax.Base.term)))
     (HasTypeFuel @u0 (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder))
    :qid data_typing_intro_Pulse.Syntax.Base.Mkbinder@tok))
  :named data_typing_intro_Pulse.Syntax.Base.Mkbinder@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.fv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkfv; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(79,5-79,7); use=Pulse.Syntax.Base.fsti(79,5-79,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (FStar.Stubs.Reflection.Types.name Dummy_value))
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.range))
     (HasTypeFuel @u0 (Pulse.Syntax.Base.Mkfv @x1 @x2) Pulse.Syntax.Base.fv))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.Mkfv @x1 @x2) Pulse.Syntax.Base.fv))
    :qid data_typing_intro_Pulse.Syntax.Base.Mkfv@tok))
  :named data_typing_intro_Pulse.Syntax.Base.Mkfv@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 FStar.Reflection.Typing.pp_name_t)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.range))
     (HasTypeFuel @u0 (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0))
    :qid data_typing_intro_Pulse.Syntax.Base.Mkppname0@tok))
  :named data_typing_intro_Pulse.Syntax.Base.Mkppname0@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(75,4-75,9); use=Pulse.Syntax.Base.fsti(75,4-75,9)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Syntax.Base.TcArg Pulse.Syntax.Base.qualifier)
    :pattern ((HasTypeFuel @u0 Pulse.Syntax.Base.TcArg Pulse.Syntax.Base.qualifier))
    :qid data_typing_intro_Pulse.Syntax.Base.TcArg@tok))
  :named data_typing_intro_Pulse.Syntax.Base.TcArg@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(276,4-276,10); use=Pulse.Syntax.Pure.fst(276,4-276,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_Emp Pulse.Syntax.Pure.term_view)
    :pattern ((HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_Emp Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_Emp@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_Emp@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(286,4-286,16); use=Pulse.Syntax.Pure.fst(286,4-286,16)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_EmpInames Pulse.Syntax.Pure.term_view)
    :pattern ((HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_EmpInames Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_EmpInames@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_EmpInames@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(280,4-280,15); use=Pulse.Syntax.Pure.fst(280,4-280,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.universe)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.binder)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.slprop))
     (HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_ExistsSL @x1 @x2 @x3) Pulse.Syntax.Pure.term_view))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_ExistsSL @x1 @x2 @x3) Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_ExistsSL@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_ExistsSL@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(288,4-288,12); use=Pulse.Syntax.Pure.fst(288,4-288,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
     (HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_FStar @x1) Pulse.Syntax.Pure.term_view))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_FStar @x1) Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_FStar@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_FStar@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(281,4-281,15); use=Pulse.Syntax.Pure.fst(281,4-281,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.universe)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.binder)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.slprop))
     (HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_ForallSL @x1 @x2 @x3) Pulse.Syntax.Pure.term_view))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_ForallSL @x1 @x2 @x3) Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_ForallSL@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_ForallSL@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(285,4-285,13); use=Pulse.Syntax.Pure.fst(285,4-285,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_Inames Pulse.Syntax.Pure.term_view)
    :pattern ((HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_Inames Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_Inames@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_Inames@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(284,4-284,10); use=Pulse.Syntax.Pure.fst(284,4-284,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.slprop))
     (HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_Inv @x1 @x2) Pulse.Syntax.Pure.term_view))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_Inv @x1 @x2) Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_Inv@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_Inv@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(277,4-277,20); use=Pulse.Syntax.Pure.fst(277,4-277,20)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_IsUnreachable Pulse.Syntax.Pure.term_view)
    :pattern ((HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_IsUnreachable Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_IsUnreachable@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_IsUnreachable@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(278,4-278,11); use=Pulse.Syntax.Pure.fst(278,4-278,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
     (HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_Pure @x1) Pulse.Syntax.Pure.term_view))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_Pure @x1) Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_Pure@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_Pure@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(283,4-283,13); use=Pulse.Syntax.Pure.fst(283,4-283,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_SLProp Pulse.Syntax.Pure.term_view)
    :pattern ((HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_SLProp Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_SLProp@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_SLProp@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(279,4-279,11); use=Pulse.Syntax.Pure.fst(279,4-279,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.slprop)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.slprop))
     (HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_Star @x1 @x2) Pulse.Syntax.Pure.term_view))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_Star @x1 @x2) Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_Star@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_Star@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(287,4-287,14); use=Pulse.Syntax.Pure.fst(287,4-287,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_Unknown Pulse.Syntax.Pure.term_view)
    :pattern ((HasTypeFuel @u0 Pulse.Syntax.Pure.Tm_Unknown Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_Unknown@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_Unknown@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(282,4-282,15); use=Pulse.Syntax.Pure.fst(282,4-282,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.slprop))
     (HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_WithPure @x1 @x2 @x3) Pulse.Syntax.Pure.term_view))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Syntax.Pure.Tm_WithPure @x1 @x2 @x3) Pulse.Syntax.Pure.term_view))
    :qid data_typing_intro_Pulse.Syntax.Pure.Tm_WithPure@tok))
  :named data_typing_intro_Pulse.Syntax.Pure.Tm_WithPure@tok))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14); use=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Q_Explicit @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Q_Explicit))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Q_Explicit))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16); use=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16); use=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(158,4-158,13); use=FStar.Stubs.Reflection.V2.Data.fsti(158,4-158,13)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Unsupp @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Tv_Unsupp @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Unsupp @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_Unsupp))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_Unsupp))
; Discriminator equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10); use=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Var @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Tv_Var @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Var @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_Var))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_Var))
; Discriminator equation
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; Discriminator equation
;;; Fact-ids: Name Pulse.Syntax.Pure.uu___is_Tm_ExistsSL; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(280,4-280,15); use=Pulse.Syntax.Pure.fst(280,4-280,15)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Pure.uu___is_Tm_ExistsSL @x0)
     (BoxBool (is-Pulse.Syntax.Pure.Tm_ExistsSL @x0)))
    :pattern ((Pulse.Syntax.Pure.uu___is_Tm_ExistsSL @x0))
    :qid disc_equation_Pulse.Syntax.Pure.Tm_ExistsSL))
  :named disc_equation_Pulse.Syntax.Pure.Tm_ExistsSL))
; Discriminator equation
;;; Fact-ids: Name Pulse.Syntax.Pure.uu___is_Tm_Pure; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(278,4-278,11); use=Pulse.Syntax.Pure.fst(278,4-278,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Pure.uu___is_Tm_Pure @x0) (BoxBool (is-Pulse.Syntax.Pure.Tm_Pure @x0)))
    :pattern ((Pulse.Syntax.Pure.uu___is_Tm_Pure @x0))
    :qid disc_equation_Pulse.Syntax.Pure.Tm_Pure))
  :named disc_equation_Pulse.Syntax.Pure.Tm_Pure))
; Discriminator equation
;;; Fact-ids: Name Pulse.Syntax.Pure.uu___is_Tm_Star; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(279,4-279,11); use=Pulse.Syntax.Pure.fst(279,4-279,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Pure.uu___is_Tm_Star @x0) (BoxBool (is-Pulse.Syntax.Pure.Tm_Star @x0)))
    :pattern ((Pulse.Syntax.Pure.uu___is_Tm_Star @x0))
    :qid disc_equation_Pulse.Syntax.Pure.Tm_Star))
  :named disc_equation_Pulse.Syntax.Pure.Tm_Star))
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.C_False@tok FStar.Stubs.Reflection.V2.Data.C_False)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.C_False@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.C_Reify@tok FStar.Stubs.Reflection.V2.Data.C_Reify)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.C_Reify@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.C_True@tok FStar.Stubs.Reflection.V2.Data.C_True)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.C_True@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.C_Unit@tok FStar.Stubs.Reflection.V2.Data.C_Unit)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.C_Unit@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Q_Equality@tok FStar.Stubs.Reflection.V2.Data.Q_Equality)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok FStar.Stubs.Reflection.V2.Data.Q_Explicit)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok FStar.Stubs.Reflection.V2.Data.Q_Implicit)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Tv_Unknown@tok FStar.Stubs.Reflection.V2.Data.Tv_Unknown)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Tv_Unknown@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.Tv_Unsupp@tok FStar.Stubs.Reflection.V2.Data.Tv_Unsupp)
  :named equality_tok_FStar.Stubs.Reflection.V2.Data.Tv_Unsupp@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.Implicit@tok Pulse.Syntax.Base.Implicit)
  :named equality_tok_Pulse.Syntax.Base.Implicit@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.TcArg@tok Pulse.Syntax.Base.TcArg)
  :named equality_tok_Pulse.Syntax.Base.TcArg@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= Pulse.Syntax.Pure.Tm_Emp@tok Pulse.Syntax.Pure.Tm_Emp)
  :named equality_tok_Pulse.Syntax.Pure.Tm_Emp@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= Pulse.Syntax.Pure.Tm_EmpInames@tok Pulse.Syntax.Pure.Tm_EmpInames)
  :named equality_tok_Pulse.Syntax.Pure.Tm_EmpInames@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= Pulse.Syntax.Pure.Tm_Inames@tok Pulse.Syntax.Pure.Tm_Inames)
  :named equality_tok_Pulse.Syntax.Pure.Tm_Inames@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= Pulse.Syntax.Pure.Tm_IsUnreachable@tok Pulse.Syntax.Pure.Tm_IsUnreachable)
  :named equality_tok_Pulse.Syntax.Pure.Tm_IsUnreachable@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= Pulse.Syntax.Pure.Tm_SLProp@tok Pulse.Syntax.Pure.Tm_SLProp)
  :named equality_tok_Pulse.Syntax.Pure.Tm_SLProp@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (= Pulse.Syntax.Pure.Tm_Unknown@tok Pulse.Syntax.Pure.Tm_Unknown)
  :named equality_tok_Pulse.Syntax.Pure.Tm_Unknown@tok))
; Equation for FStar.List.Tot.Base.op_At
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid equation_FStar.List.Tot.Base.op_At))
  :named equation_FStar.List.Tot.Base.op_At))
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
; Equation for FStar.Reflection.Const.squash_qn
;;; Fact-ids: Name FStar.Reflection.Const.squash_qn; Namespace FStar.Reflection.Const
(assert
 (! ;; def=FStar.Reflection.Const.fst(35,4-35,13); use=FStar.Reflection.Const.fst(35,4-35,13)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Reflection.Const.fst(35,4-35,13); use=FStar.Reflection.Const.fst(35,4-35,13)
     (FStar.Reflection.Const.squash_qn @u0)
     (Prims.Cons
      U_zero
      Prims.string
      (BoxString (FString_const 0))
      (Prims.Cons U_zero Prims.string (BoxString (FString_const 1)) (Prims.Nil U_zero Prims.string))))
    :pattern
     (;; def=FStar.Reflection.Const.fst(35,4-35,13); use=FStar.Reflection.Const.fst(35,4-35,13)
      (FStar.Reflection.Const.squash_qn @u0))
    :qid equation_FStar.Reflection.Const.squash_qn))
  :named equation_FStar.Reflection.Const.squash_qn))
; Equation for FStar.Reflection.Typing.mk_binder
;;; Fact-ids: Name FStar.Reflection.Typing.mk_binder; Namespace FStar.Reflection.Typing
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(158,4-158,13); use=FStar.Reflection.Typing.fsti(158,4-158,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Reflection.Typing.mk_binder @x0 @x1 @x2)
     (FStar.Stubs.Reflection.V2.Builtins.pack_binder
      (FStar.Stubs.Reflection.V2.Data.Mkbinder_view
       @x1
       @x2
       (Prims.Nil U_zero FStar.Stubs.Reflection.Types.term)
       @x0)))
    :pattern ((FStar.Reflection.Typing.mk_binder @x0 @x1 @x2))
    :qid equation_FStar.Reflection.Typing.mk_binder))
  :named equation_FStar.Reflection.Typing.mk_binder))
; Equation for FStar.Reflection.Typing.pp_name_t
;;; Fact-ids: Name FStar.Reflection.Typing.pp_name_t; Namespace FStar.Reflection.Typing
(assert
 (! (=
   FStar.Reflection.Typing.pp_name_t
   (FStar.Sealed.Inhabited.sealed U_zero Prims.string (BoxString (FString_const 2))))
  :named equation_FStar.Reflection.Typing.pp_name_t))
; Equation for FStar.Reflection.V2.Collect.collect_app_ln
;;; Fact-ids: Name FStar.Reflection.V2.Collect.collect_app_ln; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(36,4-36,18); use=FStar.Reflection.V2.Collect.fst(36,4-36,18)
  (forall ((@x0 Term))
   (! (=
     (FStar.Reflection.V2.Collect.collect_app_ln @x0)
     (FStar.Reflection.V2.Collect.collect_app_ln_
      (Prims.Nil U_zero FStar.Stubs.Reflection.V2.Data.argv)
      @x0))
    :pattern ((FStar.Reflection.V2.Collect.collect_app_ln @x0))
    :qid equation_FStar.Reflection.V2.Collect.collect_app_ln))
  :named equation_FStar.Reflection.V2.Collect.collect_app_ln))
; Equation for FStar.Sealed.Inhabited.is_sealed
;;; Fact-ids: Name FStar.Sealed.Inhabited.is_sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(36,4-36,13); use=FStar.Sealed.Inhabited.fst(36,4-36,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3) Prims.l_True)
    :pattern ((FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3))
    :qid equation_FStar.Sealed.Inhabited.is_sealed))
  :named equation_FStar.Sealed.Inhabited.is_sealed))
; Equation for FStar.Sealed.Inhabited.seal
;;; Fact-ids: Name FStar.Sealed.Inhabited.seal; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(48,4-48,8); use=FStar.Sealed.Inhabited.fst(48,4-48,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3) (FStar.Sealed.seal @u0 @x1 @x3))
    :pattern ((FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3))
    :qid equation_FStar.Sealed.Inhabited.seal))
  :named equation_FStar.Sealed.Inhabited.seal))
; Equation for FStar.Sealed.Inhabited.sealed
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(42,4-42,10); use=FStar.Sealed.Inhabited.fst(42,4-42,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2)
     (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2))
    :pattern ((FStar.Sealed.Inhabited.sealed @u0 @x1 @x2))
    :qid equation_FStar.Sealed.Inhabited.sealed))
  :named equation_FStar.Sealed.Inhabited.sealed))
; Equation for FStar.Sealed.Inhabited.sealed_
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed_; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(30,4-30,11); use=FStar.Sealed.Inhabited.fst(30,4-30,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2) (FStar.Sealed.sealed @u0 @x1))
    :pattern ((FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2))
    :qid equation_FStar.Sealed.Inhabited.sealed_))
  :named equation_FStar.Sealed.Inhabited.sealed_))
; Equation for FStar.Stubs.Reflection.Types.name
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
     (FStar.Stubs.Reflection.Types.name @u0)
     (Prims.list U_zero Prims.string))
    :pattern
     (;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
      (FStar.Stubs.Reflection.Types.name @u0))
    :qid equation_FStar.Stubs.Reflection.Types.name))
  :named equation_FStar.Stubs.Reflection.Types.name))
; Equation for FStar.Stubs.Reflection.Types.typ
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (= FStar.Stubs.Reflection.Types.typ FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Stubs.Reflection.Types.typ))
; Equation for FStar.Stubs.Reflection.V2.Data.argv
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.argv
   (FStar.Pervasives.Native.tuple2
    U_zero
    U_zero
    FStar.Stubs.Reflection.Types.term
    FStar.Stubs.Reflection.V2.Data.aqualv))
  :named equation_FStar.Stubs.Reflection.V2.Data.argv))
; Equation for FStar.Stubs.Reflection.V2.Data.branch
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.branch; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.branch
   (FStar.Pervasives.Native.tuple2
    U_zero
    U_zero
    FStar.Stubs.Reflection.V2.Data.pattern
    FStar.Stubs.Reflection.Types.term))
  :named equation_FStar.Stubs.Reflection.V2.Data.branch))
; Equation for FStar.Stubs.Reflection.V2.Data.notAscription
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.notAscription; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(160,4-160,17); use=FStar.Stubs.Reflection.V2.Data.fsti(160,4-160,17)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.notAscription @x0)
     (Prims.op_AmpAmp
      (Prims.op_Negation (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT @x0))
      (Prims.op_Negation (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC @x0))))
    :pattern ((FStar.Stubs.Reflection.V2.Data.notAscription @x0))
    :qid equation_FStar.Stubs.Reflection.V2.Data.notAscription))
  :named equation_FStar.Stubs.Reflection.V2.Data.notAscription))
; Equation for FStar.Stubs.Reflection.V2.Data.ppname_t
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.ppname_t
   (FStar.Sealed.Inhabited.sealed U_zero Prims.string (BoxString (FString_const 3))))
  :named equation_FStar.Stubs.Reflection.V2.Data.ppname_t))
; Equation for FStar.Stubs.Reflection.V2.Data.simple_binder
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.simple_binder; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= FStar.Stubs.Reflection.V2.Data.simple_binder Tm_refine_a8284b5e442b1496d78105f043903ddc)
  :named equation_FStar.Stubs.Reflection.V2.Data.simple_binder))
; Equation for FStar.Stubs.Reflection.V2.Data.universes
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (=
   FStar.Stubs.Reflection.V2.Data.universes
   (Prims.list U_zero FStar.Stubs.Reflection.Types.universe))
  :named equation_FStar.Stubs.Reflection.V2.Data.universes))
; Equation for FStar.Stubs.Syntax.Syntax.match_returns_ascription
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.match_returns_ascription; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (=
   FStar.Stubs.Syntax.Syntax.match_returns_ascription
   (FStar.Pervasives.Native.tuple2
    U_zero
    U_zero
    FStar.Stubs.Reflection.Types.binder
    (FStar.Pervasives.Native.tuple3
     U_zero
     U_zero
     U_zero
     (FStar.Pervasives.either
      U_zero
      U_zero
      FStar.Stubs.Reflection.Types.term
      FStar.Stubs.Reflection.Types.comp)
     (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term)
     Prims.bool)))
  :named equation_FStar.Stubs.Syntax.Syntax.match_returns_ascription))
; Equation for FStar.Tactics.NamedView.term
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (= FStar.Tactics.NamedView.term FStar.Stubs.Reflection.Types.term)
  :named equation_FStar.Tactics.NamedView.term))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Pulse.Elaborate.Pure.elab_qual_for_application
;;; Fact-ids: Name Pulse.Elaborate.Pure.elab_qual_for_application; Namespace Pulse.Elaborate.Pure
(assert
 (! ;; def=Pulse.Elaborate.Pure.fst(41,4-41,29); use=Pulse.Elaborate.Pure.fst(41,4-41,29)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Elaborate.Pure.elab_qual_for_application @x0)
     (let ((@lb1 @x0))
      (ite
       (is-FStar.Pervasives.Native.None @lb1)
       FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok
       (ite
        (and
         (is-FStar.Pervasives.Native.Some @lb1)
         (is-Pulse.Syntax.Base.Implicit (FStar.Pervasives.Native.Some_@v @lb1)))
        FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok
        (ite
         (and
          (is-FStar.Pervasives.Native.Some @lb1)
          (is-Pulse.Syntax.Base.TcArg (FStar.Pervasives.Native.Some_@v @lb1)))
         FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok
         (ite
          (and
           (is-FStar.Pervasives.Native.Some @lb1)
           (is-Pulse.Syntax.Base.Meta (FStar.Pervasives.Native.Some_@v @lb1)))
          FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok
          Tm_unit))))))
    :pattern ((Pulse.Elaborate.Pure.elab_qual_for_application @x0))
    :qid equation_Pulse.Elaborate.Pure.elab_qual_for_application))
  :named equation_Pulse.Elaborate.Pure.elab_qual_for_application))
; Equation for Pulse.Reflection.Util.binder_of_t_q_s
;;; Fact-ids: Name Pulse.Reflection.Util.binder_of_t_q_s; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(255,4-255,19); use=Pulse.Reflection.Util.fst(255,4-255,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Reflection.Util.binder_of_t_q_s @x0 @x1 @x2)
     (FStar.Reflection.Typing.mk_binder @x2 @x0 @x1))
    :pattern ((Pulse.Reflection.Util.binder_of_t_q_s @x0 @x1 @x2))
    :qid equation_Pulse.Reflection.Util.binder_of_t_q_s))
  :named equation_Pulse.Reflection.Util.binder_of_t_q_s))
; Equation for Pulse.Reflection.Util.emp_inames_lid
;;; Fact-ids: Name Pulse.Reflection.Util.emp_inames_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(787,4-787,18); use=Pulse.Reflection.Util.fst(787,4-787,18)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(787,4-787,18); use=Pulse.Reflection.Util.fst(787,4-787,18)
     (Pulse.Reflection.Util.emp_inames_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid (BoxString (FString_const 4))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(787,4-787,18); use=Pulse.Reflection.Util.fst(787,4-787,18)
      (Pulse.Reflection.Util.emp_inames_lid @u0))
    :qid equation_Pulse.Reflection.Util.emp_inames_lid))
  :named equation_Pulse.Reflection.Util.emp_inames_lid))
; Equation for Pulse.Reflection.Util.emp_lid
;;; Fact-ids: Name Pulse.Reflection.Util.emp_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(47,4-47,11); use=Pulse.Reflection.Util.fst(47,4-47,11)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(47,4-47,11); use=Pulse.Reflection.Util.fst(47,4-47,11)
     (Pulse.Reflection.Util.emp_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid (BoxString (FString_const 5))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(47,4-47,11); use=Pulse.Reflection.Util.fst(47,4-47,11)
      (Pulse.Reflection.Util.emp_lid @u0))
    :qid equation_Pulse.Reflection.Util.emp_lid))
  :named equation_Pulse.Reflection.Util.emp_lid))
; Equation for Pulse.Reflection.Util.exists_lid
;;; Fact-ids: Name Pulse.Reflection.Util.exists_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(131,4-131,14); use=Pulse.Reflection.Util.fst(131,4-131,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(131,4-131,14); use=Pulse.Reflection.Util.fst(131,4-131,14)
     (Pulse.Reflection.Util.exists_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid (BoxString (FString_const 6))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(131,4-131,14); use=Pulse.Reflection.Util.fst(131,4-131,14)
      (Pulse.Reflection.Util.exists_lid @u0))
    :qid equation_Pulse.Reflection.Util.exists_lid))
  :named equation_Pulse.Reflection.Util.exists_lid))
; Equation for Pulse.Reflection.Util.forall_lid
;;; Fact-ids: Name Pulse.Reflection.Util.forall_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(135,4-135,14); use=Pulse.Reflection.Util.fst(135,4-135,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(135,4-135,14); use=Pulse.Reflection.Util.fst(135,4-135,14)
     (Pulse.Reflection.Util.forall_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_forall_lid (BoxString (FString_const 7))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(135,4-135,14); use=Pulse.Reflection.Util.fst(135,4-135,14)
      (Pulse.Reflection.Util.forall_lid @u0))
    :qid equation_Pulse.Reflection.Util.forall_lid))
  :named equation_Pulse.Reflection.Util.forall_lid))
; Equation for Pulse.Reflection.Util.inames_lid
;;; Fact-ids: Name Pulse.Reflection.Util.inames_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(785,4-785,14); use=Pulse.Reflection.Util.fst(785,4-785,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(785,4-785,14); use=Pulse.Reflection.Util.fst(785,4-785,14)
     (Pulse.Reflection.Util.inames_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid (BoxString (FString_const 8))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(785,4-785,14); use=Pulse.Reflection.Util.fst(785,4-785,14)
      (Pulse.Reflection.Util.inames_lid @u0))
    :qid equation_Pulse.Reflection.Util.inames_lid))
  :named equation_Pulse.Reflection.Util.inames_lid))
; Equation for Pulse.Reflection.Util.inv_lid
;;; Fact-ids: Name Pulse.Reflection.Util.inv_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(786,4-786,11); use=Pulse.Reflection.Util.fst(786,4-786,11)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(786,4-786,11); use=Pulse.Reflection.Util.fst(786,4-786,11)
     (Pulse.Reflection.Util.inv_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid (BoxString (FString_const 9))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(786,4-786,11); use=Pulse.Reflection.Util.fst(786,4-786,11)
      (Pulse.Reflection.Util.inv_lid @u0))
    :qid equation_Pulse.Reflection.Util.inv_lid))
  :named equation_Pulse.Reflection.Util.inv_lid))
; Equation for Pulse.Reflection.Util.is_unreachable_lid
;;; Fact-ids: Name Pulse.Reflection.Util.is_unreachable_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(48,4-48,22); use=Pulse.Reflection.Util.fst(48,4-48,22)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(48,4-48,22); use=Pulse.Reflection.Util.fst(48,4-48,22)
     (Pulse.Reflection.Util.is_unreachable_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid (BoxString (FString_const 10))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(48,4-48,22); use=Pulse.Reflection.Util.fst(48,4-48,22)
      (Pulse.Reflection.Util.is_unreachable_lid @u0))
    :qid equation_Pulse.Reflection.Util.is_unreachable_lid))
  :named equation_Pulse.Reflection.Util.is_unreachable_lid))
; Equation for Pulse.Reflection.Util.mk_abs_with_name
;;; Fact-ids: Name Pulse.Reflection.Util.mk_abs_with_name; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(270,4-270,20); use=Pulse.Reflection.Util.fst(270,4-270,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Reflection.Util.mk_abs_with_name @x0 @x1 @x2 @x3)
     (FStar.Stubs.Reflection.V2.Builtins.pack_ln
      (FStar.Stubs.Reflection.V2.Data.Tv_Abs (Pulse.Reflection.Util.binder_of_t_q_s @x1 @x2 @x0) @x3)))
    :pattern ((Pulse.Reflection.Util.mk_abs_with_name @x0 @x1 @x2 @x3))
    :qid equation_Pulse.Reflection.Util.mk_abs_with_name))
  :named equation_Pulse.Reflection.Util.mk_abs_with_name))
; Equation for Pulse.Reflection.Util.mk_abs_with_name_and_range
;;; Fact-ids: Name Pulse.Reflection.Util.mk_abs_with_name_and_range; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(271,4-271,30); use=Pulse.Reflection.Util.fst(271,4-271,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Reflection.Util.mk_abs_with_name_and_range @x0 @x1 @x2 @x3 @x4)
     (FStar.Stubs.Reflection.V2.Builtins.pack_ln
      (FStar.Stubs.Reflection.V2.Data.Tv_Abs
       (Pulse.RuntimeUtils.binder_set_range (Pulse.Reflection.Util.binder_of_t_q_s @x2 @x3 @x0) @x1)
       @x4)))
    :pattern ((Pulse.Reflection.Util.mk_abs_with_name_and_range @x0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Reflection.Util.mk_abs_with_name_and_range))
  :named equation_Pulse.Reflection.Util.mk_abs_with_name_and_range))
; Equation for Pulse.Reflection.Util.mk_exists
;;; Fact-ids: Name Pulse.Reflection.Util.mk_exists; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(289,4-289,13); use=Pulse.Reflection.Util.fst(289,4-289,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Reflection.Util.mk_exists @x0 @x1 @x2)
     (FStar.Stubs.Reflection.V2.Builtins.pack_ln
      (FStar.Stubs.Reflection.V2.Data.Tv_App
       (FStar.Stubs.Reflection.V2.Builtins.pack_ln
        (FStar.Stubs.Reflection.V2.Data.Tv_App
         (FStar.Stubs.Reflection.V2.Builtins.pack_ln
          (FStar.Stubs.Reflection.V2.Data.Tv_UInst
           (FStar.Stubs.Reflection.V2.Builtins.pack_fv
            (Pulse.Reflection.Util.exists_lid Dummy_value))
           (Prims.Cons
            U_zero
            FStar.Stubs.Reflection.Types.universe
            @x0
            (Prims.Nil U_zero FStar.Stubs.Reflection.Types.universe))))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          FStar.Stubs.Reflection.Types.term
          FStar.Stubs.Reflection.V2.Data.aqualv
          @x1
          FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok)))
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        U_zero
        FStar.Stubs.Reflection.Types.term
        FStar.Stubs.Reflection.V2.Data.aqualv
        @x2
        FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))))
    :pattern ((Pulse.Reflection.Util.mk_exists @x0 @x1 @x2))
    :qid equation_Pulse.Reflection.Util.mk_exists))
  :named equation_Pulse.Reflection.Util.mk_exists))
; Equation for Pulse.Reflection.Util.mk_forall
;;; Fact-ids: Name Pulse.Reflection.Util.mk_forall; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(294,4-294,13); use=Pulse.Reflection.Util.fst(294,4-294,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Reflection.Util.mk_forall @x0 @x1 @x2)
     (FStar.Stubs.Reflection.V2.Builtins.pack_ln
      (FStar.Stubs.Reflection.V2.Data.Tv_App
       (FStar.Stubs.Reflection.V2.Builtins.pack_ln
        (FStar.Stubs.Reflection.V2.Data.Tv_App
         (FStar.Stubs.Reflection.V2.Builtins.pack_ln
          (FStar.Stubs.Reflection.V2.Data.Tv_UInst
           (FStar.Stubs.Reflection.V2.Builtins.pack_fv
            (Pulse.Reflection.Util.forall_lid Dummy_value))
           (Prims.Cons
            U_zero
            FStar.Stubs.Reflection.Types.universe
            @x0
            (Prims.Nil U_zero FStar.Stubs.Reflection.Types.universe))))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          FStar.Stubs.Reflection.Types.term
          FStar.Stubs.Reflection.V2.Data.aqualv
          @x1
          FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok)))
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        U_zero
        FStar.Stubs.Reflection.Types.term
        FStar.Stubs.Reflection.V2.Data.aqualv
        @x2
        FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))))
    :pattern ((Pulse.Reflection.Util.mk_forall @x0 @x1 @x2))
    :qid equation_Pulse.Reflection.Util.mk_forall))
  :named equation_Pulse.Reflection.Util.mk_forall))
; Equation for Pulse.Reflection.Util.mk_pulse_lib_core_lid
;;; Fact-ids: Name Pulse.Reflection.Util.mk_pulse_lib_core_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(32,4-32,25); use=Pulse.Reflection.Util.fst(32,4-32,25)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid @x0)
     (FStar.List.Tot.Base.op_At
      U_zero
      Prims.string
      (Pulse.Reflection.Util.pulse_lib_core Dummy_value)
      (Prims.Cons U_zero Prims.string @x0 (Prims.Nil U_zero Prims.string))))
    :pattern ((Pulse.Reflection.Util.mk_pulse_lib_core_lid @x0))
    :qid equation_Pulse.Reflection.Util.mk_pulse_lib_core_lid))
  :named equation_Pulse.Reflection.Util.mk_pulse_lib_core_lid))
; Equation for Pulse.Reflection.Util.mk_pulse_lib_forall_lid
;;; Fact-ids: Name Pulse.Reflection.Util.mk_pulse_lib_forall_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(133,4-133,27); use=Pulse.Reflection.Util.fst(133,4-133,27)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Reflection.Util.mk_pulse_lib_forall_lid @x0)
     (FStar.List.Tot.Base.op_At
      U_zero
      Prims.string
      (Pulse.Reflection.Util.pulse_lib_forall Dummy_value)
      (Prims.Cons U_zero Prims.string @x0 (Prims.Nil U_zero Prims.string))))
    :pattern ((Pulse.Reflection.Util.mk_pulse_lib_forall_lid @x0))
    :qid equation_Pulse.Reflection.Util.mk_pulse_lib_forall_lid))
  :named equation_Pulse.Reflection.Util.mk_pulse_lib_forall_lid))
; Equation for Pulse.Reflection.Util.mk_star
;;; Fact-ids: Name Pulse.Reflection.Util.mk_star; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(124,4-124,11); use=Pulse.Reflection.Util.fst(124,4-124,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Reflection.Util.mk_star @x0 @x1)
     (FStar.Stubs.Reflection.V2.Builtins.pack_ln
      (FStar.Stubs.Reflection.V2.Data.Tv_App
       (FStar.Stubs.Reflection.V2.Builtins.pack_ln
        (FStar.Stubs.Reflection.V2.Data.Tv_App
         (FStar.Stubs.Reflection.V2.Builtins.pack_ln
          (FStar.Stubs.Reflection.V2.Data.Tv_FVar
           (FStar.Stubs.Reflection.V2.Builtins.pack_fv (Pulse.Reflection.Util.star_lid Dummy_value))))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          FStar.Stubs.Reflection.Types.term
          FStar.Stubs.Reflection.V2.Data.aqualv
          @x0
          FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok)))
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        U_zero
        FStar.Stubs.Reflection.Types.term
        FStar.Stubs.Reflection.V2.Data.aqualv
        @x1
        FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))))
    :pattern ((Pulse.Reflection.Util.mk_star @x0 @x1))
    :qid equation_Pulse.Reflection.Util.mk_star))
  :named equation_Pulse.Reflection.Util.mk_star))
; Equation for Pulse.Reflection.Util.mk_with_pure
;;; Fact-ids: Name Pulse.Reflection.Util.mk_with_pure; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(318,4-318,16); use=Pulse.Reflection.Util.fst(318,4-318,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Reflection.Util.mk_with_pure @x0 @x1)
     (FStar.Stubs.Reflection.V2.Builtins.pack_ln
      (FStar.Stubs.Reflection.V2.Data.Tv_App
       (FStar.Stubs.Reflection.V2.Builtins.pack_ln
        (FStar.Stubs.Reflection.V2.Data.Tv_App
         (FStar.Stubs.Reflection.V2.Builtins.pack_ln
          (FStar.Stubs.Reflection.V2.Data.Tv_FVar
           (FStar.Stubs.Reflection.V2.Builtins.pack_fv
            (Pulse.Reflection.Util.with_pure_lid Dummy_value))))
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          FStar.Stubs.Reflection.Types.term
          FStar.Stubs.Reflection.V2.Data.aqualv
          @x0
          FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok)))
       (FStar.Pervasives.Native.Mktuple2
        U_zero
        U_zero
        FStar.Stubs.Reflection.Types.term
        FStar.Stubs.Reflection.V2.Data.aqualv
        @x1
        FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))))
    :pattern ((Pulse.Reflection.Util.mk_with_pure @x0 @x1))
    :qid equation_Pulse.Reflection.Util.mk_with_pure))
  :named equation_Pulse.Reflection.Util.mk_with_pure))
; Equation for Pulse.Reflection.Util.pulse_lib_core
;;; Fact-ids: Name Pulse.Reflection.Util.pulse_lib_core; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(31,4-31,18); use=Pulse.Reflection.Util.fst(31,4-31,18)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(31,4-31,18); use=Pulse.Reflection.Util.fst(31,4-31,18)
     (Pulse.Reflection.Util.pulse_lib_core @u0)
     (Prims.Cons
      U_zero
      Prims.string
      (BoxString (FString_const 11))
      (Prims.Cons
       U_zero
       Prims.string
       (BoxString (FString_const 12))
       (Prims.Cons
        U_zero
        Prims.string
        (BoxString (FString_const 13))
        (Prims.Nil U_zero Prims.string)))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(31,4-31,18); use=Pulse.Reflection.Util.fst(31,4-31,18)
      (Pulse.Reflection.Util.pulse_lib_core @u0))
    :qid equation_Pulse.Reflection.Util.pulse_lib_core))
  :named equation_Pulse.Reflection.Util.pulse_lib_core))
; Equation for Pulse.Reflection.Util.pulse_lib_forall
;;; Fact-ids: Name Pulse.Reflection.Util.pulse_lib_forall; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(132,4-132,20); use=Pulse.Reflection.Util.fst(132,4-132,20)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(132,4-132,20); use=Pulse.Reflection.Util.fst(132,4-132,20)
     (Pulse.Reflection.Util.pulse_lib_forall @u0)
     (Prims.Cons
      U_zero
      Prims.string
      (BoxString (FString_const 11))
      (Prims.Cons
       U_zero
       Prims.string
       (BoxString (FString_const 12))
       (Prims.Cons
        U_zero
        Prims.string
        (BoxString (FString_const 14))
        (Prims.Nil U_zero Prims.string)))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(132,4-132,20); use=Pulse.Reflection.Util.fst(132,4-132,20)
      (Pulse.Reflection.Util.pulse_lib_forall @u0))
    :qid equation_Pulse.Reflection.Util.pulse_lib_forall))
  :named equation_Pulse.Reflection.Util.pulse_lib_forall))
; Equation for Pulse.Reflection.Util.pure_lid
;;; Fact-ids: Name Pulse.Reflection.Util.pure_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(130,4-130,12); use=Pulse.Reflection.Util.fst(130,4-130,12)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(130,4-130,12); use=Pulse.Reflection.Util.fst(130,4-130,12)
     (Pulse.Reflection.Util.pure_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid (BoxString (FString_const 15))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(130,4-130,12); use=Pulse.Reflection.Util.fst(130,4-130,12)
      (Pulse.Reflection.Util.pure_lid @u0))
    :qid equation_Pulse.Reflection.Util.pure_lid))
  :named equation_Pulse.Reflection.Util.pure_lid))
; Equation for Pulse.Reflection.Util.slprop_lid
;;; Fact-ids: Name Pulse.Reflection.Util.slprop_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(44,4-44,14); use=Pulse.Reflection.Util.fst(44,4-44,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(44,4-44,14); use=Pulse.Reflection.Util.fst(44,4-44,14)
     (Pulse.Reflection.Util.slprop_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid (BoxString (FString_const 16))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(44,4-44,14); use=Pulse.Reflection.Util.fst(44,4-44,14)
      (Pulse.Reflection.Util.slprop_lid @u0))
    :qid equation_Pulse.Reflection.Util.slprop_lid))
  :named equation_Pulse.Reflection.Util.slprop_lid))
; Equation for Pulse.Reflection.Util.star_lid
;;; Fact-ids: Name Pulse.Reflection.Util.star_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(122,4-122,12); use=Pulse.Reflection.Util.fst(122,4-122,12)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(122,4-122,12); use=Pulse.Reflection.Util.fst(122,4-122,12)
     (Pulse.Reflection.Util.star_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid (BoxString (FString_const 17))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(122,4-122,12); use=Pulse.Reflection.Util.fst(122,4-122,12)
      (Pulse.Reflection.Util.star_lid @u0))
    :qid equation_Pulse.Reflection.Util.star_lid))
  :named equation_Pulse.Reflection.Util.star_lid))
; Equation for Pulse.Reflection.Util.tm_is_unreachable
;;; Fact-ids: Name Pulse.Reflection.Util.tm_is_unreachable; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(49,4-49,21); use=Pulse.Reflection.Util.fst(49,4-49,21)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(49,4-49,21); use=Pulse.Reflection.Util.fst(49,4-49,21)
     (Pulse.Reflection.Util.tm_is_unreachable @u0)
     (FStar.Stubs.Reflection.V2.Builtins.pack_ln
      (FStar.Stubs.Reflection.V2.Data.Tv_FVar
       (FStar.Stubs.Reflection.V2.Builtins.pack_fv
        (Pulse.Reflection.Util.is_unreachable_lid Dummy_value)))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(49,4-49,21); use=Pulse.Reflection.Util.fst(49,4-49,21)
      (Pulse.Reflection.Util.tm_is_unreachable @u0))
    :qid equation_Pulse.Reflection.Util.tm_is_unreachable))
  :named equation_Pulse.Reflection.Util.tm_is_unreachable))
; Equation for Pulse.Reflection.Util.with_pure_lid
;;; Fact-ids: Name Pulse.Reflection.Util.with_pure_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(316,4-316,17); use=Pulse.Reflection.Util.fst(316,4-316,17)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Reflection.Util.fst(316,4-316,17); use=Pulse.Reflection.Util.fst(316,4-316,17)
     (Pulse.Reflection.Util.with_pure_lid @u0)
     (Prims.Cons
      U_zero
      Prims.string
      (BoxString (FString_const 11))
      (Prims.Cons
       U_zero
       Prims.string
       (BoxString (FString_const 12))
       (Prims.Cons
        U_zero
        Prims.string
        (BoxString (FString_const 18))
        (Prims.Cons
         U_zero
         Prims.string
         (BoxString (FString_const 19))
         (Prims.Nil U_zero Prims.string))))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(316,4-316,17); use=Pulse.Reflection.Util.fst(316,4-316,17)
      (Pulse.Reflection.Util.with_pure_lid @u0))
    :qid equation_Pulse.Reflection.Util.with_pure_lid))
  :named equation_Pulse.Reflection.Util.with_pure_lid))
; Equation for Pulse.RuntimeUtils.range
;;; Fact-ids: Name Pulse.RuntimeUtils.range; Namespace Pulse.RuntimeUtils
(assert
 (! (= Pulse.RuntimeUtils.range (FStar.Sealed.sealed U_zero (FStar.Range.range Dummy_value)))
  :named equation_Pulse.RuntimeUtils.range))
; Equation for Pulse.Syntax.Base.as_fv
;;; Fact-ids: Name Pulse.Syntax.Base.as_fv; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(83,4-83,9); use=Pulse.Syntax.Base.fsti(83,4-83,9)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Base.as_fv @x0)
     (Pulse.Syntax.Base.Mkfv @x0 (Pulse.Syntax.Base.range_0 Dummy_value)))
    :pattern ((Pulse.Syntax.Base.as_fv @x0))
    :qid equation_Pulse.Syntax.Base.as_fv))
  :named equation_Pulse.Syntax.Base.as_fv))
; Equation for Pulse.Syntax.Base.binder_attrs_default
;;; Fact-ids: Name Pulse.Syntax.Base.binder_attrs_default; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(386,4-386,24); use=Pulse.Syntax.Base.fsti(386,4-386,24)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Syntax.Base.binder_attrs_default @u0 @x1) (Prims.Nil @u0 @x1))
    :pattern ((Pulse.Syntax.Base.binder_attrs_default @u0 @x1))
    :qid equation_Pulse.Syntax.Base.binder_attrs_default))
  :named equation_Pulse.Syntax.Base.binder_attrs_default))
; Equation for Pulse.Syntax.Base.mk_binder_ppname
;;; Fact-ids: Name Pulse.Syntax.Base.mk_binder_ppname; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(394,4-394,20); use=Pulse.Syntax.Base.fsti(394,4-394,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Syntax.Base.mk_binder_ppname @x0 @x1)
     (Pulse.Syntax.Base.mk_binder_with_attrs
      @x0
      @x1
      (Pulse.Syntax.Base.binder_attrs_default U_zero Pulse.Syntax.Base.term)))
    :pattern ((Pulse.Syntax.Base.mk_binder_ppname @x0 @x1))
    :qid equation_Pulse.Syntax.Base.mk_binder_ppname))
  :named equation_Pulse.Syntax.Base.mk_binder_ppname))
; Equation for Pulse.Syntax.Base.mk_binder_with_attrs
;;; Fact-ids: Name Pulse.Syntax.Base.mk_binder_with_attrs; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(383,4-383,24); use=Pulse.Syntax.Base.fsti(383,4-383,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Syntax.Base.mk_binder_with_attrs @x0 @x1 @x2)
     (Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2))
    :pattern ((Pulse.Syntax.Base.mk_binder_with_attrs @x0 @x1 @x2))
    :qid equation_Pulse.Syntax.Base.mk_binder_with_attrs))
  :named equation_Pulse.Syntax.Base.mk_binder_with_attrs))
; Equation for Pulse.Syntax.Base.mk_ppname
;;; Fact-ids: Name Pulse.Syntax.Base.mk_ppname; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(50,4-50,13); use=Pulse.Syntax.Base.fsti(50,4-50,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Base.mk_ppname @x0 @x1) (Pulse.Syntax.Base.Mkppname0 @x0 @x1))
    :pattern ((Pulse.Syntax.Base.mk_ppname @x0 @x1))
    :qid equation_Pulse.Syntax.Base.mk_ppname))
  :named equation_Pulse.Syntax.Base.mk_ppname))
; Equation for Pulse.Syntax.Base.ppname
;;; Fact-ids: Name Pulse.Syntax.Base.ppname; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.ppname Pulse.Syntax.Base.ppname0) :named equation_Pulse.Syntax.Base.ppname))
; Equation for Pulse.Syntax.Base.range
;;; Fact-ids: Name Pulse.Syntax.Base.range; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.range (FStar.Sealed.sealed U_zero (FStar.Range.range Dummy_value)))
  :named equation_Pulse.Syntax.Base.range))
; Equation for Pulse.Syntax.Base.range_0
;;; Fact-ids: Name Pulse.Syntax.Base.range_0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(35,4-35,11); use=Pulse.Syntax.Base.fsti(35,4-35,11)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Syntax.Base.fsti(35,4-35,11); use=Pulse.Syntax.Base.fsti(35,4-35,11)
     (Pulse.Syntax.Base.range_0 @u0)
     (FStar.Sealed.seal U_zero (FStar.Range.range Dummy_value) (FStar.Range.range_0 Dummy_value)))
    :pattern
     (;; def=Pulse.Syntax.Base.fsti(35,4-35,11); use=Pulse.Syntax.Base.fsti(35,4-35,11)
      (Pulse.Syntax.Base.range_0 @u0))
    :qid equation_Pulse.Syntax.Base.range_0))
  :named equation_Pulse.Syntax.Base.range_0))
; Equation for Pulse.Syntax.Base.slprop
;;; Fact-ids: Name Pulse.Syntax.Base.slprop; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.slprop Pulse.Syntax.Base.term) :named equation_Pulse.Syntax.Base.slprop))
; Equation for Pulse.Syntax.Base.term
;;; Fact-ids: Name Pulse.Syntax.Base.term; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.term FStar.Stubs.Reflection.Types.term)
  :named equation_Pulse.Syntax.Base.term))
; Equation for Pulse.Syntax.Base.typ
;;; Fact-ids: Name Pulse.Syntax.Base.typ; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.typ Pulse.Syntax.Base.term) :named equation_Pulse.Syntax.Base.typ))
; Equation for Pulse.Syntax.Base.universe
;;; Fact-ids: Name Pulse.Syntax.Base.universe; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.universe FStar.Stubs.Reflection.Types.universe)
  :named equation_Pulse.Syntax.Base.universe))
; Equation for Pulse.Syntax.Pure.is_view_of
;;; Fact-ids: Name Pulse.Syntax.Pure.is_view_of; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(375,4-375,14); use=Pulse.Syntax.Pure.fst(375,4-375,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Syntax.Pure.is_view_of @x0 @x1)
     (let ((@lb2 @x0))
      (ite
       (is-Pulse.Syntax.Pure.Tm_Emp @lb2)
       (Prims.eq2 U_zero Pulse.Syntax.Base.term @x1 (Pulse.Syntax.Pure.tm_emp Dummy_value))
       (ite
        (is-Pulse.Syntax.Pure.Tm_IsUnreachable @lb2)
        (Prims.eq2
         U_zero
         FStar.Stubs.Reflection.Types.term
         @x1
         (Pulse.Reflection.Util.tm_is_unreachable Dummy_value))
        (ite
         (is-Pulse.Syntax.Pure.Tm_SLProp @lb2)
         (Prims.eq2 U_zero Pulse.Syntax.Base.term @x1 (Pulse.Syntax.Pure.tm_slprop Dummy_value))
         (ite
          (is-Pulse.Syntax.Pure.Tm_Inames @lb2)
          (Prims.eq2 U_zero Pulse.Syntax.Base.term @x1 (Pulse.Syntax.Pure.tm_inames Dummy_value))
          (ite
           (is-Pulse.Syntax.Pure.Tm_EmpInames @lb2)
           (Prims.eq2
            U_zero
            Pulse.Syntax.Base.term
            @x1
            (Pulse.Syntax.Pure.tm_emp_inames Dummy_value))
           (ite
            (is-Pulse.Syntax.Pure.Tm_Star @lb2)
            (Prims.l_and
             (Prims.l_and
              (Prims.eq2
               U_zero
               Pulse.Syntax.Base.term
               @x1
               (Pulse.Syntax.Pure.tm_star
                (Pulse.Syntax.Pure.Tm_Star_@l @lb2)
                (Pulse.Syntax.Pure.Tm_Star_@r @lb2)))
              (Prims.precedes
               U_zero
               U_zero
               Pulse.Syntax.Base.slprop
               Pulse.Syntax.Base.term
               (Pulse.Syntax.Pure.Tm_Star_@l @lb2)
               @x1))
             (Prims.precedes
              U_zero
              U_zero
              Pulse.Syntax.Base.slprop
              Pulse.Syntax.Base.term
              (Pulse.Syntax.Pure.Tm_Star_@r @lb2)
              @x1))
            (ite
             (is-Pulse.Syntax.Pure.Tm_ExistsSL @lb2)
             (Prims.l_and
              (Prims.l_and
               (Prims.l_and
                (Prims.eq2
                 U_zero
                 Pulse.Syntax.Base.term
                 @x1
                 (Pulse.Syntax.Pure.tm_exists_sl
                  (Pulse.Syntax.Pure.Tm_ExistsSL_@u @lb2)
                  (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2)
                  (Pulse.Syntax.Pure.Tm_ExistsSL_@body @lb2)))
                (Prims.precedes
                 U_zero
                 U_zero
                 Pulse.Syntax.Base.universe
                 Pulse.Syntax.Base.term
                 (Pulse.Syntax.Pure.Tm_ExistsSL_@u @lb2)
                 @x1))
               (Prims.precedes
                U_zero
                U_zero
                Pulse.Syntax.Base.binder
                Pulse.Syntax.Base.term
                (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2)
                @x1))
              (Prims.precedes
               U_zero
               U_zero
               Pulse.Syntax.Base.slprop
               Pulse.Syntax.Base.term
               (Pulse.Syntax.Pure.Tm_ExistsSL_@body @lb2)
               @x1))
             (ite
              (is-Pulse.Syntax.Pure.Tm_ForallSL @lb2)
              (Prims.l_and
               (Prims.l_and
                (Prims.l_and
                 (Prims.eq2
                  U_zero
                  Pulse.Syntax.Base.term
                  @x1
                  (Pulse.Syntax.Pure.tm_forall_sl
                   (Pulse.Syntax.Pure.Tm_ForallSL_@u @lb2)
                   (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2)
                   (Pulse.Syntax.Pure.Tm_ForallSL_@body @lb2)))
                 (Prims.precedes
                  U_zero
                  U_zero
                  Pulse.Syntax.Base.universe
                  Pulse.Syntax.Base.term
                  (Pulse.Syntax.Pure.Tm_ForallSL_@u @lb2)
                  @x1))
                (Prims.precedes
                 U_zero
                 U_zero
                 Pulse.Syntax.Base.binder
                 Pulse.Syntax.Base.term
                 (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2)
                 @x1))
               (Prims.precedes
                U_zero
                U_zero
                Pulse.Syntax.Base.slprop
                Pulse.Syntax.Base.term
                (Pulse.Syntax.Pure.Tm_ForallSL_@body @lb2)
                @x1))
              (ite
               (is-Pulse.Syntax.Pure.Tm_WithPure @lb2)
               (Prims.l_and
                (Prims.l_and
                 (Prims.eq2
                  U_zero
                  Pulse.Syntax.Base.term
                  @x1
                  (Pulse.Syntax.Pure.tm_with_pure
                   (Pulse.Syntax.Pure.Tm_WithPure_@pred @lb2)
                   (Pulse.Syntax.Pure.Tm_WithPure_@n @lb2)
                   (Pulse.Syntax.Pure.Tm_WithPure_@body @lb2)))
                 (Prims.precedes
                  U_zero
                  U_zero
                  Pulse.Syntax.Base.term
                  Pulse.Syntax.Base.term
                  (Pulse.Syntax.Pure.Tm_WithPure_@pred @lb2)
                  @x1))
                (Prims.precedes
                 U_zero
                 U_zero
                 Pulse.Syntax.Base.slprop
                 Pulse.Syntax.Base.term
                 (Pulse.Syntax.Pure.Tm_WithPure_@body @lb2)
                 @x1))
               (ite
                (is-Pulse.Syntax.Pure.Tm_Pure @lb2)
                (Prims.l_and
                 (Prims.eq2
                  U_zero
                  Pulse.Syntax.Base.term
                  @x1
                  (Pulse.Syntax.Pure.tm_pure (Pulse.Syntax.Pure.Tm_Pure_@p @lb2)))
                 (Prims.precedes
                  U_zero
                  U_zero
                  Pulse.Syntax.Base.term
                  Pulse.Syntax.Base.term
                  (Pulse.Syntax.Pure.Tm_Pure_@p @lb2)
                  @x1))
                (ite
                 (is-Pulse.Syntax.Pure.Tm_Inv @lb2)
                 (Prims.l_and
                  (Prims.l_and
                   (Prims.eq2
                    U_zero
                    Pulse.Syntax.Base.term
                    @x1
                    (Pulse.Syntax.Pure.tm_inv
                     (Pulse.Syntax.Pure.Tm_Inv_@iname @lb2)
                     (Pulse.Syntax.Pure.Tm_Inv_@p @lb2)))
                   (Prims.precedes
                    U_zero
                    U_zero
                    Pulse.Syntax.Base.term
                    Pulse.Syntax.Base.term
                    (Pulse.Syntax.Pure.Tm_Inv_@iname @lb2)
                    @x1))
                  (Prims.precedes
                   U_zero
                   U_zero
                   Pulse.Syntax.Base.slprop
                   Pulse.Syntax.Base.term
                   (Pulse.Syntax.Pure.Tm_Inv_@p @lb2)
                   @x1))
                 (ite
                  (is-Pulse.Syntax.Pure.Tm_Unknown @lb2)
                  (Prims.eq2
                   U_zero
                   Pulse.Syntax.Base.term
                   @x1
                   (Pulse.Syntax.Pure.tm_unknown Dummy_value))
                  (ite
                   (is-Pulse.Syntax.Pure.Tm_FStar @lb2)
                   (Prims.eq2
                    U_zero
                    Pulse.Syntax.Base.term
                    (Pulse.Syntax.Pure.Tm_FStar_@_0 @lb2)
                    @x1)
                   Tm_unit)))))))))))))))
    :pattern ((Pulse.Syntax.Pure.is_view_of @x0 @x1))
    :qid equation_Pulse.Syntax.Pure.is_view_of))
  :named equation_Pulse.Syntax.Pure.is_view_of))
; Equation for Pulse.Syntax.Pure.mk_squash
;;; Fact-ids: Name Pulse.Syntax.Pure.mk_squash; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(264,4-264,13); use=Pulse.Syntax.Pure.fst(264,4-264,13)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Pure.mk_squash @x0)
     (Pulse.Syntax.Pure.tm_pureapp
      (Pulse.Syntax.Pure.tm_fvar
       (Pulse.Syntax.Base.as_fv (FStar.Reflection.Const.squash_qn Dummy_value)))
      (FStar.Pervasives.Native.None U_zero Pulse.Syntax.Base.qualifier)
      @x0))
    :pattern ((Pulse.Syntax.Pure.mk_squash @x0))
    :qid equation_Pulse.Syntax.Pure.mk_squash))
  :named equation_Pulse.Syntax.Pure.mk_squash))
; Equation for Pulse.Syntax.Pure.pack_term_view
;;; Fact-ids: Name Pulse.Syntax.Pure.pack_term_view; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(292,4-292,18); use=Pulse.Syntax.Pure.fst(292,4-292,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Syntax.Pure.pack_term_view @x0 @x1)
     (let ((@lb2 @x0))
      (ite
       (is-Pulse.Syntax.Pure.Tm_SLProp @lb2)
       (Pulse.Syntax.Pure.wr
        (FStar.Stubs.Reflection.V2.Builtins.pack_ln
         (FStar.Stubs.Reflection.V2.Data.Tv_FVar
          (FStar.Stubs.Reflection.V2.Builtins.pack_fv (Pulse.Reflection.Util.slprop_lid Dummy_value))))
        @x1)
       (ite
        (is-Pulse.Syntax.Pure.Tm_Emp @lb2)
        (Pulse.Syntax.Pure.wr
         (FStar.Stubs.Reflection.V2.Builtins.pack_ln
          (FStar.Stubs.Reflection.V2.Data.Tv_FVar
           (FStar.Stubs.Reflection.V2.Builtins.pack_fv (Pulse.Reflection.Util.emp_lid Dummy_value))))
         @x1)
        (ite
         (is-Pulse.Syntax.Pure.Tm_IsUnreachable @lb2)
         (Pulse.Syntax.Pure.wr (Pulse.Reflection.Util.tm_is_unreachable Dummy_value) @x1)
         (ite
          (is-Pulse.Syntax.Pure.Tm_Inv @lb2)
          (FStar.Stubs.Reflection.V2.Builtins.pack_ln
           (FStar.Stubs.Reflection.V2.Data.Tv_App
            (FStar.Stubs.Reflection.V2.Builtins.pack_ln
             (FStar.Stubs.Reflection.V2.Data.Tv_App
              (FStar.Stubs.Reflection.V2.Builtins.pack_ln
               (FStar.Stubs.Reflection.V2.Data.Tv_FVar
                (FStar.Stubs.Reflection.V2.Builtins.pack_fv
                 (Pulse.Reflection.Util.inv_lid Dummy_value))))
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.Types.term
               FStar.Stubs.Reflection.V2.Data.aqualv
               (Pulse.Syntax.Pure.Tm_Inv_@iname @lb2)
               FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok)))
            (FStar.Pervasives.Native.Mktuple2
             U_zero
             U_zero
             FStar.Stubs.Reflection.Types.term
             FStar.Stubs.Reflection.V2.Data.aqualv
             (Pulse.Syntax.Pure.Tm_Inv_@p @lb2)
             FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok)))
          (ite
           (is-Pulse.Syntax.Pure.Tm_Pure @lb2)
           (Pulse.Syntax.Pure.wr
            (FStar.Stubs.Reflection.V2.Builtins.pack_ln
             (FStar.Stubs.Reflection.V2.Data.Tv_App
              (FStar.Stubs.Reflection.V2.Builtins.pack_ln
               (FStar.Stubs.Reflection.V2.Data.Tv_FVar
                (FStar.Stubs.Reflection.V2.Builtins.pack_fv
                 (Pulse.Reflection.Util.pure_lid Dummy_value))))
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.Types.term
               FStar.Stubs.Reflection.V2.Data.aqualv
               (Pulse.Syntax.Pure.Tm_Pure_@p @lb2)
               FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok)))
            @x1)
           (ite
            (is-Pulse.Syntax.Pure.Tm_Star @lb2)
            (Pulse.Syntax.Pure.wr
             (Pulse.Reflection.Util.mk_star
              (Pulse.Syntax.Pure.Tm_Star_@l @lb2)
              (Pulse.Syntax.Pure.Tm_Star_@r @lb2))
             @x1)
            (ite
             (is-Pulse.Syntax.Pure.Tm_ExistsSL @lb2)
             (let ((@lb3 (Pulse.Syntax.Pure.uu___is_Tm_ExistsSL @x0)))
              (ite
               (= @lb3 (BoxBool true))
               (Pulse.Syntax.Pure.wr
                (Pulse.Reflection.Util.mk_exists
                 (Pulse.Syntax.Pure.Tm_ExistsSL_@u @lb2)
                 (Pulse.Syntax.Pure.wr
                  (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty
                   (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2))
                  (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                   (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                    (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2))))
                 (Pulse.Reflection.Util.mk_abs_with_name_and_range
                  (Pulse.Syntax.Base.__proj__Mkppname0__item__name
                   (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                    (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2)))
                  (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                   (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                    (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2)))
                  (Pulse.Syntax.Pure.wr
                   (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty
                    (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2))
                   (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                    (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                     (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2))))
                  FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok
                  (Pulse.Syntax.Pure.Tm_ExistsSL_@body @lb2)))
                @x1)
               (Pulse.Syntax.Pure.wr
                (Pulse.Reflection.Util.mk_forall
                 (Pulse.Syntax.Pure.Tm_ExistsSL_@u @lb2)
                 (Pulse.Syntax.Pure.wr
                  (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty
                   (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2))
                  (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                   (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                    (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2))))
                 (Pulse.Reflection.Util.mk_abs_with_name_and_range
                  (Pulse.Syntax.Base.__proj__Mkppname0__item__name
                   (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                    (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2)))
                  (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                   (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                    (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2)))
                  (Pulse.Syntax.Pure.wr
                   (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty
                    (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2))
                   (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                    (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                     (Pulse.Syntax.Pure.Tm_ExistsSL_@b @lb2))))
                  FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok
                  (Pulse.Syntax.Pure.Tm_ExistsSL_@body @lb2)))
                @x1)))
             (ite
              (is-Pulse.Syntax.Pure.Tm_ForallSL @lb2)
              (let ((@lb3 (Pulse.Syntax.Pure.uu___is_Tm_ExistsSL @x0)))
               (ite
                (= @lb3 (BoxBool true))
                (Pulse.Syntax.Pure.wr
                 (Pulse.Reflection.Util.mk_exists
                  (Pulse.Syntax.Pure.Tm_ForallSL_@u @lb2)
                  (Pulse.Syntax.Pure.wr
                   (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty
                    (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2))
                   (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                    (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                     (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2))))
                  (Pulse.Reflection.Util.mk_abs_with_name_and_range
                   (Pulse.Syntax.Base.__proj__Mkppname0__item__name
                    (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                     (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2)))
                   (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                    (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                     (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2)))
                   (Pulse.Syntax.Pure.wr
                    (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty
                     (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2))
                    (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                     (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                      (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2))))
                   FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok
                   (Pulse.Syntax.Pure.Tm_ForallSL_@body @lb2)))
                 @x1)
                (Pulse.Syntax.Pure.wr
                 (Pulse.Reflection.Util.mk_forall
                  (Pulse.Syntax.Pure.Tm_ForallSL_@u @lb2)
                  (Pulse.Syntax.Pure.wr
                   (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty
                    (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2))
                   (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                    (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                     (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2))))
                  (Pulse.Reflection.Util.mk_abs_with_name_and_range
                   (Pulse.Syntax.Base.__proj__Mkppname0__item__name
                    (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                     (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2)))
                   (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                    (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                     (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2)))
                   (Pulse.Syntax.Pure.wr
                    (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty
                     (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2))
                    (Pulse.Syntax.Base.__proj__Mkppname0__item__range
                     (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname
                      (Pulse.Syntax.Pure.Tm_ForallSL_@b @lb2))))
                   FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok
                   (Pulse.Syntax.Pure.Tm_ForallSL_@body @lb2)))
                 @x1)))
              (ite
               (is-Pulse.Syntax.Pure.Tm_WithPure @lb2)
               (Pulse.Syntax.Pure.wr
                (Pulse.Reflection.Util.mk_with_pure
                 (Pulse.Syntax.Pure.Tm_WithPure_@pred @lb2)
                 (Pulse.Reflection.Util.mk_abs_with_name
                  (Pulse.Syntax.Base.__proj__Mkppname0__item__name
                   (Pulse.Syntax.Pure.Tm_WithPure_@n @lb2))
                  (Pulse.Syntax.Pure.mk_squash (Pulse.Syntax.Pure.Tm_WithPure_@pred @lb2))
                  FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok
                  (Pulse.Syntax.Pure.Tm_WithPure_@body @lb2)))
                @x1)
               (ite
                (is-Pulse.Syntax.Pure.Tm_Inames @lb2)
                (Pulse.Syntax.Pure.wr
                 (FStar.Stubs.Reflection.V2.Builtins.pack_ln
                  (FStar.Stubs.Reflection.V2.Data.Tv_FVar
                   (FStar.Stubs.Reflection.V2.Builtins.pack_fv
                    (Pulse.Reflection.Util.inames_lid Dummy_value))))
                 @x1)
                (ite
                 (is-Pulse.Syntax.Pure.Tm_EmpInames @lb2)
                 (Pulse.Syntax.Pure.wr
                  (FStar.Stubs.Reflection.V2.Builtins.pack_ln
                   (FStar.Stubs.Reflection.V2.Data.Tv_FVar
                    (FStar.Stubs.Reflection.V2.Builtins.pack_fv
                     (Pulse.Reflection.Util.emp_inames_lid Dummy_value))))
                  @x1)
                 (ite
                  (is-Pulse.Syntax.Pure.Tm_Unknown @lb2)
                  (Pulse.Syntax.Pure.wr
                   (FStar.Stubs.Reflection.V2.Builtins.pack_ln
                    FStar.Stubs.Reflection.V2.Data.Tv_Unknown@tok)
                   @x1)
                  (ite
                   (is-Pulse.Syntax.Pure.Tm_FStar @lb2)
                   (Pulse.Syntax.Pure.wr (Pulse.Syntax.Pure.Tm_FStar_@_0 @lb2) @x1)
                   Tm_unit)))))))))))))))
    :pattern ((Pulse.Syntax.Pure.pack_term_view @x0 @x1))
    :qid equation_Pulse.Syntax.Pure.pack_term_view))
  :named equation_Pulse.Syntax.Pure.pack_term_view))
; Equation for Pulse.Syntax.Pure.pack_term_view_wr
;;; Fact-ids: Name Pulse.Syntax.Pure.pack_term_view_wr; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(342,4-342,21); use=Pulse.Syntax.Pure.fst(342,4-342,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Pure.pack_term_view_wr @x0 @x1) (Pulse.Syntax.Pure.pack_term_view @x0 @x1))
    :pattern ((Pulse.Syntax.Pure.pack_term_view_wr @x0 @x1))
    :qid equation_Pulse.Syntax.Pure.pack_term_view_wr))
  :named equation_Pulse.Syntax.Pure.pack_term_view_wr))
; Equation for Pulse.Syntax.Pure.tm_emp
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_emp; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(345,4-345,10); use=Pulse.Syntax.Pure.fst(345,4-345,10)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Syntax.Pure.fst(345,4-345,10); use=Pulse.Syntax.Pure.fst(345,4-345,10)
     (Pulse.Syntax.Pure.tm_emp @u0)
     (Pulse.Syntax.Pure.pack_term_view_wr
      Pulse.Syntax.Pure.Tm_Emp@tok
      (Pulse.Syntax.Base.range_0 Dummy_value)))
    :pattern
     (;; def=Pulse.Syntax.Pure.fst(345,4-345,10); use=Pulse.Syntax.Pure.fst(345,4-345,10)
      (Pulse.Syntax.Pure.tm_emp @u0))
    :qid equation_Pulse.Syntax.Pure.tm_emp))
  :named equation_Pulse.Syntax.Pure.tm_emp))
; Equation for Pulse.Syntax.Pure.tm_emp_inames
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_emp_inames; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(346,4-346,17); use=Pulse.Syntax.Pure.fst(346,4-346,17)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Syntax.Pure.fst(346,4-346,17); use=Pulse.Syntax.Pure.fst(346,4-346,17)
     (Pulse.Syntax.Pure.tm_emp_inames @u0)
     (Pulse.Syntax.Pure.pack_term_view_wr
      Pulse.Syntax.Pure.Tm_EmpInames@tok
      (Pulse.Syntax.Base.range_0 Dummy_value)))
    :pattern
     (;; def=Pulse.Syntax.Pure.fst(346,4-346,17); use=Pulse.Syntax.Pure.fst(346,4-346,17)
      (Pulse.Syntax.Pure.tm_emp_inames @u0))
    :qid equation_Pulse.Syntax.Pure.tm_emp_inames))
  :named equation_Pulse.Syntax.Pure.tm_emp_inames))
; Equation for Pulse.Syntax.Pure.tm_exists_sl
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_exists_sl; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(355,4-355,16); use=Pulse.Syntax.Pure.fst(355,4-355,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Syntax.Pure.tm_exists_sl @x0 @x1 @x2)
     (Pulse.Syntax.Pure.pack_term_view
      (Pulse.Syntax.Pure.Tm_ExistsSL @x0 @x1 @x2)
      (Pulse.RuntimeUtils.union_ranges
       (Pulse.RuntimeUtils.range_of_term (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty @x1))
       (Pulse.RuntimeUtils.range_of_term @x2))))
    :pattern ((Pulse.Syntax.Pure.tm_exists_sl @x0 @x1 @x2))
    :qid equation_Pulse.Syntax.Pure.tm_exists_sl))
  :named equation_Pulse.Syntax.Pure.tm_exists_sl))
; Equation for Pulse.Syntax.Pure.tm_forall_sl
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_forall_sl; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(358,4-358,16); use=Pulse.Syntax.Pure.fst(358,4-358,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Syntax.Pure.tm_forall_sl @x0 @x1 @x2)
     (Pulse.Syntax.Pure.pack_term_view
      (Pulse.Syntax.Pure.Tm_ForallSL @x0 @x1 @x2)
      (Pulse.RuntimeUtils.union_ranges
       (Pulse.RuntimeUtils.range_of_term (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty @x1))
       (Pulse.RuntimeUtils.range_of_term @x2))))
    :pattern ((Pulse.Syntax.Pure.tm_forall_sl @x0 @x1 @x2))
    :qid equation_Pulse.Syntax.Pure.tm_forall_sl))
  :named equation_Pulse.Syntax.Pure.tm_forall_sl))
; Equation for Pulse.Syntax.Pure.tm_fvar
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_fvar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(56,4-56,11); use=Pulse.Syntax.Pure.fst(56,4-56,11)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Pure.tm_fvar @x0)
     (Pulse.RuntimeUtils.set_range
      (FStar.Stubs.Reflection.V2.Builtins.pack_ln
       (FStar.Stubs.Reflection.V2.Data.Tv_FVar
        (FStar.Stubs.Reflection.V2.Builtins.pack_fv
         (Pulse.Syntax.Base.__proj__Mkfv__item__fv_name @x0))))
      (Pulse.Syntax.Base.__proj__Mkfv__item__fv_range @x0)))
    :pattern ((Pulse.Syntax.Pure.tm_fvar @x0))
    :qid equation_Pulse.Syntax.Pure.tm_fvar))
  :named equation_Pulse.Syntax.Pure.tm_fvar))
; Equation for Pulse.Syntax.Pure.tm_inames
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_inames; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(344,4-344,13); use=Pulse.Syntax.Pure.fst(344,4-344,13)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Syntax.Pure.fst(344,4-344,13); use=Pulse.Syntax.Pure.fst(344,4-344,13)
     (Pulse.Syntax.Pure.tm_inames @u0)
     (Pulse.Syntax.Pure.pack_term_view_wr
      Pulse.Syntax.Pure.Tm_Inames@tok
      (Pulse.Syntax.Base.range_0 Dummy_value)))
    :pattern
     (;; def=Pulse.Syntax.Pure.fst(344,4-344,13); use=Pulse.Syntax.Pure.fst(344,4-344,13)
      (Pulse.Syntax.Pure.tm_inames @u0))
    :qid equation_Pulse.Syntax.Pure.tm_inames))
  :named equation_Pulse.Syntax.Pure.tm_inames))
; Equation for Pulse.Syntax.Pure.tm_inv
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_inv; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(362,4-362,10); use=Pulse.Syntax.Pure.fst(362,4-362,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Syntax.Pure.tm_inv @x0 @x1)
     (Pulse.Syntax.Pure.pack_term_view
      (Pulse.Syntax.Pure.Tm_Inv @x0 @x1)
      (Pulse.RuntimeUtils.union_ranges
       (Pulse.RuntimeUtils.range_of_term @x0)
       (Pulse.RuntimeUtils.range_of_term @x1))))
    :pattern ((Pulse.Syntax.Pure.tm_inv @x0 @x1))
    :qid equation_Pulse.Syntax.Pure.tm_inv))
  :named equation_Pulse.Syntax.Pure.tm_inv))
; Equation for Pulse.Syntax.Pure.tm_pure
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_pure; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(348,4-348,11); use=Pulse.Syntax.Pure.fst(348,4-348,11)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Pure.tm_pure @x0)
     (Pulse.Syntax.Pure.pack_term_view
      (Pulse.Syntax.Pure.Tm_Pure @x0)
      (Pulse.RuntimeUtils.range_of_term @x0)))
    :pattern ((Pulse.Syntax.Pure.tm_pure @x0))
    :qid equation_Pulse.Syntax.Pure.tm_pure))
  :named equation_Pulse.Syntax.Pure.tm_pure))
; Equation for Pulse.Syntax.Pure.tm_pureapp
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_pureapp; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(81,4-81,14); use=Pulse.Syntax.Pure.fst(81,4-81,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Syntax.Pure.tm_pureapp @x0 @x1 @x2)
     (Pulse.RuntimeUtils.set_range
      (FStar.Reflection.V2.Derived.mk_app
       @x0
       (Prims.Cons
        U_zero
        FStar.Stubs.Reflection.V2.Data.argv
        (FStar.Pervasives.Native.Mktuple2
         U_zero
         U_zero
         FStar.Stubs.Reflection.Types.term
         FStar.Stubs.Reflection.V2.Data.aqualv
         @x2
         (Pulse.Elaborate.Pure.elab_qual_for_application @x1))
        (Prims.Nil U_zero FStar.Stubs.Reflection.V2.Data.argv)))
      (Pulse.RuntimeUtils.union_ranges
       (Pulse.RuntimeUtils.range_of_term @x0)
       (Pulse.RuntimeUtils.range_of_term @x2))))
    :pattern ((Pulse.Syntax.Pure.tm_pureapp @x0 @x1 @x2))
    :qid equation_Pulse.Syntax.Pure.tm_pureapp))
  :named equation_Pulse.Syntax.Pure.tm_pureapp))
; Equation for Pulse.Syntax.Pure.tm_slprop
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_slprop; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(343,4-343,13); use=Pulse.Syntax.Pure.fst(343,4-343,13)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Syntax.Pure.fst(343,4-343,13); use=Pulse.Syntax.Pure.fst(343,4-343,13)
     (Pulse.Syntax.Pure.tm_slprop @u0)
     (Pulse.Syntax.Pure.pack_term_view_wr
      Pulse.Syntax.Pure.Tm_SLProp@tok
      (Pulse.Syntax.Base.range_0 Dummy_value)))
    :pattern
     (;; def=Pulse.Syntax.Pure.fst(343,4-343,13); use=Pulse.Syntax.Pure.fst(343,4-343,13)
      (Pulse.Syntax.Pure.tm_slprop @u0))
    :qid equation_Pulse.Syntax.Pure.tm_slprop))
  :named equation_Pulse.Syntax.Pure.tm_slprop))
; Equation for Pulse.Syntax.Pure.tm_star
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_star; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(349,4-349,11); use=Pulse.Syntax.Pure.fst(349,4-349,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (Pulse.Syntax.Pure.tm_star @x0 @x1)
     (Pulse.Syntax.Pure.pack_term_view
      (Pulse.Syntax.Pure.Tm_Star @x0 @x1)
      (Pulse.RuntimeUtils.union_ranges
       (Pulse.RuntimeUtils.range_of_term @x0)
       (Pulse.RuntimeUtils.range_of_term @x1))))
    :pattern ((Pulse.Syntax.Pure.tm_star @x0 @x1))
    :qid equation_Pulse.Syntax.Pure.tm_star))
  :named equation_Pulse.Syntax.Pure.tm_star))
; Equation for Pulse.Syntax.Pure.tm_unknown
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_unknown; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(347,4-347,14); use=Pulse.Syntax.Pure.fst(347,4-347,14)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Syntax.Pure.fst(347,4-347,14); use=Pulse.Syntax.Pure.fst(347,4-347,14)
     (Pulse.Syntax.Pure.tm_unknown @u0)
     (Pulse.Syntax.Pure.pack_term_view_wr
      Pulse.Syntax.Pure.Tm_Unknown@tok
      (Pulse.Syntax.Base.range_0 Dummy_value)))
    :pattern
     (;; def=Pulse.Syntax.Pure.fst(347,4-347,14); use=Pulse.Syntax.Pure.fst(347,4-347,14)
      (Pulse.Syntax.Pure.tm_unknown @u0))
    :qid equation_Pulse.Syntax.Pure.tm_unknown))
  :named equation_Pulse.Syntax.Pure.tm_unknown))
; Equation for Pulse.Syntax.Pure.tm_with_pure
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_with_pure; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(352,4-352,16); use=Pulse.Syntax.Pure.fst(352,4-352,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Syntax.Pure.tm_with_pure @x0 @x1 @x2)
     (Pulse.Syntax.Pure.pack_term_view
      (Pulse.Syntax.Pure.Tm_WithPure @x0 @x1 @x2)
      (Pulse.RuntimeUtils.union_ranges
       (Pulse.RuntimeUtils.range_of_term @x0)
       (Pulse.RuntimeUtils.range_of_term @x2))))
    :pattern ((Pulse.Syntax.Pure.tm_with_pure @x0 @x1 @x2))
    :qid equation_Pulse.Syntax.Pure.tm_with_pure))
  :named equation_Pulse.Syntax.Pure.tm_with_pure))
; Equation for Pulse.Syntax.Pure.wr
;;; Fact-ids: Name Pulse.Syntax.Pure.wr; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(290,4-290,6); use=Pulse.Syntax.Pure.fst(290,4-290,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Pure.wr @x0 @x1) (Pulse.RuntimeUtils.set_range @x0 @x1))
    :pattern ((Pulse.Syntax.Pure.wr @x0 @x1))
    :qid equation_Pulse.Syntax.Pure.wr))
  :named equation_Pulse.Syntax.Pure.wr))
; Equation for fuel-instrumented recursive function: FStar.List.Tot.Base.append
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (=
      (FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x3))
       (ite
        (is-Prims.Nil @lb5)
        @x4
        (ite
         (is-Prims.Cons @lb5)
         (Prims.Cons
          @u1
          @x2
          (Prims.Cons_@hd @lb5)
          (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 (Prims.Cons_@tl @lb5) @x4))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
  :named equation_with_fuel_FStar.List.Tot.Base.append.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.Reflection.V2.Collect.collect_app_ln'
;;; Fact-ids: Name FStar.Reflection.V2.Collect.collect_app_ln'; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(29,8-29,23); use=FStar.Reflection.V2.Collect.fst(29,8-29,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))
      (HasType @x2 FStar.Stubs.Reflection.Types.term))
     (=
      (FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 (FStar.Reflection.V2.Collect.inspect_ln_unascribe @x2)))
       (ite
        (is-FStar.Stubs.Reflection.V2.Data.Tv_App @lb3)
        (FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented
         @u0
         (Prims.Cons
          U_zero
          FStar.Stubs.Reflection.V2.Data.argv
          (FStar.Stubs.Reflection.V2.Data.Tv_App_@a @lb3)
          @x1)
         (FStar.Stubs.Reflection.V2.Data.Tv_App_@hd @lb3))
        (FStar.Pervasives.Native.Mktuple2
         U_zero
         U_zero
         FStar.Stubs.Reflection.Types.term
         (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv)
         @x2
         @x1)))))
    :weight 0
    :pattern ((FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented))
  :named equation_with_fuel_FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.Reflection.V2.Collect.inspect_ln_unascribe
;;; Fact-ids: Name FStar.Reflection.V2.Collect.inspect_ln_unascribe; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(22,8-22,28); use=FStar.Reflection.V2.Collect.fst(22,8-22,28)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 FStar.Stubs.Reflection.Types.term)
     (=
      (FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 (FStar.Stubs.Reflection.V2.Builtins.inspect_ln @x1)))
       (ite
        (is-FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @lb2)
        (FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented
         @u0
         (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@e @lb2))
        (ite
         (is-FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @lb2)
         (FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented
          @u0
          (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@e @lb2))
         @lb2)))))
    :weight 0
    :pattern ((FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented))
  :named equation_with_fuel_FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented))
; Equation for fuel-instrumented recursive function: FStar.Reflection.V2.Derived.mk_app
;;; Fact-ids: Name FStar.Reflection.V2.Derived.mk_app; Namespace FStar.Reflection.V2.Derived
(assert
 (! ;; def=FStar.Reflection.V2.Derived.fst(91,8-91,14); use=FStar.Reflection.V2.Derived.fst(91,8-91,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 FStar.Stubs.Reflection.Types.term)
      (HasType @x2 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv)))
     (=
      (FStar.Reflection.V2.Derived.mk_app.fuel_instrumented (SFuel @u0) @x1 @x2)
      (let ((@lb3 @x2))
       (ite
        (is-Prims.Nil @lb3)
        @x1
        (ite
         (is-Prims.Cons @lb3)
         (FStar.Reflection.V2.Derived.mk_app.fuel_instrumented
          @u0
          (FStar.Stubs.Reflection.V2.Builtins.pack_ln
           (FStar.Stubs.Reflection.V2.Data.Tv_App @x1 (Prims.Cons_@hd @lb3)))
          (Prims.Cons_@tl @lb3))
         Tm_unit)))))
    :weight 0
    :pattern ((FStar.Reflection.V2.Derived.mk_app.fuel_instrumented (SFuel @u0) @x1 @x2))
    :qid equation_with_fuel_FStar.Reflection.V2.Derived.mk_app.fuel_instrumented))
  :named equation_with_fuel_FStar.Reflection.V2.Derived.mk_app.fuel_instrumented))
; Equation for fuel-instrumented recursive function: Pulse.Syntax.Pure.inspect_term
;;; Fact-ids: Name Pulse.Syntax.Pure.inspect_term; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(403,8-403,20); use=Pulse.Syntax.Pure.fst(403,8-403,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 FStar.Stubs.Reflection.Types.term)
     (=
      (Pulse.Syntax.Pure.inspect_term.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 (FStar.Stubs.Reflection.V2.Builtins.inspect_ln @x1)))
       (ite
        (is-FStar.Stubs.Reflection.V2.Data.Tv_FVar @lb2)
        (let
          ((@lb3
            (Prims.op_Equality
             (Prims.list U_zero Prims.string)
             (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
              (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v @lb2))
             (Pulse.Reflection.Util.slprop_lid Dummy_value))))
         (ite
          (= @lb3 (BoxBool true))
          Pulse.Syntax.Pure.Tm_SLProp@tok
          (let
            ((@lb4
              (Prims.op_Equality
               (Prims.list U_zero Prims.string)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v @lb2))
               (Pulse.Reflection.Util.emp_lid Dummy_value))))
           (ite
            (= @lb4 (BoxBool true))
            Pulse.Syntax.Pure.Tm_Emp@tok
            (let
              ((@lb5
                (Prims.op_Equality
                 (Prims.list U_zero Prims.string)
                 (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                  (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v @lb2))
                 (Pulse.Reflection.Util.is_unreachable_lid Dummy_value))))
             (ite
              (= @lb5 (BoxBool true))
              Pulse.Syntax.Pure.Tm_IsUnreachable@tok
              (let
                ((@lb6
                  (Prims.op_Equality
                   (Prims.list U_zero Prims.string)
                   (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                    (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v @lb2))
                   (Pulse.Reflection.Util.inames_lid Dummy_value))))
               (ite
                (= @lb6 (BoxBool true))
                Pulse.Syntax.Pure.Tm_Inames@tok
                (let
                  ((@lb7
                    (Prims.op_Equality
                     (Prims.list U_zero Prims.string)
                     (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                      (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v @lb2))
                     (Pulse.Reflection.Util.emp_inames_lid Dummy_value))))
                 (ite
                  (= @lb7 (BoxBool true))
                  Pulse.Syntax.Pure.Tm_EmpInames@tok
                  (Pulse.Syntax.Pure.Tm_FStar @x1)))))))))))
        (ite
         (is-FStar.Stubs.Reflection.V2.Data.Tv_App @lb2)
         (let ((@lb3 (FStar.Reflection.V2.Collect.collect_app_ln @x1)))
          (let
            ((@lb4
              (FStar.Pervasives.Native.Mktuple2
               U_zero
               U_zero
               FStar.Stubs.Reflection.V2.Data.term_view
               (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv)
               (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                (FStar.Pervasives.Native.Mktuple2_@_1 @lb3))
               (FStar.Pervasives.Native.Mktuple2_@_2 @lb3))))
           (ite
            (and
             (is-FStar.Stubs.Reflection.V2.Data.Tv_FVar (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
             (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))
             (is-Prims.Cons (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
             (is-Prims.Nil
              (Prims.Cons_@tl (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))))
            (let
              ((@lb5
                (Prims.op_Equality
                 (Prims.list U_zero Prims.string)
                 (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                  (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v
                   (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                 (Pulse.Reflection.Util.star_lid Dummy_value))))
             (ite
              (= @lb5 (BoxBool true))
              (Pulse.Syntax.Pure.Tm_Star
               (FStar.Pervasives.Native.fst
                U_zero
                U_zero
                FStar.Stubs.Reflection.Types.term
                FStar.Stubs.Reflection.V2.Data.aqualv
                (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
               (FStar.Pervasives.Native.fst
                U_zero
                U_zero
                FStar.Stubs.Reflection.Types.term
                FStar.Stubs.Reflection.V2.Data.aqualv
                (Prims.Cons_@hd (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))))
              (let
                ((@lb6
                  (Prims.op_Equality
                   (Prims.list U_zero Prims.string)
                   (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                    (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v
                     (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                   (Pulse.Reflection.Util.inv_lid Dummy_value))))
               (ite
                (= @lb6 (BoxBool true))
                (Pulse.Syntax.Pure.Tm_Inv
                 (FStar.Pervasives.Native.fst
                  U_zero
                  U_zero
                  FStar.Stubs.Reflection.Types.term
                  FStar.Stubs.Reflection.V2.Data.aqualv
                  (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
                 (FStar.Pervasives.Native.fst
                  U_zero
                  U_zero
                  FStar.Stubs.Reflection.Types.term
                  FStar.Stubs.Reflection.V2.Data.aqualv
                  (Prims.Cons_@hd (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))))
                (let
                  ((@lb7
                    (Prims.op_Equality
                     (Prims.list U_zero Prims.string)
                     (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                      (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v
                       (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                     (Pulse.Reflection.Util.with_pure_lid Dummy_value))))
                 (ite
                  (= @lb7 (BoxBool true))
                  (let
                    ((@lb8
                      (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                       (FStar.Pervasives.Native.fst
                        U_zero
                        U_zero
                        FStar.Stubs.Reflection.Types.term
                        FStar.Stubs.Reflection.V2.Data.aqualv
                        (Prims.Cons_@hd (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))))))
                   (ite
                    (is-FStar.Stubs.Reflection.V2.Data.Tv_Abs @lb8)
                    (Pulse.Syntax.Pure.Tm_WithPure
                     (FStar.Pervasives.Native.fst
                      U_zero
                      U_zero
                      FStar.Stubs.Reflection.Types.term
                      FStar.Stubs.Reflection.V2.Data.aqualv
                      (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
                     (Pulse.Syntax.Base.mk_ppname
                      (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname
                       (FStar.Stubs.Reflection.V2.Builtins.inspect_binder
                        (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv @lb8)))
                      (Pulse.RuntimeUtils.binder_range
                       (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv @lb8)))
                     (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@body @lb8))
                    (Pulse.Syntax.Pure.Tm_FStar @x1)))
                  (Pulse.Syntax.Pure.Tm_FStar @x1)))))))
            (ite
             (and
              (is-FStar.Stubs.Reflection.V2.Data.Tv_UInst
               (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
              (is-Prims.Cons
               (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@us
                (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
              (is-Prims.Nil
               (Prims.Cons_@tl
                (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@us
                 (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))))
              (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))
              (is-Prims.Cons (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
              (is-Prims.Nil
               (Prims.Cons_@tl (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))))
             (let
               ((@lb5
                 (Prims.op_BarBar
                  (Prims.op_Equality
                   (Prims.list U_zero Prims.string)
                   (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                    (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@v
                     (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                   (Pulse.Reflection.Util.exists_lid Dummy_value))
                  (Prims.op_Equality
                   (Prims.list U_zero Prims.string)
                   (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                    (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@v
                     (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                   (Pulse.Reflection.Util.forall_lid Dummy_value)))))
              (ite
               (= @lb5 (BoxBool true))
               (let
                 ((@lb6
                   (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                    (FStar.Pervasives.Native.fst
                     U_zero
                     U_zero
                     FStar.Stubs.Reflection.Types.term
                     FStar.Stubs.Reflection.V2.Data.aqualv
                     (Prims.Cons_@hd (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))))))
                (ite
                 (is-FStar.Stubs.Reflection.V2.Data.Tv_Abs @lb6)
                 (let
                   ((@lb7
                     (Prims.op_Equality
                      (Prims.list U_zero Prims.string)
                      (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                       (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@v
                        (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                      (Pulse.Reflection.Util.exists_lid Dummy_value))))
                  (ite
                   (= @lb7 (BoxBool true))
                   (Pulse.Syntax.Pure.Tm_ExistsSL
                    (Prims.Cons_@hd
                     (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@us
                      (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                    (Pulse.Syntax.Base.mk_binder_ppname
                     (FStar.Pervasives.Native.fst
                      U_zero
                      U_zero
                      FStar.Stubs.Reflection.Types.term
                      FStar.Stubs.Reflection.V2.Data.aqualv
                      (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
                     (Pulse.Syntax.Base.mk_ppname
                      (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname
                       (FStar.Stubs.Reflection.V2.Builtins.inspect_binder
                        (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv @lb6)))
                      (Pulse.RuntimeUtils.binder_range
                       (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv @lb6))))
                    (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@body @lb6))
                   (Pulse.Syntax.Pure.Tm_ForallSL
                    (Prims.Cons_@hd
                     (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@us
                      (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                    (Pulse.Syntax.Base.mk_binder_ppname
                     (FStar.Pervasives.Native.fst
                      U_zero
                      U_zero
                      FStar.Stubs.Reflection.Types.term
                      FStar.Stubs.Reflection.V2.Data.aqualv
                      (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb4)))
                     (Pulse.Syntax.Base.mk_ppname
                      (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname
                       (FStar.Stubs.Reflection.V2.Builtins.inspect_binder
                        (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv @lb6)))
                      (Pulse.RuntimeUtils.binder_range
                       (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv @lb6))))
                    (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@body @lb6))))
                 (Pulse.Syntax.Pure.Tm_FStar @x1)))
               (Pulse.Syntax.Pure.Tm_FStar @x1)))
             (ite
              (and
               (is-FStar.Stubs.Reflection.V2.Data.Tv_FVar
                (FStar.Pervasives.Native.Mktuple2_@_1 @lb4))
               (is-Prims.Cons (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))
               (is-Prims.Nil (Prims.Cons_@tl (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
              (let
                ((@lb5
                  (Prims.op_Equality
                   (Prims.list U_zero Prims.string)
                   (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                    (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v
                     (FStar.Pervasives.Native.Mktuple2_@_1 @lb4)))
                   (Pulse.Reflection.Util.pure_lid Dummy_value))))
               (ite
                (= @lb5 (BoxBool true))
                (Pulse.Syntax.Pure.Tm_Pure
                 (FStar.Pervasives.Native.fst
                  U_zero
                  U_zero
                  FStar.Stubs.Reflection.Types.term
                  FStar.Stubs.Reflection.V2.Data.aqualv
                  (Prims.Cons_@hd (FStar.Pervasives.Native.Mktuple2_@_2 @lb4))))
                (Pulse.Syntax.Pure.Tm_FStar @x1)))
              (Pulse.Syntax.Pure.Tm_FStar @x1))))))
         (ite
          (is-FStar.Stubs.Reflection.V2.Data.Tv_Refine @lb2)
          (Pulse.Syntax.Pure.Tm_FStar @x1)
          (ite
           (is-FStar.Stubs.Reflection.V2.Data.Tv_Arrow @lb2)
           (Pulse.Syntax.Pure.Tm_FStar @x1)
           (ite
            (is-FStar.Stubs.Reflection.V2.Data.Tv_Type @lb2)
            (Pulse.Syntax.Pure.Tm_FStar @x1)
            (ite
             (is-FStar.Stubs.Reflection.V2.Data.Tv_Const @lb2)
             (Pulse.Syntax.Pure.Tm_FStar @x1)
             (ite
              (is-FStar.Stubs.Reflection.V2.Data.Tv_Let @lb2)
              (Pulse.Syntax.Pure.Tm_FStar @x1)
              (ite
               (is-FStar.Stubs.Reflection.V2.Data.Tv_Var @lb2)
               (Pulse.Syntax.Pure.Tm_FStar @x1)
               (ite
                (is-FStar.Stubs.Reflection.V2.Data.Tv_BVar @lb2)
                (Pulse.Syntax.Pure.Tm_FStar @x1)
                (ite
                 (is-FStar.Stubs.Reflection.V2.Data.Tv_UInst @lb2)
                 (Pulse.Syntax.Pure.Tm_FStar @x1)
                 (ite
                  (is-FStar.Stubs.Reflection.V2.Data.Tv_Match @lb2)
                  (Pulse.Syntax.Pure.Tm_FStar @x1)
                  (ite
                   (is-FStar.Stubs.Reflection.V2.Data.Tv_Abs @lb2)
                   (Pulse.Syntax.Pure.Tm_FStar @x1)
                   (ite
                    (is-FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @lb2)
                    (Pulse.Syntax.Pure.inspect_term.fuel_instrumented
                     @u0
                     (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@e @lb2))
                    (ite
                     (is-FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @lb2)
                     (Pulse.Syntax.Pure.inspect_term.fuel_instrumented
                      @u0
                      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@e @lb2))
                     (ite
                      (is-FStar.Stubs.Reflection.V2.Data.Tv_Uvar @lb2)
                      (Pulse.Syntax.Pure.Tm_FStar @x1)
                      (ite
                       (is-FStar.Stubs.Reflection.V2.Data.Tv_Unknown @lb2)
                       Pulse.Syntax.Pure.Tm_Unknown@tok
                       (ite
                        (is-FStar.Stubs.Reflection.V2.Data.Tv_Unsupp @lb2)
                        (Pulse.Syntax.Pure.Tm_FStar @x1)
                        Tm_unit))))))))))))))))))))
    :weight 0
    :pattern ((Pulse.Syntax.Pure.inspect_term.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Pulse.Syntax.Pure.inspect_term.fuel_instrumented))
  :named equation_with_fuel_Pulse.Syntax.Pure.inspect_term.fuel_instrumented))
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
;;; Fact-ids: Name FStar.Pervasives.Native.tuple3; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Mktuple3; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@u2 Universe))
   (! (= 147 (Term_constr_id (FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2)))
    :pattern ((FStar.Pervasives.Native.tuple3@tok @u0 @u1 @u2))
    :qid fresh_token_FStar.Pervasives.Native.tuple3@tok))
  :named fresh_token_FStar.Pervasives.Native.tuple3@tok))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 442 (Term_constr_id (FStar.Pervasives.either@tok @u0 @u1)))
    :pattern ((FStar.Pervasives.either@tok @u0 @u1))
    :qid fresh_token_FStar.Pervasives.either@tok))
  :named fresh_token_FStar.Pervasives.either@tok))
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
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5))
     (or
      (and
       (is-FStar.Pervasives.Inl @x1)
       (= @u2 (FStar.Pervasives.Inl_@0 @x1))
       (= @u3 (FStar.Pervasives.Inl_@1 @x1))
       (= @x4 (FStar.Pervasives.Inl_@a @x1))
       (= @x5 (FStar.Pervasives.Inl_@b @x1)))
      (and
       (is-FStar.Pervasives.Inr @x1)
       (= @u2 (FStar.Pervasives.Inr_@0 @x1))
       (= @u3 (FStar.Pervasives.Inr_@1 @x1))
       (= @x4 (FStar.Pervasives.Inr_@a @x1))
       (= @x5 (FStar.Pervasives.Inr_@b @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.Pervasives.either @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_FStar.Pervasives.either))
  :named fuel_guarded_inversion_FStar.Pervasives.either))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(77,5-77,11); use=FStar.Stubs.Reflection.V2.Data.fsti(77,5-77,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.aqualv)
     (or
      (is-FStar.Stubs.Reflection.V2.Data.Q_Implicit @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Q_Explicit @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Q_Equality @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.aqualv))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.aqualv))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16); use=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.binder_view)
     (is-FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.binder_view))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.binder_view))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.binder_view))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(45,5-45,12); use=FStar.Stubs.Reflection.V2.Data.fsti(45,5-45,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.pattern)
     (or
      (is-FStar.Stubs.Reflection.V2.Data.Pat_Constant @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Pat_Cons @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Pat_Var @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.pattern))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.pattern))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.pattern))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(141,5-141,14); use=FStar.Stubs.Reflection.V2.Data.fsti(141,5-141,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.term_view)
     (or
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Var @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_BVar @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_FVar @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_UInst @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_App @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Abs @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Type @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Refine @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Const @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Let @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Match @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Unknown @x1)
      (is-FStar.Stubs.Reflection.V2.Data.Tv_Unsupp @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.term_view))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.term_view))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.term_view))
; inversion axiom
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(27,5-27,11); use=FStar.Stubs.Reflection.V2.Data.fsti(27,5-27,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.vconst)
     (or
      (is-FStar.Stubs.Reflection.V2.Data.C_Unit @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Int @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_True @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_False @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_String @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Range @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Reify @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Real @x1)
      (is-FStar.Stubs.Reflection.V2.Data.C_Char @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Stubs.Reflection.V2.Data.vconst))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.vconst))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.vconst))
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
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.binder) (is-Pulse.Syntax.Base.Mkbinder @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Syntax.Base.binder))
    :qid fuel_guarded_inversion_Pulse.Syntax.Base.binder))
  :named fuel_guarded_inversion_Pulse.Syntax.Base.binder))
; inversion axiom
;;; Fact-ids: Name Pulse.Syntax.Base.fv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkfv; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(79,5-79,7); use=Pulse.Syntax.Base.fsti(79,5-79,7)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.fv) (is-Pulse.Syntax.Base.Mkfv @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Syntax.Base.fv))
    :qid fuel_guarded_inversion_Pulse.Syntax.Base.fv))
  :named fuel_guarded_inversion_Pulse.Syntax.Base.fv))
; inversion axiom
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.ppname0) (is-Pulse.Syntax.Base.Mkppname0 @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Syntax.Base.ppname0))
    :qid fuel_guarded_inversion_Pulse.Syntax.Base.ppname0))
  :named fuel_guarded_inversion_Pulse.Syntax.Base.ppname0))
; inversion axiom
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(73,5-73,14); use=Pulse.Syntax.Base.fsti(73,5-73,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Syntax.Base.qualifier)
     (or
      (is-Pulse.Syntax.Base.Implicit @x1)
      (is-Pulse.Syntax.Base.TcArg @x1)
      (is-Pulse.Syntax.Base.Meta @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Syntax.Base.qualifier))
    :qid fuel_guarded_inversion_Pulse.Syntax.Base.qualifier))
  :named fuel_guarded_inversion_Pulse.Syntax.Base.qualifier))
; inversion axiom
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(275,5-275,14); use=Pulse.Syntax.Pure.fst(275,5-275,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Syntax.Pure.term_view)
     (or
      (is-Pulse.Syntax.Pure.Tm_Emp @x1)
      (is-Pulse.Syntax.Pure.Tm_IsUnreachable @x1)
      (is-Pulse.Syntax.Pure.Tm_Pure @x1)
      (is-Pulse.Syntax.Pure.Tm_Star @x1)
      (is-Pulse.Syntax.Pure.Tm_ExistsSL @x1)
      (is-Pulse.Syntax.Pure.Tm_ForallSL @x1)
      (is-Pulse.Syntax.Pure.Tm_WithPure @x1)
      (is-Pulse.Syntax.Pure.Tm_SLProp @x1)
      (is-Pulse.Syntax.Pure.Tm_Inv @x1)
      (is-Pulse.Syntax.Pure.Tm_Inames @x1)
      (is-Pulse.Syntax.Pure.Tm_EmpInames @x1)
      (is-Pulse.Syntax.Pure.Tm_Unknown @x1)
      (is-Pulse.Syntax.Pure.Tm_FStar @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Syntax.Pure.term_view))
    :qid fuel_guarded_inversion_Pulse.Syntax.Pure.term_view))
  :named fuel_guarded_inversion_Pulse.Syntax.Pure.term_view))
; function token typing
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe))
   (! (HasType (FStar.List.Tot.Base.op_At@tok @u0) (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0))
    :pattern ((FStar.List.Tot.Base.op_At@tok @u0))
    :qid function_token_typing_FStar.List.Tot.Base.op_At))
  :named function_token_typing_FStar.List.Tot.Base.op_At))
; function token typing
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (FStar.Pervasives.Native.fst@tok @u0 @u1)
     (Tm_arrow_ce39e16b8bf09895882542d44037788d @u0 @u1))
    :pattern ((FStar.Pervasives.Native.fst@tok @u0 @u1))
    :qid function_token_typing_FStar.Pervasives.Native.fst))
  :named function_token_typing_FStar.Pervasives.Native.fst))
; function token typing
;;; Fact-ids: Name FStar.Reflection.Typing.pp_name_t; Namespace FStar.Reflection.Typing
(assert
 (! (HasType FStar.Reflection.Typing.pp_name_t (Tm_type U_zero))
  :named function_token_typing_FStar.Reflection.Typing.pp_name_t))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.binder; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.binder (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.binder))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.bv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.bv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.bv))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.comp; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.comp (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.comp))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ctx_uvar_and_subst; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.ctx_uvar_and_subst (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.ctx_uvar_and_subst))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.fv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.fv))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.namedv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.namedv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.namedv))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.term))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.typ))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.universe))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.argv (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.argv))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.branch; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.branch (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.branch))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.ppname_t (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.ppname_t))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.simple_binder; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.simple_binder (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.simple_binder))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.V2.Data.universes))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.match_returns_ascription; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (HasType FStar.Stubs.Syntax.Syntax.match_returns_ascription (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Syntax.Syntax.match_returns_ascription))
; function token typing
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named function_token_typing_FStar.Tactics.NamedView.term))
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
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name Pulse.RuntimeUtils.range; Namespace Pulse.RuntimeUtils
(assert
 (! (HasType Pulse.RuntimeUtils.range (Tm_type U_zero))
  :named function_token_typing_Pulse.RuntimeUtils.range))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.ppname; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.ppname (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.ppname))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.range; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.range (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.range))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.slprop; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.slprop (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.slprop))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.term; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.term (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.term))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.typ; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.typ (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.typ))
; function token typing
;;; Fact-ids: Name Pulse.Syntax.Base.universe; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.universe (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.universe))
; function token typing
;;; Fact-ids: Name Pulse.Typing.Env.env; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.env (Tm_type U_zero))
  :named function_token_typing_Pulse.Typing.Env.env))
; haseq for Tm_refine_0eeb5b6339b7f297859793f1f752562c
;;; Fact-ids: Name FStar.Reflection.V2.Collect.inspect_ln_unascribe; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(22,40-22,81); use=FStar.Reflection.V2.Collect.fst(22,40-22,81)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0eeb5b6339b7f297859793f1f752562c @x0)))
     (Valid (Prims.hasEq U_zero FStar.Stubs.Reflection.V2.Data.term_view)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0eeb5b6339b7f297859793f1f752562c @x0))))
    :qid haseqTm_refine_0eeb5b6339b7f297859793f1f752562c))
  :named haseqTm_refine_0eeb5b6339b7f297859793f1f752562c))
; haseq for Tm_refine_29d72ba759bb35d182f146fcca2260a6
;;; Fact-ids: Name Pulse.RuntimeUtils.binder_set_range; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(39,46-39,62); use=Pulse.RuntimeUtils.fsti(39,46-39,62)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_29d72ba759bb35d182f146fcca2260a6 @x0)))
     (Valid (Prims.hasEq U_zero FStar.Stubs.Reflection.Types.binder)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_29d72ba759bb35d182f146fcca2260a6 @x0))))
    :qid haseqTm_refine_29d72ba759bb35d182f146fcca2260a6))
  :named haseqTm_refine_29d72ba759bb35d182f146fcca2260a6))
; haseq for Tm_refine_47c09a37d635981afecac162f584abde
;;; Fact-ids: Name Pulse.RuntimeUtils.set_range; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(43,37-43,55); use=Pulse.RuntimeUtils.fsti(43,37-43,55)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_47c09a37d635981afecac162f584abde @x0)))
     (Valid (Prims.hasEq U_zero FStar.Tactics.NamedView.term)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_47c09a37d635981afecac162f584abde @x0))))
    :qid haseqTm_refine_47c09a37d635981afecac162f584abde))
  :named haseqTm_refine_47c09a37d635981afecac162f584abde))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_ln; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(49,33-49,54); use=FStar.Stubs.Reflection.V2.Builtins.fsti(49,33-49,54)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659 @x0)))
     (Valid (Prims.hasEq U_zero FStar.Stubs.Reflection.V2.Data.term_view)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659 @x0))))
    :qid haseqTm_refine_7cd1b0cd31f8b339af03eba3f30a1659))
  :named haseqTm_refine_7cd1b0cd31f8b339af03eba3f30a1659))
; haseq for Tm_refine_7e75d739e79b03c778243bc861740e44
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(45,4-45,37); use=FStar.Sealed.Inhabited.fst(45,4-45,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2))))
    :qid haseqTm_refine_7e75d739e79b03c778243bc861740e44))
  :named haseqTm_refine_7e75d739e79b03c778243bc861740e44))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_a8284b5e442b1496d78105f043903ddc
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.simple_binder; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_a8284b5e442b1496d78105f043903ddc))
   (Valid (Prims.hasEq U_zero FStar.Stubs.Reflection.Types.binder)))
  :named haseqTm_refine_a8284b5e442b1496d78105f043903ddc))
; haseq for Tm_refine_df35b6bfe4d1f2974699760561354591
;;; Fact-ids: Name Pulse.Syntax.Pure.inspect_term; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(404,4-404,40); use=Pulse.Syntax.Pure.fst(404,4-404,40)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_df35b6bfe4d1f2974699760561354591 @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Syntax.Pure.term_view)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_df35b6bfe4d1f2974699760561354591 @x0))))
    :qid haseqTm_refine_df35b6bfe4d1f2974699760561354591))
  :named haseqTm_refine_df35b6bfe4d1f2974699760561354591))
; haseq for Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_binder; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(70,33-70,57); use=FStar.Stubs.Reflection.V2.Builtins.fsti(70,33-70,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db @x0)))
     (Valid (Prims.hasEq U_zero FStar.Stubs.Reflection.V2.Data.binder_view)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db @x0))))
    :qid haseqTm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db))
  :named haseqTm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db))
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
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! (and
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (FStar.Pervasives.either@tok @u0 @u1))
     :pattern ((FStar.Pervasives.either@tok @u0 @u1))
     :qid kinding_FStar.Pervasives.either@tok))
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2))
     :qid kinding_FStar.Pervasives.either@tok.1))
   ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (FStar.Pervasives.either @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
     :qid kinding_FStar.Pervasives.either@tok.2)))
  :named kinding_FStar.Pervasives.either@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.aqualv (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.aqualv@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.binder_view (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.binder_view@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.pattern (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.pattern@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.term_view (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.term_view@tok))
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.vconst (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.vconst@tok))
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
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.binder (Tm_type U_zero)) :named kinding_Pulse.Syntax.Base.binder@tok))
;;; Fact-ids: Name Pulse.Syntax.Base.fv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkfv; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.fv (Tm_type U_zero)) :named kinding_Pulse.Syntax.Base.fv@tok))
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.ppname0 (Tm_type U_zero))
  :named kinding_Pulse.Syntax.Base.ppname0@tok))
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.qualifier (Tm_type U_zero))
  :named kinding_Pulse.Syntax.Base.qualifier@tok))
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (HasType Pulse.Syntax.Pure.term_view (Tm_type U_zero))
  :named kinding_Pulse.Syntax.Pure.term_view@tok))
; kinding_Tm_arrow_ce39e16b8bf09895882542d44037788d
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Mktuple2__item___1; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(54,12-54,30); use=FStar.Pervasives.Native.fst(54,12-54,30)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Tm_arrow_ce39e16b8bf09895882542d44037788d @u0 @u1)
     (Tm_type (U_max (U_succ @u0) (U_succ @u1))))
    :pattern
     ((HasType
       (Tm_arrow_ce39e16b8bf09895882542d44037788d @u0 @u1)
       (Tm_type (U_max (U_succ @u0) (U_succ @u1)))))
    :qid kinding_Tm_arrow_ce39e16b8bf09895882542d44037788d))
  :named kinding_Tm_arrow_ce39e16b8bf09895882542d44037788d))
; kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
  :named kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; Lemma: FStar.List.Tot.Properties.append_l_nil
;;; Fact-ids: Name FStar.List.Tot.Properties.append_l_nil; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(123,17-123,28); use=FStar.List.Tot.Properties.fsti(123,17-123,28)
     (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 (Prims.Nil @u0 @x1)) @x2))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 (Prims.Nil @u0 @x1)))
    :qid lemma_FStar.List.Tot.Properties.append_l_nil))
  :named lemma_FStar.List.Tot.Properties.append_l_nil))
; Lemma: FStar.List.Tot.Properties.precedes_append_cons_r
;;; Fact-ids: Name FStar.List.Tot.Properties.precedes_append_cons_r; Namespace FStar.List.Tot.Properties
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 (Prims.list @u0 @x1)))
     ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
     (Valid
      ;; def=FStar.List.Tot.Properties.fsti(750,11-750,37); use=FStar.List.Tot.Properties.fsti(750,11-750,37)
      (Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4)))))
    :pattern
     ((Prims.precedes
       @u0
       @u0
       @x1
       (Prims.list @u0 @x1)
       @x3
       (FStar.List.Tot.Base.append.fuel_instrumented ZFuel @u0 @x1 @x2 (Prims.Cons @u0 @x1 @x3 @x4))))
    :qid lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
  :named lemma_FStar.List.Tot.Properties.precedes_append_cons_r))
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
; Lemma: FStar.Reflection.Typing.inspect_pack
;;; Fact-ids: Name FStar.Reflection.Typing.inspect_pack; Namespace FStar.Reflection.Typing
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.term_view)
     ;; def=FStar.Reflection.Typing.fsti(68,22-68,49); use=FStar.Reflection.Typing.fsti(68,22-68,49)
     (=
      (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
       (FStar.Stubs.Reflection.V2.Builtins.pack_ln @x0))
      @x0))
    :pattern
     ((FStar.Stubs.Reflection.V2.Builtins.inspect_ln
       (FStar.Stubs.Reflection.V2.Builtins.pack_ln @x0)))
    :qid lemma_FStar.Reflection.Typing.inspect_pack))
  :named lemma_FStar.Reflection.Typing.inspect_pack))
; Lemma: FStar.Reflection.Typing.inspect_pack_binder
;;; Fact-ids: Name FStar.Reflection.Typing.inspect_pack_binder; Namespace FStar.Reflection.Typing
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.binder_view)
     ;; def=FStar.Reflection.Typing.fsti(93,22-93,69); use=FStar.Reflection.Typing.fsti(93,22-93,69)
     (=
      (FStar.Stubs.Reflection.V2.Builtins.inspect_binder
       (FStar.Stubs.Reflection.V2.Builtins.pack_binder @x0))
      @x0))
    :pattern
     ((FStar.Stubs.Reflection.V2.Builtins.inspect_binder
       (FStar.Stubs.Reflection.V2.Builtins.pack_binder @x0)))
    :qid lemma_FStar.Reflection.Typing.inspect_pack_binder))
  :named lemma_FStar.Reflection.Typing.inspect_pack_binder))
; Lemma: FStar.Reflection.Typing.inspect_pack_fv
;;; Fact-ids: Name FStar.Reflection.Typing.inspect_pack_fv; Namespace FStar.Reflection.Typing
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Stubs.Reflection.Types.name Dummy_value))
     ;; def=FStar.Reflection.Typing.fsti(109,19-109,52); use=FStar.Reflection.Typing.fsti(109,19-109,52)
     (=
      (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
       (FStar.Stubs.Reflection.V2.Builtins.pack_fv @x0))
      @x0))
    :pattern
     ((FStar.Stubs.Reflection.V2.Builtins.inspect_fv
       (FStar.Stubs.Reflection.V2.Builtins.pack_fv @x0)))
    :qid lemma_FStar.Reflection.Typing.inspect_pack_fv))
  :named lemma_FStar.Reflection.Typing.inspect_pack_fv))
; Lemma: FStar.Reflection.Typing.pack_inspect
;;; Fact-ids: Name FStar.Reflection.Typing.pack_inspect; Namespace FStar.Reflection.Typing
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Stubs.Reflection.Types.term)
      ;; def=FStar.Reflection.Typing.fsti(72,20-72,48); use=FStar.Reflection.Typing.fsti(72,20-72,48)
      (not
       ;; def=FStar.Reflection.Typing.fsti(72,21-72,48); use=FStar.Reflection.Typing.fsti(72,21-72,48)
       (BoxBool_proj_0
        (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Unsupp
         (FStar.Stubs.Reflection.V2.Builtins.inspect_ln @x0)))))
     ;; def=FStar.Reflection.Typing.fsti(73,22-73,49); use=FStar.Reflection.Typing.fsti(73,22-73,49)
     (=
      (FStar.Stubs.Reflection.V2.Builtins.pack_ln
       (FStar.Stubs.Reflection.V2.Builtins.inspect_ln @x0))
      @x0))
    :pattern
     ((FStar.Stubs.Reflection.V2.Builtins.pack_ln
       (FStar.Stubs.Reflection.V2.Builtins.inspect_ln @x0)))
    :qid lemma_FStar.Reflection.Typing.pack_inspect))
  :named lemma_FStar.Reflection.Typing.pack_inspect))
; Lemma: FStar.Reflection.Typing.pack_inspect_binder
;;; Fact-ids: Name FStar.Reflection.Typing.pack_inspect_binder; Namespace FStar.Reflection.Typing
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.binder)
     ;; def=FStar.Reflection.Typing.fsti(97,20-97,61); use=FStar.Reflection.Typing.fsti(97,20-97,61)
     (=
      (FStar.Stubs.Reflection.V2.Builtins.pack_binder
       (FStar.Stubs.Reflection.V2.Builtins.inspect_binder @x0))
      @x0))
    :pattern
     ((FStar.Stubs.Reflection.V2.Builtins.pack_binder
       (FStar.Stubs.Reflection.V2.Builtins.inspect_binder @x0)))
    :qid lemma_FStar.Reflection.Typing.pack_inspect_binder))
  :named lemma_FStar.Reflection.Typing.pack_inspect_binder))
; Lemma: FStar.Reflection.Typing.pack_inspect_fv
;;; Fact-ids: Name FStar.Reflection.Typing.pack_inspect_fv; Namespace FStar.Reflection.Typing
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.fv)
     ;; def=FStar.Reflection.Typing.fsti(113,19-113,52); use=FStar.Reflection.Typing.fsti(113,19-113,52)
     (=
      (FStar.Stubs.Reflection.V2.Builtins.pack_fv
       (FStar.Stubs.Reflection.V2.Builtins.inspect_fv @x0))
      @x0))
    :pattern
     ((FStar.Stubs.Reflection.V2.Builtins.pack_fv
       (FStar.Stubs.Reflection.V2.Builtins.inspect_fv @x0)))
    :qid lemma_FStar.Reflection.Typing.pack_inspect_fv))
  :named lemma_FStar.Reflection.Typing.pack_inspect_fv))
; Lemma: FStar.Sealed.Inhabited.sealed_singleton
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed_singleton; Namespace FStar.Sealed.Inhabited
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2)))
     ;; def=FStar.Sealed.Inhabited.fst(55,10-55,29); use=FStar.Sealed.Inhabited.fst(55,10-55,29)
     (= @x3 (FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x2)))
    :pattern ((FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3))
    :qid lemma_FStar.Sealed.Inhabited.sealed_singleton))
  :named lemma_FStar.Sealed.Inhabited.sealed_singleton))
; Lemma: FStar.Stubs.Reflection.V2.Builtins.simple_binder_defn
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.simple_binder_defn; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.binder)
     ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(112,8-113,79); use=FStar.Stubs.Reflection.V2.Builtins.fsti(112,8-113,79)
     (iff
      ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(112,9-112,27); use=FStar.Stubs.Reflection.V2.Builtins.fsti(112,9-112,27)
      (BoxBool_proj_0 (FStar.Stubs.Reflection.V2.Data.binder_is_simple @x0))
      ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(113,10-113,78); use=FStar.Stubs.Reflection.V2.Builtins.fsti(113,10-113,78)
      (and
       ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(113,10-113,45); use=FStar.Stubs.Reflection.V2.Builtins.fsti(113,10-113,45)
       (BoxBool_proj_0
        (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit
         (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual
          (FStar.Stubs.Reflection.V2.Builtins.inspect_binder @x0))))
       ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(113,49-113,78); use=FStar.Stubs.Reflection.V2.Builtins.fsti(113,49-113,78)
       (BoxBool_proj_0
        (Prims.uu___is_Nil
         U_zero
         FStar.Stubs.Reflection.Types.term
         (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__attrs
          (FStar.Stubs.Reflection.V2.Builtins.inspect_binder @x0)))))))
    :pattern ((FStar.Stubs.Reflection.V2.Data.binder_is_simple @x0))
    :qid lemma_FStar.Stubs.Reflection.V2.Builtins.simple_binder_defn))
  :named lemma_FStar.Stubs.Reflection.V2.Builtins.simple_binder_defn))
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
;;; Fact-ids: Name Pulse.PP.printable; Namespace Pulse.PP; Name Pulse.PP.Mkprintable; Namespace Pulse.PP
(assert
 (! ;; def=Pulse.PP.fsti(43,17-44,24); use=Pulse.PP.fsti(44,7-44,24)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.PP.fsti(43,17-44,24); use=Pulse.PP.fsti(44,7-44,24)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144))
  :named non_total_function_typing_Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144))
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
;;; Fact-ids: Name Pulse.Show.tac_showable; Namespace Pulse.Show; Name Pulse.Show.Mktac_showable; Namespace Pulse.Show
(assert
 (! ;; def=Pulse.Show.fsti(24,20-25,24); use=Pulse.Show.fsti(25,9-25,24)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Show.fsti(24,20-25,24); use=Pulse.Show.fsti(25,9-25,24)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310))
  :named non_total_function_typing_Non_total_Tm_arrow_4215fadfd221f2d64d2457b61d511310))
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
;;; Fact-ids: Name Prims.op_Equality; Namespace Prims
(assert
 (! ;; def=Prims.fst(556,4-556,15); use=Prims.fst(556,4-556,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Prims.op_Equality @x0 @x1 @x2) (BoxBool (= @x1 @x2)))
    :pattern ((Prims.op_Equality @x0 @x1 @x2))
    :qid primitive_Prims.op_Equality))
  :named primitive_Prims.op_Equality))
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__attrs; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(107,2-107,7); use=FStar.Stubs.Reflection.V2.Data.fsti(107,2-107,7)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__attrs @x0)
     (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@attrs @x0))
    :pattern ((FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__attrs @x0))
    :qid proj_equation_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@attrs))
  :named proj_equation_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@attrs))
; Projector equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(108,2-108,8); use=FStar.Stubs.Reflection.V2.Data.fsti(108,2-108,8)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname @x0)
     (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@ppname @x0))
    :pattern ((FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname @x0))
    :qid proj_equation_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@ppname))
  :named proj_equation_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@ppname))
; Projector equation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(106,2-106,6); use=FStar.Stubs.Reflection.V2.Data.fsti(106,2-106,6)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual @x0)
     (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@qual @x0))
    :pattern ((FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual @x0))
    :qid proj_equation_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@qual))
  :named proj_equation_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@qual))
; Projector equation
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(92,2-92,15); use=Pulse.Syntax.Base.fsti(92,2-92,15)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname @x0)
     (Pulse.Syntax.Base.Mkbinder_@binder_ppname @x0))
    :pattern ((Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname @x0))
    :qid proj_equation_Pulse.Syntax.Base.Mkbinder_@binder_ppname))
  :named proj_equation_Pulse.Syntax.Base.Mkbinder_@binder_ppname))
; Projector equation
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(91,2-91,11); use=Pulse.Syntax.Base.fsti(91,2-91,11)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty @x0)
     (Pulse.Syntax.Base.Mkbinder_@binder_ty @x0))
    :pattern ((Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty @x0))
    :qid proj_equation_Pulse.Syntax.Base.Mkbinder_@binder_ty))
  :named proj_equation_Pulse.Syntax.Base.Mkbinder_@binder_ty))
; Projector equation
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkfv__item__fv_name; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(80,2-80,9); use=Pulse.Syntax.Base.fsti(80,2-80,9)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Base.__proj__Mkfv__item__fv_name @x0) (Pulse.Syntax.Base.Mkfv_@fv_name @x0))
    :pattern ((Pulse.Syntax.Base.__proj__Mkfv__item__fv_name @x0))
    :qid proj_equation_Pulse.Syntax.Base.Mkfv_@fv_name))
  :named proj_equation_Pulse.Syntax.Base.Mkfv_@fv_name))
; Projector equation
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkfv__item__fv_range; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(81,2-81,10); use=Pulse.Syntax.Base.fsti(81,2-81,10)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Base.__proj__Mkfv__item__fv_range @x0) (Pulse.Syntax.Base.Mkfv_@fv_range @x0))
    :pattern ((Pulse.Syntax.Base.__proj__Mkfv__item__fv_range @x0))
    :qid proj_equation_Pulse.Syntax.Base.Mkfv_@fv_range))
  :named proj_equation_Pulse.Syntax.Base.Mkfv_@fv_range))
; Projector equation
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkppname0__item__name; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(39,2-39,6); use=Pulse.Syntax.Base.fsti(39,2-39,6)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Base.__proj__Mkppname0__item__name @x0)
     (Pulse.Syntax.Base.Mkppname0_@name @x0))
    :pattern ((Pulse.Syntax.Base.__proj__Mkppname0__item__name @x0))
    :qid proj_equation_Pulse.Syntax.Base.Mkppname0_@name))
  :named proj_equation_Pulse.Syntax.Base.Mkppname0_@name))
; Projector equation
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkppname0__item__range; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(40,2-40,7); use=Pulse.Syntax.Base.fsti(40,2-40,7)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Base.__proj__Mkppname0__item__range @x0)
     (Pulse.Syntax.Base.Mkppname0_@range @x0))
    :pattern ((Pulse.Syntax.Base.__proj__Mkppname0__item__range @x0))
    :qid proj_equation_Pulse.Syntax.Base.Mkppname0_@range))
  :named proj_equation_Pulse.Syntax.Base.Mkppname0_@range))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@0 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@0))
  :named projection_inverse_FStar.Pervasives.Inl_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@1 (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@1))
  :named projection_inverse_FStar.Pervasives.Inl_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@a (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@a))
  :named projection_inverse_FStar.Pervasives.Inl_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@b (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@b))
  :named projection_inverse_FStar.Pervasives.Inl_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inl_@v (FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inl @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inl_@v))
  :named projection_inverse_FStar.Pervasives.Inl_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@0 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u0)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@0))
  :named projection_inverse_FStar.Pervasives.Inr_@0))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@1 (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @u1)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@1))
  :named projection_inverse_FStar.Pervasives.Inr_@1))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@a (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x2)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@a))
  :named projection_inverse_FStar.Pervasives.Inr_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@b (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x3)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@b))
  :named projection_inverse_FStar.Pervasives.Inr_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (FStar.Pervasives.Inr_@v (FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4)) @x4)
    :pattern ((FStar.Pervasives.Inr @u0 @u1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Pervasives.Inr_@v))
  :named projection_inverse_FStar.Pervasives.Inr_@v))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.C_Char_@_0 (FStar.Stubs.Reflection.V2.Data.C_Char @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Char @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Char_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Char_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.C_Int_@_0 (FStar.Stubs.Reflection.V2.Data.C_Int @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Int @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Int_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Int_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Range_@_0 (FStar.Stubs.Reflection.V2.Data.C_Range @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Range @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Range_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Range_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.C_Real_@_0 (FStar.Stubs.Reflection.V2.Data.C_Real @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Real @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Real_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Real_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_Reflect_@_0 (FStar.Stubs.Reflection.V2.Data.C_Reflect @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_Reflect @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Reflect_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_Reflect_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.C_String_@_0 (FStar.Stubs.Reflection.V2.Data.C_String @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.C_String @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.C_String_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.C_String_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16); use=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@attrs
      (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x0 @x1 @x2 @x3))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@attrs))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@attrs))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16); use=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@ppname
      (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x0 @x1 @x2 @x3))
     @x3)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@ppname))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@ppname))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16); use=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@qual
      (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x0 @x1 @x2 @x3))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@qual))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@qual))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16); use=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@sort
      (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x0 @x1 @x2 @x3))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@sort))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mkbinder_view_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11); use=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Pat_Cons_@head
      (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Cons @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Cons_@head))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Cons_@head))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11); use=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Pat_Cons_@subpats
      (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Cons @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Cons_@subpats))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Cons_@subpats))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11); use=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Pat_Cons_@univs
      (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Cons @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Cons_@univs))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Cons_@univs))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(47,3-47,15); use=FStar.Stubs.Reflection.V2.Data.fsti(47,3-47,15)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Pat_Constant_@c
      (FStar.Stubs.Reflection.V2.Data.Pat_Constant @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Constant @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Constant_@c))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Constant_@c))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(70,3-70,15); use=FStar.Stubs.Reflection.V2.Data.fsti(70,3-70,15)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term_@t
      (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term_@t))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term_@t))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10); use=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Pat_Var_@ppname
      (FStar.Stubs.Reflection.V2.Data.Pat_Var @x0 @x1))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Var @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Var_@ppname))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Var_@ppname))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10); use=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Pat_Var_@sort (FStar.Stubs.Reflection.V2.Data.Pat_Var @x0 @x1))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Pat_Var @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Var_@sort))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Pat_Var_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0 (FStar.Stubs.Reflection.V2.Data.Q_Meta @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Q_Meta @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Q_Meta_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10); use=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@body (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x0 @x1))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Abs @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Abs_@body))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Abs_@body))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10); use=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x0 @x1))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Abs @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Abs_@bv))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10); use=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_App_@a (FStar.Stubs.Reflection.V2.Data.Tv_App @x0 @x1))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_App @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_App_@a))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_App_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10); use=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_App_@hd (FStar.Stubs.Reflection.V2.Data.Tv_App @x0 @x1))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_App @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_App_@hd))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_App_@hd))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12); use=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Arrow_@bv (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x0 @x1))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Arrow_@bv))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Arrow_@bv))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12); use=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Arrow_@c (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x0 @x1))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Arrow_@c))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Arrow_@c))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16); use=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@c
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0 @x1 @x2 @x3))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@c))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@c))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16); use=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@e
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0 @x1 @x2 @x3))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@e))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@e))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16); use=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@tac
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0 @x1 @x2 @x3))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@tac))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@tac))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16); use=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@use_eq
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0 @x1 @x2 @x3))
     @x3)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@use_eq))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC_@use_eq))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16); use=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@e
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0 @x1 @x2 @x3))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@e))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@e))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16); use=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@t
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0 @x1 @x2 @x3))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@t))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@t))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16); use=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@tac
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0 @x1 @x2 @x3))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@tac))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@tac))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16); use=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@use_eq
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0 @x1 @x2 @x3))
     @x3)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@use_eq))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT_@use_eq))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(143,4-143,11); use=FStar.Stubs.Reflection.V2.Data.fsti(143,4-143,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_BVar_@v (FStar.Stubs.Reflection.V2.Data.Tv_BVar @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_BVar @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_BVar_@v))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_BVar_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(151,4-151,12); use=FStar.Stubs.Reflection.V2.Data.fsti(151,4-151,12)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Const_@_0 (FStar.Stubs.Reflection.V2.Data.Tv_Const @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Const @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Const_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Const_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11); use=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v (FStar.Stubs.Reflection.V2.Data.Tv_FVar @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_FVar @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_FVar_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10); use=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Let_@attrs
      (FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Let_@attrs))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Let_@attrs))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10); use=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Let_@b
      (FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Let_@b))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Let_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10); use=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Let_@body
      (FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
     @x4)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Let_@body))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Let_@body))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10); use=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Let_@def
      (FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
     @x3)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Let_@def))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Let_@def))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10); use=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Let_@recf
      (FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Let @x0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Let_@recf))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Let_@recf))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12); use=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Match_@brs
      (FStar.Stubs.Reflection.V2.Data.Tv_Match @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Match @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Match_@brs))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Match_@brs))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12); use=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Match_@ret
      (FStar.Stubs.Reflection.V2.Data.Tv_Match @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Match @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Match_@ret))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Match_@ret))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12); use=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Match_@scrutinee
      (FStar.Stubs.Reflection.V2.Data.Tv_Match @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Match @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Match_@scrutinee))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Match_@scrutinee))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13); use=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Refine_@b (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x0 @x1))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Refine @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Refine_@b))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Refine_@b))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13); use=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Refine_@ref
      (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x0 @x1))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Refine @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Refine_@ref))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Refine_@ref))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(149,4-149,11); use=FStar.Stubs.Reflection.V2.Data.fsti(149,4-149,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Type_@_0 (FStar.Stubs.Reflection.V2.Data.Tv_Type @x0))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Type @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Type_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Type_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12); use=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@us (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x0 @x1))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_UInst @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_UInst_@us))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_UInst_@us))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12); use=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_UInst_@v (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x0 @x1))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_UInst @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_UInst_@v))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_UInst_@v))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11); use=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Uvar_@_0 (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x0 @x1))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Uvar_@_0))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Uvar_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11); use=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Tv_Uvar_@_1 (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x0 @x1))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x0 @x1))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Uvar_@_1))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Uvar_@_1))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10); use=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10)
  (forall ((@x0 Term))
   (! (= (FStar.Stubs.Reflection.V2.Data.Tv_Var_@v (FStar.Stubs.Reflection.V2.Data.Tv_Var @x0)) @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Tv_Var @x0))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Var_@v))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Tv_Var_@v))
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
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(76,4-76,8); use=Pulse.Syntax.Base.fsti(76,4-76,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Base.Meta_@_0 (Pulse.Syntax.Base.Meta @x0)) @x0)
    :pattern ((Pulse.Syntax.Base.Meta @x0))
    :qid projection_inverse_Pulse.Syntax.Base.Meta_@_0))
  :named projection_inverse_Pulse.Syntax.Base.Meta_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Base.Mkbinder_@binder_attrs (Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_attrs))
  :named projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_attrs))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Base.Mkbinder_@binder_ppname (Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_ppname))
  :named projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_ppname))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Base.Mkbinder_@binder_ty (Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Syntax.Base.Mkbinder @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_ty))
  :named projection_inverse_Pulse.Syntax.Base.Mkbinder_@binder_ty))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.fv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkfv; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(79,5-79,7); use=Pulse.Syntax.Base.fsti(79,5-79,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Base.Mkfv_@fv_name (Pulse.Syntax.Base.Mkfv @x0 @x1)) @x0)
    :pattern ((Pulse.Syntax.Base.Mkfv @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Base.Mkfv_@fv_name))
  :named projection_inverse_Pulse.Syntax.Base.Mkfv_@fv_name))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.fv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkfv; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(79,5-79,7); use=Pulse.Syntax.Base.fsti(79,5-79,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Base.Mkfv_@fv_range (Pulse.Syntax.Base.Mkfv @x0 @x1)) @x1)
    :pattern ((Pulse.Syntax.Base.Mkfv @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Base.Mkfv_@fv_range))
  :named projection_inverse_Pulse.Syntax.Base.Mkfv_@fv_range))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Base.Mkppname0_@name (Pulse.Syntax.Base.Mkppname0 @x0 @x1)) @x0)
    :pattern ((Pulse.Syntax.Base.Mkppname0 @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Base.Mkppname0_@name))
  :named projection_inverse_Pulse.Syntax.Base.Mkppname0_@name))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Base.Mkppname0_@range (Pulse.Syntax.Base.Mkppname0 @x0 @x1)) @x1)
    :pattern ((Pulse.Syntax.Base.Mkppname0 @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Base.Mkppname0_@range))
  :named projection_inverse_Pulse.Syntax.Base.Mkppname0_@range))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(280,4-280,15); use=Pulse.Syntax.Pure.fst(280,4-280,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Pure.Tm_ExistsSL_@b (Pulse.Syntax.Pure.Tm_ExistsSL @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Syntax.Pure.Tm_ExistsSL @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_ExistsSL_@b))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_ExistsSL_@b))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(280,4-280,15); use=Pulse.Syntax.Pure.fst(280,4-280,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Pure.Tm_ExistsSL_@body (Pulse.Syntax.Pure.Tm_ExistsSL @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Syntax.Pure.Tm_ExistsSL @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_ExistsSL_@body))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_ExistsSL_@body))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(280,4-280,15); use=Pulse.Syntax.Pure.fst(280,4-280,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Pure.Tm_ExistsSL_@u (Pulse.Syntax.Pure.Tm_ExistsSL @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Syntax.Pure.Tm_ExistsSL @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_ExistsSL_@u))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_ExistsSL_@u))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(288,4-288,12); use=Pulse.Syntax.Pure.fst(288,4-288,12)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Pure.Tm_FStar_@_0 (Pulse.Syntax.Pure.Tm_FStar @x0)) @x0)
    :pattern ((Pulse.Syntax.Pure.Tm_FStar @x0))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_FStar_@_0))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_FStar_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(281,4-281,15); use=Pulse.Syntax.Pure.fst(281,4-281,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Pure.Tm_ForallSL_@b (Pulse.Syntax.Pure.Tm_ForallSL @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Syntax.Pure.Tm_ForallSL @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_ForallSL_@b))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_ForallSL_@b))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(281,4-281,15); use=Pulse.Syntax.Pure.fst(281,4-281,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Pure.Tm_ForallSL_@body (Pulse.Syntax.Pure.Tm_ForallSL @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Syntax.Pure.Tm_ForallSL @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_ForallSL_@body))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_ForallSL_@body))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(281,4-281,15); use=Pulse.Syntax.Pure.fst(281,4-281,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Pure.Tm_ForallSL_@u (Pulse.Syntax.Pure.Tm_ForallSL @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Syntax.Pure.Tm_ForallSL @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_ForallSL_@u))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_ForallSL_@u))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(284,4-284,10); use=Pulse.Syntax.Pure.fst(284,4-284,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Pure.Tm_Inv_@iname (Pulse.Syntax.Pure.Tm_Inv @x0 @x1)) @x0)
    :pattern ((Pulse.Syntax.Pure.Tm_Inv @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_Inv_@iname))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_Inv_@iname))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(284,4-284,10); use=Pulse.Syntax.Pure.fst(284,4-284,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Pure.Tm_Inv_@p (Pulse.Syntax.Pure.Tm_Inv @x0 @x1)) @x1)
    :pattern ((Pulse.Syntax.Pure.Tm_Inv @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_Inv_@p))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_Inv_@p))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(278,4-278,11); use=Pulse.Syntax.Pure.fst(278,4-278,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Pure.Tm_Pure_@p (Pulse.Syntax.Pure.Tm_Pure @x0)) @x0)
    :pattern ((Pulse.Syntax.Pure.Tm_Pure @x0))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_Pure_@p))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_Pure_@p))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(279,4-279,11); use=Pulse.Syntax.Pure.fst(279,4-279,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Pure.Tm_Star_@l (Pulse.Syntax.Pure.Tm_Star @x0 @x1)) @x0)
    :pattern ((Pulse.Syntax.Pure.Tm_Star @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_Star_@l))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_Star_@l))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(279,4-279,11); use=Pulse.Syntax.Pure.fst(279,4-279,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Pure.Tm_Star_@r (Pulse.Syntax.Pure.Tm_Star @x0 @x1)) @x1)
    :pattern ((Pulse.Syntax.Pure.Tm_Star @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_Star_@r))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_Star_@r))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(282,4-282,15); use=Pulse.Syntax.Pure.fst(282,4-282,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Pure.Tm_WithPure_@body (Pulse.Syntax.Pure.Tm_WithPure @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Syntax.Pure.Tm_WithPure @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_WithPure_@body))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_WithPure_@body))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(282,4-282,15); use=Pulse.Syntax.Pure.fst(282,4-282,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Pure.Tm_WithPure_@n (Pulse.Syntax.Pure.Tm_WithPure @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Syntax.Pure.Tm_WithPure @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_WithPure_@n))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_WithPure_@n))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(282,4-282,15); use=Pulse.Syntax.Pure.fst(282,4-282,15)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Pure.Tm_WithPure_@pred (Pulse.Syntax.Pure.Tm_WithPure @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Syntax.Pure.Tm_WithPure @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Pure.Tm_WithPure_@pred))
  :named projection_inverse_Pulse.Syntax.Pure.Tm_WithPure_@pred))
; refinement_interpretation
;;; Fact-ids: Name FStar.Reflection.V2.Collect.inspect_ln_unascribe; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(22,40-22,81); use=FStar.Reflection.V2.Collect.fst(22,40-22,81)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0eeb5b6339b7f297859793f1f752562c @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.term_view)
      ;; def=FStar.Reflection.V2.Collect.fst(22,53-22,60); use=FStar.Reflection.V2.Collect.fst(22,53-22,60)
      (Valid
       ;; def=FStar.Reflection.V2.Collect.fst(22,53-22,60); use=FStar.Reflection.V2.Collect.fst(22,53-22,60)
       (Prims.precedes
        U_zero
        U_zero
        FStar.Stubs.Reflection.V2.Data.term_view
        FStar.Stubs.Reflection.Types.term
        @x1
        @x2))
      ;; def=FStar.Reflection.V2.Collect.fst(22,64-22,80); use=FStar.Reflection.V2.Collect.fst(22,64-22,80)
      (BoxBool_proj_0 (FStar.Stubs.Reflection.V2.Data.notAscription @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0eeb5b6339b7f297859793f1f752562c @x2)))
    :qid refinement_interpretation_Tm_refine_0eeb5b6339b7f297859793f1f752562c))
  :named refinement_interpretation_Tm_refine_0eeb5b6339b7f297859793f1f752562c))
; refinement_interpretation
;;; Fact-ids: Name Pulse.RuntimeUtils.binder_set_range; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(39,46-39,62); use=Pulse.RuntimeUtils.fsti(39,46-39,62)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_29d72ba759bb35d182f146fcca2260a6 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.binder)
      ;; def=Pulse.RuntimeUtils.fsti(39,57-39,61); use=Pulse.RuntimeUtils.fsti(39,57-39,61)
      (= @x1 @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_29d72ba759bb35d182f146fcca2260a6 @x2)))
    :qid refinement_interpretation_Tm_refine_29d72ba759bb35d182f146fcca2260a6))
  :named refinement_interpretation_Tm_refine_29d72ba759bb35d182f146fcca2260a6))
; refinement_interpretation
;;; Fact-ids: Name Pulse.RuntimeUtils.set_range; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(43,37-43,55); use=Pulse.RuntimeUtils.fsti(43,37-43,55)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_47c09a37d635981afecac162f584abde @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Tactics.NamedView.term)
      ;; def=Pulse.RuntimeUtils.fsti(43,47-43,54); use=Pulse.RuntimeUtils.fsti(43,47-43,54)
      (= @x2 @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_47c09a37d635981afecac162f584abde @x2)))
    :qid refinement_interpretation_Tm_refine_47c09a37d635981afecac162f584abde))
  :named refinement_interpretation_Tm_refine_47c09a37d635981afecac162f584abde))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_ln; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(49,33-49,54); use=FStar.Stubs.Reflection.V2.Builtins.fsti(49,33-49,54)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659 @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.term_view)
      ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(49,46-49,53); use=FStar.Stubs.Reflection.V2.Builtins.fsti(49,46-49,53)
      (Valid
       ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(49,46-49,53); use=FStar.Stubs.Reflection.V2.Builtins.fsti(49,46-49,53)
       (Prims.precedes
        U_zero
        U_zero
        FStar.Stubs.Reflection.V2.Data.term_view
        FStar.Stubs.Reflection.Types.term
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659 @x2)))
    :qid refinement_interpretation_Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659))
  :named refinement_interpretation_Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659))
; refinement_interpretation
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(45,4-45,37); use=FStar.Sealed.Inhabited.fst(45,4-45,37)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7e75d739e79b03c778243bc861740e44 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Sealed.Inhabited.sealed_ @u2 @x3 @x4))
      ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Sealed.Inhabited.fst(45,24-45,35)
      (Valid
       ;; def=FStar.Sealed.Inhabited.fst(45,24-45,35); use=FStar.Sealed.Inhabited.fst(45,24-45,35)
       (FStar.Sealed.Inhabited.is_sealed @u2 @x3 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7e75d739e79b03c778243bc861740e44 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7e75d739e79b03c778243bc861740e44))
  :named refinement_interpretation_Tm_refine_7e75d739e79b03c778243bc861740e44))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.simple_binder; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(128,21-128,49); use=FStar.Stubs.Reflection.V2.Data.fsti(128,21-128,49)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_a8284b5e442b1496d78105f043903ddc)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.Types.binder)
      ;; def=FStar.Stubs.Reflection.V2.Data.fsti(128,30-128,48); use=FStar.Stubs.Reflection.V2.Data.fsti(128,30-128,48)
      (BoxBool_proj_0 (FStar.Stubs.Reflection.V2.Data.binder_is_simple @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_a8284b5e442b1496d78105f043903ddc))
    :qid refinement_interpretation_Tm_refine_a8284b5e442b1496d78105f043903ddc))
  :named refinement_interpretation_Tm_refine_a8284b5e442b1496d78105f043903ddc))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Syntax.Pure.inspect_term; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(404,4-404,40); use=Pulse.Syntax.Pure.fst(404,4-404,40)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_df35b6bfe4d1f2974699760561354591 @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Pure.term_view)
      ;; def=Pulse.Syntax.Pure.fst(404,20-404,37); use=Pulse.Syntax.Pure.fst(404,20-404,37)
      (Valid
       ;; def=Pulse.Syntax.Pure.fst(404,20-404,37); use=Pulse.Syntax.Pure.fst(404,20-404,37)
       (Pulse.Syntax.Pure.is_view_of @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_df35b6bfe4d1f2974699760561354591 @x2)))
    :qid refinement_interpretation_Tm_refine_df35b6bfe4d1f2974699760561354591))
  :named refinement_interpretation_Tm_refine_df35b6bfe4d1f2974699760561354591))
; refinement_interpretation
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_binder; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(70,33-70,57); use=FStar.Stubs.Reflection.V2.Builtins.fsti(70,33-70,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.binder_view)
      ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(70,49-70,56); use=FStar.Stubs.Reflection.V2.Builtins.fsti(70,49-70,56)
      (Valid
       ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(70,49-70,56); use=FStar.Stubs.Reflection.V2.Builtins.fsti(70,49-70,56)
       (Prims.precedes
        U_zero
        U_zero
        FStar.Stubs.Reflection.V2.Data.binder_view
        FStar.Stubs.Reflection.Types.binder
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db @x2)))
    :qid refinement_interpretation_Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db))
  :named refinement_interpretation_Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db))
; refinement kinding
;;; Fact-ids: Name FStar.Reflection.V2.Collect.inspect_ln_unascribe; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(22,40-22,81); use=FStar.Reflection.V2.Collect.fst(22,40-22,81)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0eeb5b6339b7f297859793f1f752562c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0eeb5b6339b7f297859793f1f752562c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0eeb5b6339b7f297859793f1f752562c))
  :named refinement_kinding_Tm_refine_0eeb5b6339b7f297859793f1f752562c))
; refinement kinding
;;; Fact-ids: Name Pulse.RuntimeUtils.binder_set_range; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(39,46-39,62); use=Pulse.RuntimeUtils.fsti(39,46-39,62)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_29d72ba759bb35d182f146fcca2260a6 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_29d72ba759bb35d182f146fcca2260a6 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_29d72ba759bb35d182f146fcca2260a6))
  :named refinement_kinding_Tm_refine_29d72ba759bb35d182f146fcca2260a6))
; refinement kinding
;;; Fact-ids: Name Pulse.RuntimeUtils.set_range; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(43,37-43,55); use=Pulse.RuntimeUtils.fsti(43,37-43,55)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_47c09a37d635981afecac162f584abde @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_47c09a37d635981afecac162f584abde @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_47c09a37d635981afecac162f584abde))
  :named refinement_kinding_Tm_refine_47c09a37d635981afecac162f584abde))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_ln; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(49,33-49,54); use=FStar.Stubs.Reflection.V2.Builtins.fsti(49,33-49,54)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659))
  :named refinement_kinding_Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659))
; refinement kinding
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(45,4-45,37); use=FStar.Sealed.Inhabited.fst(45,4-45,37)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7e75d739e79b03c778243bc861740e44 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7e75d739e79b03c778243bc861740e44))
  :named refinement_kinding_Tm_refine_7e75d739e79b03c778243bc861740e44))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.simple_binder; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType Tm_refine_a8284b5e442b1496d78105f043903ddc (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_a8284b5e442b1496d78105f043903ddc))
; refinement kinding
;;; Fact-ids: Name Pulse.Syntax.Pure.inspect_term; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(404,4-404,40); use=Pulse.Syntax.Pure.fst(404,4-404,40)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_df35b6bfe4d1f2974699760561354591 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_df35b6bfe4d1f2974699760561354591 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_df35b6bfe4d1f2974699760561354591))
  :named refinement_kinding_Tm_refine_df35b6bfe4d1f2974699760561354591))
; refinement kinding
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_binder; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(70,33-70,57); use=FStar.Stubs.Reflection.V2.Builtins.fsti(70,33-70,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db))
  :named refinement_kinding_Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db))
; string inversion
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Prims.string) (is-BoxString @x1))
    :pattern ((HasTypeFuel @u0 @x1 Prims.string))
    :qid string_inversion))
  :named string_inversion))
; string typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (forall ((@u0 FString))
   (! (HasType (BoxString @u0) Prims.string) :pattern ((BoxString @u0)) :qid string_typing))
  :named string_typing))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(585,4-585,7); use=FStar.Pervasives.fsti(585,4-585,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inl @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Pervasives.Inl))
  :named subterm_ordering_FStar.Pervasives.Inl))
; subterm ordering
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(586,4-586,7); use=FStar.Pervasives.fsti(586,4-586,7)
  (forall
    ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
      (FStar.Pervasives.either @u1 @u2 @x6 @x7))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x5
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Pervasives.Inr @u1 @u2 @x3 @x4 @x5)
       (FStar.Pervasives.either @u1 @u2 @x6 @x7)))
    :qid subterm_ordering_FStar.Pervasives.Inr))
  :named subterm_ordering_FStar.Pervasives.Inr))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10); use=FStar.Stubs.Reflection.V2.Data.fsti(37,4-37,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Char @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Char @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Char))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Char))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9); use=FStar.Stubs.Reflection.V2.Data.fsti(29,4-29,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Int @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Int @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Int))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Int))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11); use=FStar.Stubs.Reflection.V2.Data.fsti(33,4-33,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Range @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Range @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Range))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Range))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10); use=FStar.Stubs.Reflection.V2.Data.fsti(36,4-36,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Real @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Real @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Real))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Real))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13); use=FStar.Stubs.Reflection.V2.Data.fsti(35,4-35,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_Reflect @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Reflect))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_Reflect))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12); use=FStar.Stubs.Reflection.V2.Data.fsti(32,4-32,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.C_String @x1)
      FStar.Stubs.Reflection.V2.Data.vconst)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.C_String @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.C_String @x1)
       FStar.Stubs.Reflection.V2.Data.vconst))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_String))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.C_String))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mkbinder_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16); use=FStar.Stubs.Reflection.V2.Data.fsti(104,5-104,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1 @x2 @x3 @x4)
      FStar.Stubs.Reflection.V2.Data.binder_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mkbinder_view @x1 @x2 @x3 @x4)
       FStar.Stubs.Reflection.V2.Data.binder_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mkbinder_view))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mkbinder_view))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11); use=FStar.Stubs.Reflection.V2.Data.fsti(53,3-53,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.pattern)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Pat_Cons @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Pat_Cons))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Pat_Cons))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(47,3-47,15); use=FStar.Stubs.Reflection.V2.Data.fsti(47,3-47,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Pat_Constant @x1)
      FStar.Stubs.Reflection.V2.Data.pattern)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Pat_Constant @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Pat_Constant @x1)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Pat_Constant))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Pat_Constant))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(70,3-70,15); use=FStar.Stubs.Reflection.V2.Data.fsti(70,3-70,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x1)
      FStar.Stubs.Reflection.V2.Data.pattern)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term @x1)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.pattern; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Constant; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Cons; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Pat_Dot_Term; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10); use=FStar.Stubs.Reflection.V2.Data.fsti(64,3-64,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Pat_Var @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.pattern)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Pat_Var @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Pat_Var @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Pat_Var @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.pattern))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Pat_Var))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Pat_Var))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10); use=FStar.Stubs.Reflection.V2.Data.fsti(81,4-81,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
      FStar.Stubs.Reflection.V2.Data.aqualv)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Q_Meta @x1)
       FStar.Stubs.Reflection.V2.Data.aqualv))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Q_Meta))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Q_Meta))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10); use=FStar.Stubs.Reflection.V2.Data.fsti(147,4-147,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Abs @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Abs))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Abs))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10); use=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_App @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Tv_App @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Tv_App @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_App @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_App))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_App))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12); use=FStar.Stubs.Reflection.V2.Data.fsti(148,4-148,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Arrow @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Arrow))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Arrow))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16); use=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1 @x2 @x3 @x4)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_AscribedC @x1 @x2 @x3 @x4)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_AscribedC))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16); use=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1 @x2 @x3 @x4)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_AscribedT @x1 @x2 @x3 @x4)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_AscribedT))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(143,4-143,11); use=FStar.Stubs.Reflection.V2.Data.fsti(143,4-143,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_BVar @x1)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Tv_BVar @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_BVar @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_BVar))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_BVar))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(151,4-151,12); use=FStar.Stubs.Reflection.V2.Data.fsti(151,4-151,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Const @x1)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Tv_Const @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Const @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Const))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Const))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11); use=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_FVar @x1)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Tv_FVar @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_FVar @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_FVar))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_FVar))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10); use=FStar.Stubs.Reflection.V2.Data.fsti(153,4-153,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Let @x1 @x2 @x3 @x4 @x5)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Let))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Let))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12); use=FStar.Stubs.Reflection.V2.Data.fsti(154,4-154,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Match @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Tv_Match @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Tv_Match @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Tv_Match @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Match @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Match))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Match))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13); use=FStar.Stubs.Reflection.V2.Data.fsti(150,4-150,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Refine @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Refine))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Refine))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(149,4-149,11); use=FStar.Stubs.Reflection.V2.Data.fsti(149,4-149,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Type @x1)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Tv_Type @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Type @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Type))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Type))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12); use=FStar.Stubs.Reflection.V2.Data.fsti(145,4-145,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_UInst @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_UInst))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_UInst))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11); use=FStar.Stubs.Reflection.V2.Data.fsti(152,4-152,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x1 @x2)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x1 @x2)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Uvar @x1 @x2)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Uvar))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Uvar))
; subterm ordering
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10); use=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Tv_Var @x1)
      FStar.Stubs.Reflection.V2.Data.term_view)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (FStar.Stubs.Reflection.V2.Data.Tv_Var @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Tv_Var @x1)
       FStar.Stubs.Reflection.V2.Data.term_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Var))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Tv_Var))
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
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(76,4-76,8); use=Pulse.Syntax.Base.fsti(76,4-76,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Meta @x1) Pulse.Syntax.Base.qualifier)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Syntax.Base.Meta @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Meta @x1) Pulse.Syntax.Base.qualifier))
    :qid subterm_ordering_Pulse.Syntax.Base.Meta))
  :named subterm_ordering_Pulse.Syntax.Base.Meta))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Base.binder; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkbinder; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(90,5-90,11); use=Pulse.Syntax.Base.fsti(90,5-90,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkbinder @x1 @x2 @x3) Pulse.Syntax.Base.binder))
    :qid subterm_ordering_Pulse.Syntax.Base.Mkbinder))
  :named subterm_ordering_Pulse.Syntax.Base.Mkbinder))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Base.fv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkfv; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(79,5-79,7); use=Pulse.Syntax.Base.fsti(79,5-79,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkfv @x1 @x2) Pulse.Syntax.Base.fv)
     (and
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Syntax.Base.Mkfv @x1 @x2)))
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (Pulse.Syntax.Base.Mkfv @x1 @x2)))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkfv @x1 @x2) Pulse.Syntax.Base.fv))
    :qid subterm_ordering_Pulse.Syntax.Base.Mkfv))
  :named subterm_ordering_Pulse.Syntax.Base.Mkfv))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(38,5-38,12); use=Pulse.Syntax.Base.fsti(38,5-38,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Syntax.Base.Mkppname0 @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Syntax.Base.Mkppname0 @x1 @x2)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.Mkppname0 @x1 @x2) Pulse.Syntax.Base.ppname0))
    :qid subterm_ordering_Pulse.Syntax.Base.Mkppname0))
  :named subterm_ordering_Pulse.Syntax.Base.Mkppname0))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(280,4-280,15); use=Pulse.Syntax.Pure.fst(280,4-280,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Syntax.Pure.Tm_ExistsSL @x1 @x2 @x3)
      Pulse.Syntax.Pure.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Syntax.Pure.Tm_ExistsSL @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Syntax.Pure.Tm_ExistsSL @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Syntax.Pure.Tm_ExistsSL @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Syntax.Pure.Tm_ExistsSL @x1 @x2 @x3)
       Pulse.Syntax.Pure.term_view))
    :qid subterm_ordering_Pulse.Syntax.Pure.Tm_ExistsSL))
  :named subterm_ordering_Pulse.Syntax.Pure.Tm_ExistsSL))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(288,4-288,12); use=Pulse.Syntax.Pure.fst(288,4-288,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_FStar @x1) Pulse.Syntax.Pure.term_view)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Syntax.Pure.Tm_FStar @x1))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_FStar @x1) Pulse.Syntax.Pure.term_view))
    :qid subterm_ordering_Pulse.Syntax.Pure.Tm_FStar))
  :named subterm_ordering_Pulse.Syntax.Pure.Tm_FStar))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(281,4-281,15); use=Pulse.Syntax.Pure.fst(281,4-281,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Syntax.Pure.Tm_ForallSL @x1 @x2 @x3)
      Pulse.Syntax.Pure.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Syntax.Pure.Tm_ForallSL @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Syntax.Pure.Tm_ForallSL @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Syntax.Pure.Tm_ForallSL @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Syntax.Pure.Tm_ForallSL @x1 @x2 @x3)
       Pulse.Syntax.Pure.term_view))
    :qid subterm_ordering_Pulse.Syntax.Pure.Tm_ForallSL))
  :named subterm_ordering_Pulse.Syntax.Pure.Tm_ForallSL))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(284,4-284,10); use=Pulse.Syntax.Pure.fst(284,4-284,10)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Inv @x1 @x2) Pulse.Syntax.Pure.term_view)
     (and
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Syntax.Pure.Tm_Inv @x1 @x2)))
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (Pulse.Syntax.Pure.Tm_Inv @x1 @x2)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Inv @x1 @x2) Pulse.Syntax.Pure.term_view))
    :qid subterm_ordering_Pulse.Syntax.Pure.Tm_Inv))
  :named subterm_ordering_Pulse.Syntax.Pure.Tm_Inv))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(278,4-278,11); use=Pulse.Syntax.Pure.fst(278,4-278,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Pure @x1) Pulse.Syntax.Pure.term_view)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Syntax.Pure.Tm_Pure @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Pure @x1) Pulse.Syntax.Pure.term_view))
    :qid subterm_ordering_Pulse.Syntax.Pure.Tm_Pure))
  :named subterm_ordering_Pulse.Syntax.Pure.Tm_Pure))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(279,4-279,11); use=Pulse.Syntax.Pure.fst(279,4-279,11)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Star @x1 @x2) Pulse.Syntax.Pure.term_view)
     (and
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Syntax.Pure.Tm_Star @x1 @x2)))
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (Pulse.Syntax.Pure.Tm_Star @x1 @x2)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Pure.Tm_Star @x1 @x2) Pulse.Syntax.Pure.term_view))
    :qid subterm_ordering_Pulse.Syntax.Pure.Tm_Star))
  :named subterm_ordering_Pulse.Syntax.Pure.Tm_Star))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(282,4-282,15); use=Pulse.Syntax.Pure.fst(282,4-282,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Syntax.Pure.Tm_WithPure @x1 @x2 @x3)
      Pulse.Syntax.Pure.term_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Syntax.Pure.Tm_WithPure @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Syntax.Pure.Tm_WithPure @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Syntax.Pure.Tm_WithPure @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Syntax.Pure.Tm_WithPure @x1 @x2 @x3)
       Pulse.Syntax.Pure.term_view))
    :qid subterm_ordering_Pulse.Syntax.Pure.Tm_WithPure))
  :named subterm_ordering_Pulse.Syntax.Pure.Tm_WithPure))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Prims.list @u1 @x2))
      (HasType @x4 (Prims.list @u1 @x2)))
     (HasType
      (FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4)
      (Prims.list @u1 @x2)))
    :pattern ((FStar.List.Tot.Base.append.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
  :named token_correspondence_FStar.List.Tot.Base.append.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.op_At@tok @u0) @x1) @x2) @x3)
       (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.List.Tot.Base.op_At@tok @u0) @x1) @x2) @x3))
      :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
      :qid token_correspondence_FStar.List.Tot.Base.op_At.1))
    :pattern ((FStar.List.Tot.Base.op_At@tok @u0))
    :qid token_correspondence_FStar.List.Tot.Base.op_At))
  :named token_correspondence_FStar.List.Tot.Base.op_At))
; Name-token correspondence
;;; Fact-ids: Name FStar.Pervasives.Native.fst; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
  (forall ((@u0 Universe) (@u1 Universe))
   (! ;; def=FStar.Pervasives.Native.fst(57,4-57,7); use=FStar.Pervasives.Native.fst(57,4-57,7)
    (forall ((@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.fst@tok @u0 @u1) @x2) @x3) @x4)
       (FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (FStar.Pervasives.Native.fst@tok @u0 @u1) @x2) @x3) @x4))
      :pattern ((FStar.Pervasives.Native.fst @u0 @u1 @x2 @x3 @x4))
      :qid token_correspondence_FStar.Pervasives.Native.fst.1))
    :pattern ((FStar.Pervasives.Native.fst@tok @u0 @u1))
    :qid token_correspondence_FStar.Pervasives.Native.fst))
  :named token_correspondence_FStar.Pervasives.Native.fst))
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
;;; Fact-ids: Name FStar.Pervasives.either; Namespace FStar.Pervasives; Name FStar.Pervasives.Inl; Namespace FStar.Pervasives; Name FStar.Pervasives.Inr; Namespace FStar.Pervasives
(assert
 (! ;; def=FStar.Pervasives.fsti(584,5-584,11); use=FStar.Pervasives.fsti(584,5-584,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2) @x3)
     (FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (FStar.Pervasives.either@tok @u0 @u1) @x2) @x3))
    :pattern ((FStar.Pervasives.either @u0 @u1 @x2 @x3))
    :qid token_correspondence_FStar.Pervasives.either@tok))
  :named token_correspondence_FStar.Pervasives.either@tok))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Reflection.V2.Collect.collect_app_ln'; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(29,8-29,23); use=FStar.Reflection.V2.Collect.fst(29,8-29,23)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))
      (HasType @x2 FStar.Stubs.Reflection.Types.term))
     (HasType
      (FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented @u0 @x1 @x2)
      (FStar.Pervasives.Native.tuple2
       U_zero
       U_zero
       FStar.Stubs.Reflection.Types.term
       (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))))
    :pattern ((FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented))
  :named token_correspondence_FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Reflection.V2.Collect.inspect_ln_unascribe; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(22,8-22,28); use=FStar.Reflection.V2.Collect.fst(22,8-22,28)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 FStar.Stubs.Reflection.Types.term)
     (HasType
      (FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented @u0 @x1)
      (Tm_refine_0eeb5b6339b7f297859793f1f752562c @x1)))
    :pattern ((FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented @u0 @x1))
    :qid token_correspondence_FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented))
  :named token_correspondence_FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name FStar.Reflection.V2.Derived.mk_app; Namespace FStar.Reflection.V2.Derived
(assert
 (! ;; def=FStar.Reflection.V2.Derived.fst(91,8-91,14); use=FStar.Reflection.V2.Derived.fst(91,8-91,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 FStar.Stubs.Reflection.Types.term)
      (HasType @x2 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv)))
     (HasType
      (FStar.Reflection.V2.Derived.mk_app.fuel_instrumented @u0 @x1 @x2)
      FStar.Stubs.Reflection.Types.term))
    :pattern ((FStar.Reflection.V2.Derived.mk_app.fuel_instrumented @u0 @x1 @x2))
    :qid token_correspondence_FStar.Reflection.V2.Derived.mk_app.fuel_instrumented))
  :named token_correspondence_FStar.Reflection.V2.Derived.mk_app.fuel_instrumented))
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
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Syntax.Pure.inspect_term; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(403,8-403,20); use=Pulse.Syntax.Pure.fst(403,8-403,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 FStar.Stubs.Reflection.Types.term)
     (HasType
      (Pulse.Syntax.Pure.inspect_term.fuel_instrumented @u0 @x1)
      (Tm_refine_df35b6bfe4d1f2974699760561354591 @x1)))
    :pattern ((Pulse.Syntax.Pure.inspect_term.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Pulse.Syntax.Pure.inspect_term.fuel_instrumented))
  :named token_correspondence_Pulse.Syntax.Pure.inspect_term.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Char.char; Namespace FStar.Char
(assert
 (! ;; def=FStar.Char.fsti(33,4-33,8); use=FStar.Char.fsti(33,4-33,8)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Char.char @u0) Prims.eqtype)
    :pattern ((FStar.Char.char @u0))
    :qid typing_FStar.Char.char))
  :named typing_FStar.Char.char))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.append; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(119,8-119,14); use=FStar.List.Tot.Base.fst(119,8-119,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.append))
  :named typing_FStar.List.Tot.Base.append))
; free var typing
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Prims.list @u0 @x1))
      (HasType @x3 (Prims.list @u0 @x1)))
     (HasType (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (Prims.list @u0 @x1)))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid typing_FStar.List.Tot.Base.op_At))
  :named typing_FStar.List.Tot.Base.op_At))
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
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! ;; def=FStar.Range.fsti(30,4-30,9); use=FStar.Range.fsti(30,4-30,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Range.range @u0) Prims.eqtype)
    :pattern ((FStar.Range.range @u0))
    :qid typing_FStar.Range.range))
  :named typing_FStar.Range.range))
; free var typing
;;; Fact-ids: Name FStar.Range.range_0; Namespace FStar.Range
(assert
 (! ;; def=FStar.Range.fsti(33,4-33,11); use=FStar.Range.fsti(33,4-33,11)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Range.range_0 @u0) (FStar.Range.range Dummy_value))
    :pattern ((FStar.Range.range_0 @u0))
    :qid typing_FStar.Range.range_0))
  :named typing_FStar.Range.range_0))
; free var typing
;;; Fact-ids: Name FStar.Reflection.Const.squash_qn; Namespace FStar.Reflection.Const
(assert
 (! ;; def=FStar.Reflection.Const.fst(35,4-35,13); use=FStar.Reflection.Const.fst(35,4-35,13)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Reflection.Const.squash_qn @u0) (Prims.list U_zero Prims.string))
    :pattern ((FStar.Reflection.Const.squash_qn @u0))
    :qid typing_FStar.Reflection.Const.squash_qn))
  :named typing_FStar.Reflection.Const.squash_qn))
; free var typing
;;; Fact-ids: Name FStar.Reflection.Typing.mk_binder; Namespace FStar.Reflection.Typing
(assert
 (! ;; def=FStar.Reflection.Typing.fsti(158,4-158,13); use=FStar.Reflection.Typing.fsti(158,4-158,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Reflection.Typing.pp_name_t)
      (HasType @x1 FStar.Stubs.Reflection.Types.term)
      (HasType @x2 FStar.Stubs.Reflection.V2.Data.aqualv))
     (HasType (FStar.Reflection.Typing.mk_binder @x0 @x1 @x2) FStar.Stubs.Reflection.Types.binder))
    :pattern ((FStar.Reflection.Typing.mk_binder @x0 @x1 @x2))
    :qid typing_FStar.Reflection.Typing.mk_binder))
  :named typing_FStar.Reflection.Typing.mk_binder))
; free var typing
;;; Fact-ids: Name FStar.Reflection.Typing.pp_name_t; Namespace FStar.Reflection.Typing
(assert
 (! (HasType FStar.Reflection.Typing.pp_name_t (Tm_type U_zero))
  :named typing_FStar.Reflection.Typing.pp_name_t))
; free var typing
;;; Fact-ids: Name FStar.Reflection.V2.Collect.collect_app_ln; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(36,4-36,18); use=FStar.Reflection.V2.Collect.fst(36,4-36,18)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.term)
     (HasType
      (FStar.Reflection.V2.Collect.collect_app_ln @x0)
      (FStar.Pervasives.Native.tuple2
       U_zero
       U_zero
       FStar.Stubs.Reflection.Types.term
       (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))))
    :pattern ((FStar.Reflection.V2.Collect.collect_app_ln @x0))
    :qid typing_FStar.Reflection.V2.Collect.collect_app_ln))
  :named typing_FStar.Reflection.V2.Collect.collect_app_ln))
; free var typing
;;; Fact-ids: Name FStar.Reflection.V2.Collect.collect_app_ln'; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(29,8-29,23); use=FStar.Reflection.V2.Collect.fst(29,8-29,23)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))
      (HasType @x1 FStar.Stubs.Reflection.Types.term))
     (HasType
      (FStar.Reflection.V2.Collect.collect_app_ln_ @x0 @x1)
      (FStar.Pervasives.Native.tuple2
       U_zero
       U_zero
       FStar.Stubs.Reflection.Types.term
       (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv))))
    :pattern ((FStar.Reflection.V2.Collect.collect_app_ln_ @x0 @x1))
    :qid typing_FStar.Reflection.V2.Collect.collect_app_ln_))
  :named typing_FStar.Reflection.V2.Collect.collect_app_ln_))
; free var typing
;;; Fact-ids: Name FStar.Reflection.V2.Collect.inspect_ln_unascribe; Namespace FStar.Reflection.V2.Collect
(assert
 (! ;; def=FStar.Reflection.V2.Collect.fst(22,8-22,28); use=FStar.Reflection.V2.Collect.fst(22,8-22,28)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.term)
     (HasType
      (FStar.Reflection.V2.Collect.inspect_ln_unascribe @x0)
      (Tm_refine_0eeb5b6339b7f297859793f1f752562c @x0)))
    :pattern ((FStar.Reflection.V2.Collect.inspect_ln_unascribe @x0))
    :qid typing_FStar.Reflection.V2.Collect.inspect_ln_unascribe))
  :named typing_FStar.Reflection.V2.Collect.inspect_ln_unascribe))
; free var typing
;;; Fact-ids: Name FStar.Reflection.V2.Derived.mk_app; Namespace FStar.Reflection.V2.Derived
(assert
 (! ;; def=FStar.Reflection.V2.Derived.fst(91,8-91,14); use=FStar.Reflection.V2.Derived.fst(91,8-91,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Stubs.Reflection.Types.term)
      (HasType @x1 (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv)))
     (HasType (FStar.Reflection.V2.Derived.mk_app @x0 @x1) FStar.Stubs.Reflection.Types.term))
    :pattern ((FStar.Reflection.V2.Derived.mk_app @x0 @x1))
    :qid typing_FStar.Reflection.V2.Derived.mk_app))
  :named typing_FStar.Reflection.V2.Derived.mk_app))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.is_sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(36,4-36,13); use=FStar.Sealed.Inhabited.fst(36,4-36,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 @x1)
      (HasType @x3 (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2)))
     (HasType (FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.Sealed.Inhabited.is_sealed @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sealed.Inhabited.is_sealed))
  :named typing_FStar.Sealed.Inhabited.is_sealed))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.seal; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(48,4-48,8); use=FStar.Sealed.Inhabited.fst(48,4-48,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1) (HasType @x3 @x1))
     (HasType
      (FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3)
      (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2)))
    :pattern ((FStar.Sealed.Inhabited.seal @u0 @x1 @x2 @x3))
    :qid typing_FStar.Sealed.Inhabited.seal))
  :named typing_FStar.Sealed.Inhabited.seal))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(42,4-42,10); use=FStar.Sealed.Inhabited.fst(42,4-42,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sealed.Inhabited.sealed @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Sealed.Inhabited.sealed @u0 @x1 @x2))
    :qid typing_FStar.Sealed.Inhabited.sealed))
  :named typing_FStar.Sealed.Inhabited.sealed))
; free var typing
;;; Fact-ids: Name FStar.Sealed.Inhabited.sealed_; Namespace FStar.Sealed.Inhabited
(assert
 (! ;; def=FStar.Sealed.Inhabited.fst(30,4-30,11); use=FStar.Sealed.Inhabited.fst(30,4-30,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((FStar.Sealed.Inhabited.sealed_ @u0 @x1 @x2))
    :qid typing_FStar.Sealed.Inhabited.sealed_))
  :named typing_FStar.Sealed.Inhabited.sealed_))
; free var typing
;;; Fact-ids: Name FStar.Sealed.seal; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(47,4-47,8); use=FStar.Sealed.fsti(47,4-47,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 @x1))
     (HasType (FStar.Sealed.seal @u0 @x1 @x2) (FStar.Sealed.sealed @u0 @x1)))
    :pattern ((FStar.Sealed.seal @u0 @x1 @x2))
    :qid typing_FStar.Sealed.seal))
  :named typing_FStar.Sealed.seal))
; free var typing
;;; Fact-ids: Name FStar.Sealed.sealed; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(34,9-34,15); use=FStar.Sealed.fsti(34,9-34,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Sealed.sealed @u0 @x1) (Tm_type U_zero)))
    :pattern ((FStar.Sealed.sealed @u0 @x1))
    :qid typing_FStar.Sealed.sealed))
  :named typing_FStar.Sealed.sealed))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.binder; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.binder (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.binder))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.bv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.bv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.bv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.comp; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.comp (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.comp))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.ctx_uvar_and_subst; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.ctx_uvar_and_subst (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.ctx_uvar_and_subst))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.fv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.fv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.fv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.name; Namespace FStar.Stubs.Reflection.Types
(assert
 (! ;; def=FStar.Stubs.Reflection.Types.fsti(37,5-37,9); use=FStar.Stubs.Reflection.Types.fsti(37,5-37,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Stubs.Reflection.Types.name @u0) Prims.eqtype)
    :pattern ((FStar.Stubs.Reflection.Types.name @u0))
    :qid typing_FStar.Stubs.Reflection.Types.name))
  :named typing_FStar.Stubs.Reflection.Types.name))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.namedv; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.namedv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.namedv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.term))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.typ; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.typ (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.typ))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.universe))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_binder; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(70,4-70,18); use=FStar.Stubs.Reflection.V2.Builtins.fsti(70,4-70,18)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.binder)
     (HasType
      (FStar.Stubs.Reflection.V2.Builtins.inspect_binder @x0)
      (Tm_refine_fe0ce19eb9a4fa4a8529b9e30621b6db @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Builtins.inspect_binder @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Builtins.inspect_binder))
  :named typing_FStar.Stubs.Reflection.V2.Builtins.inspect_binder))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_fv; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(58,4-58,14); use=FStar.Stubs.Reflection.V2.Builtins.fsti(58,4-58,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.fv)
     (HasType
      (FStar.Stubs.Reflection.V2.Builtins.inspect_fv @x0)
      (FStar.Stubs.Reflection.Types.name Dummy_value)))
    :pattern ((FStar.Stubs.Reflection.V2.Builtins.inspect_fv @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Builtins.inspect_fv))
  :named typing_FStar.Stubs.Reflection.V2.Builtins.inspect_fv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_ln; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(49,4-49,14); use=FStar.Stubs.Reflection.V2.Builtins.fsti(49,4-49,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.term)
     (HasType
      (FStar.Stubs.Reflection.V2.Builtins.inspect_ln @x0)
      (Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659 @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Builtins.inspect_ln @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Builtins.inspect_ln))
  :named typing_FStar.Stubs.Reflection.V2.Builtins.inspect_ln))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.pack_binder; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(71,4-71,15); use=FStar.Stubs.Reflection.V2.Builtins.fsti(71,4-71,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.binder_view)
     (HasType
      (FStar.Stubs.Reflection.V2.Builtins.pack_binder @x0)
      FStar.Stubs.Reflection.Types.binder))
    :pattern ((FStar.Stubs.Reflection.V2.Builtins.pack_binder @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Builtins.pack_binder))
  :named typing_FStar.Stubs.Reflection.V2.Builtins.pack_binder))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.pack_fv; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(59,4-59,11); use=FStar.Stubs.Reflection.V2.Builtins.fsti(59,4-59,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Stubs.Reflection.Types.name Dummy_value))
     (HasType (FStar.Stubs.Reflection.V2.Builtins.pack_fv @x0) FStar.Stubs.Reflection.Types.fv))
    :pattern ((FStar.Stubs.Reflection.V2.Builtins.pack_fv @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Builtins.pack_fv))
  :named typing_FStar.Stubs.Reflection.V2.Builtins.pack_fv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.pack_ln; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(50,4-50,11); use=FStar.Stubs.Reflection.V2.Builtins.fsti(50,4-50,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.term_view)
     (HasType (FStar.Stubs.Reflection.V2.Builtins.pack_ln @x0) FStar.Stubs.Reflection.Types.term))
    :pattern ((FStar.Stubs.Reflection.V2.Builtins.pack_ln @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Builtins.pack_ln))
  :named typing_FStar.Stubs.Reflection.V2.Builtins.pack_ln))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__attrs; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(107,2-107,7); use=FStar.Stubs.Reflection.V2.Data.fsti(107,2-107,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.binder_view)
     (HasType
      (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__attrs @x0)
      (Prims.list U_zero FStar.Stubs.Reflection.Types.term)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__attrs @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__attrs))
  :named typing_FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__attrs))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(108,2-108,8); use=FStar.Stubs.Reflection.V2.Data.fsti(108,2-108,8)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.binder_view)
     (HasType
      (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname @x0)
      FStar.Stubs.Reflection.V2.Data.ppname_t))
    :pattern ((FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname))
  :named typing_FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__ppname))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(106,2-106,6); use=FStar.Stubs.Reflection.V2.Data.fsti(106,2-106,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.binder_view)
     (HasType
      (FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual @x0)
      FStar.Stubs.Reflection.V2.Data.aqualv))
    :pattern ((FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual))
  :named typing_FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.argv; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.argv (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.argv))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.binder_is_simple; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(126,4-126,20); use=FStar.Stubs.Reflection.V2.Data.fsti(126,4-126,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.binder)
     (HasType (FStar.Stubs.Reflection.V2.Data.binder_is_simple @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.binder_is_simple @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.binder_is_simple))
  :named typing_FStar.Stubs.Reflection.V2.Data.binder_is_simple))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.branch; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.branch (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.branch))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.notAscription; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(160,4-160,17); use=FStar.Stubs.Reflection.V2.Data.fsti(160,4-160,17)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.term_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.notAscription @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.notAscription @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.notAscription))
  :named typing_FStar.Stubs.Reflection.V2.Data.notAscription))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.ppname_t; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.ppname_t (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.ppname_t))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.simple_binder; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.simple_binder (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.simple_binder))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.universes; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.universes (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.V2.Data.universes))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14); use=FStar.Stubs.Reflection.V2.Data.fsti(79,4-79,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.aqualv)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16); use=FStar.Stubs.Reflection.V2.Data.fsti(156,4-156,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.term_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16); use=FStar.Stubs.Reflection.V2.Data.fsti(155,4-155,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.term_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(158,4-158,13); use=FStar.Stubs.Reflection.V2.Data.fsti(158,4-158,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.term_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Unsupp @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Unsupp @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Unsupp))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Unsupp))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10); use=FStar.Stubs.Reflection.V2.Data.fsti(142,4-142,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.term_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Var @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Var @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Var))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Var))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.match_returns_ascription; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (HasType FStar.Stubs.Syntax.Syntax.match_returns_ascription (Tm_type U_zero))
  :named typing_FStar.Stubs.Syntax.Syntax.match_returns_ascription))
; free var typing
;;; Fact-ids: Name FStar.Tactics.NamedView.term; Namespace FStar.Tactics.NamedView
(assert
 (! (HasType FStar.Tactics.NamedView.term (Tm_type U_zero))
  :named typing_FStar.Tactics.NamedView.term))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.bool) (HasType (Prims.op_Negation @x0) Prims.bool))
    :pattern ((Prims.op_Negation @x0))
    :qid typing_Prims.op_Negation))
  :named typing_Prims.op_Negation))
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
; free var typing
;;; Fact-ids: Name Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p; Namespace Pulse.Checker.Prover.RewritesTo
(assert
 (! ;; def=Pulse.Checker.Prover.RewritesTo.fsti(22,4-22,20); use=Pulse.Checker.Prover.RewritesTo.fsti(22,4-22,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.typ)
     (HasType
      (Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p @x0)
      (FStar.Pervasives.Native.option
       U_zero
       (FStar.Pervasives.Native.tuple2 U_zero U_zero Pulse.Syntax.Base.term Pulse.Syntax.Base.term))))
    :pattern ((Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p @x0))
    :qid typing_Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p))
  :named typing_Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p))
; free var typing
;;; Fact-ids: Name Pulse.Elaborate.Pure.elab_qual_for_application; Namespace Pulse.Elaborate.Pure
(assert
 (! ;; def=Pulse.Elaborate.Pure.fst(41,4-41,29); use=Pulse.Elaborate.Pure.fst(41,4-41,29)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Pervasives.Native.option U_zero Pulse.Syntax.Base.qualifier))
     (HasType
      (Pulse.Elaborate.Pure.elab_qual_for_application @x0)
      FStar.Stubs.Reflection.V2.Data.aqualv))
    :pattern ((Pulse.Elaborate.Pure.elab_qual_for_application @x0))
    :qid typing_Pulse.Elaborate.Pure.elab_qual_for_application))
  :named typing_Pulse.Elaborate.Pure.elab_qual_for_application))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.binder_of_t_q_s; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(255,4-255,19); use=Pulse.Reflection.Util.fst(255,4-255,19)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Stubs.Reflection.Types.term)
      (HasType @x1 FStar.Stubs.Reflection.V2.Data.aqualv)
      (HasType @x2 FStar.Reflection.Typing.pp_name_t))
     (HasType
      (Pulse.Reflection.Util.binder_of_t_q_s @x0 @x1 @x2)
      FStar.Stubs.Reflection.Types.binder))
    :pattern ((Pulse.Reflection.Util.binder_of_t_q_s @x0 @x1 @x2))
    :qid typing_Pulse.Reflection.Util.binder_of_t_q_s))
  :named typing_Pulse.Reflection.Util.binder_of_t_q_s))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.emp_inames_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(787,4-787,18); use=Pulse.Reflection.Util.fst(787,4-787,18)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.emp_inames_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.emp_inames_lid @u0))
    :qid typing_Pulse.Reflection.Util.emp_inames_lid))
  :named typing_Pulse.Reflection.Util.emp_inames_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.emp_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(47,4-47,11); use=Pulse.Reflection.Util.fst(47,4-47,11)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.emp_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.emp_lid @u0))
    :qid typing_Pulse.Reflection.Util.emp_lid))
  :named typing_Pulse.Reflection.Util.emp_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.exists_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(131,4-131,14); use=Pulse.Reflection.Util.fst(131,4-131,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.exists_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.exists_lid @u0))
    :qid typing_Pulse.Reflection.Util.exists_lid))
  :named typing_Pulse.Reflection.Util.exists_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.forall_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(135,4-135,14); use=Pulse.Reflection.Util.fst(135,4-135,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.forall_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.forall_lid @u0))
    :qid typing_Pulse.Reflection.Util.forall_lid))
  :named typing_Pulse.Reflection.Util.forall_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.inames_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(785,4-785,14); use=Pulse.Reflection.Util.fst(785,4-785,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.inames_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.inames_lid @u0))
    :qid typing_Pulse.Reflection.Util.inames_lid))
  :named typing_Pulse.Reflection.Util.inames_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.inv_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(786,4-786,11); use=Pulse.Reflection.Util.fst(786,4-786,11)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.inv_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.inv_lid @u0))
    :qid typing_Pulse.Reflection.Util.inv_lid))
  :named typing_Pulse.Reflection.Util.inv_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.is_unreachable_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(48,4-48,22); use=Pulse.Reflection.Util.fst(48,4-48,22)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.is_unreachable_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.is_unreachable_lid @u0))
    :qid typing_Pulse.Reflection.Util.is_unreachable_lid))
  :named typing_Pulse.Reflection.Util.is_unreachable_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.mk_abs_with_name; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(270,4-270,20); use=Pulse.Reflection.Util.fst(270,4-270,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Reflection.Typing.pp_name_t)
      (HasType @x1 FStar.Stubs.Reflection.Types.term)
      (HasType @x2 FStar.Stubs.Reflection.V2.Data.aqualv)
      (HasType @x3 FStar.Stubs.Reflection.Types.term))
     (HasType
      (Pulse.Reflection.Util.mk_abs_with_name @x0 @x1 @x2 @x3)
      FStar.Stubs.Reflection.Types.term))
    :pattern ((Pulse.Reflection.Util.mk_abs_with_name @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Reflection.Util.mk_abs_with_name))
  :named typing_Pulse.Reflection.Util.mk_abs_with_name))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.mk_abs_with_name_and_range; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(271,4-271,30); use=Pulse.Reflection.Util.fst(271,4-271,30)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Reflection.Typing.pp_name_t)
      (HasType @x1 Pulse.RuntimeUtils.range)
      (HasType @x2 FStar.Stubs.Reflection.Types.term)
      (HasType @x3 FStar.Stubs.Reflection.V2.Data.aqualv)
      (HasType @x4 FStar.Stubs.Reflection.Types.term))
     (HasType
      (Pulse.Reflection.Util.mk_abs_with_name_and_range @x0 @x1 @x2 @x3 @x4)
      FStar.Stubs.Reflection.Types.term))
    :pattern ((Pulse.Reflection.Util.mk_abs_with_name_and_range @x0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Reflection.Util.mk_abs_with_name_and_range))
  :named typing_Pulse.Reflection.Util.mk_abs_with_name_and_range))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.mk_exists; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(289,4-289,13); use=Pulse.Reflection.Util.fst(289,4-289,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Stubs.Reflection.Types.universe)
      (HasType @x1 FStar.Stubs.Reflection.Types.term)
      (HasType @x2 FStar.Stubs.Reflection.Types.term))
     (HasType (Pulse.Reflection.Util.mk_exists @x0 @x1 @x2) FStar.Stubs.Reflection.Types.term))
    :pattern ((Pulse.Reflection.Util.mk_exists @x0 @x1 @x2))
    :qid typing_Pulse.Reflection.Util.mk_exists))
  :named typing_Pulse.Reflection.Util.mk_exists))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.mk_forall; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(294,4-294,13); use=Pulse.Reflection.Util.fst(294,4-294,13)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Stubs.Reflection.Types.universe)
      (HasType @x1 FStar.Stubs.Reflection.Types.term)
      (HasType @x2 FStar.Stubs.Reflection.Types.term))
     (HasType (Pulse.Reflection.Util.mk_forall @x0 @x1 @x2) FStar.Stubs.Reflection.Types.term))
    :pattern ((Pulse.Reflection.Util.mk_forall @x0 @x1 @x2))
    :qid typing_Pulse.Reflection.Util.mk_forall))
  :named typing_Pulse.Reflection.Util.mk_forall))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.mk_pulse_lib_core_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(32,4-32,25); use=Pulse.Reflection.Util.fst(32,4-32,25)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.string)
     (HasType (Pulse.Reflection.Util.mk_pulse_lib_core_lid @x0) (Prims.list U_zero Prims.string)))
    :pattern ((Pulse.Reflection.Util.mk_pulse_lib_core_lid @x0))
    :qid typing_Pulse.Reflection.Util.mk_pulse_lib_core_lid))
  :named typing_Pulse.Reflection.Util.mk_pulse_lib_core_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.mk_pulse_lib_forall_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(133,4-133,27); use=Pulse.Reflection.Util.fst(133,4-133,27)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.string)
     (HasType (Pulse.Reflection.Util.mk_pulse_lib_forall_lid @x0) (Prims.list U_zero Prims.string)))
    :pattern ((Pulse.Reflection.Util.mk_pulse_lib_forall_lid @x0))
    :qid typing_Pulse.Reflection.Util.mk_pulse_lib_forall_lid))
  :named typing_Pulse.Reflection.Util.mk_pulse_lib_forall_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.mk_star; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(124,4-124,11); use=Pulse.Reflection.Util.fst(124,4-124,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Stubs.Reflection.Types.term)
      (HasType @x1 FStar.Stubs.Reflection.Types.term))
     (HasType (Pulse.Reflection.Util.mk_star @x0 @x1) FStar.Stubs.Reflection.Types.term))
    :pattern ((Pulse.Reflection.Util.mk_star @x0 @x1))
    :qid typing_Pulse.Reflection.Util.mk_star))
  :named typing_Pulse.Reflection.Util.mk_star))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.mk_with_pure; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(318,4-318,16); use=Pulse.Reflection.Util.fst(318,4-318,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Stubs.Reflection.Types.term)
      (HasType @x1 FStar.Stubs.Reflection.Types.term))
     (HasType (Pulse.Reflection.Util.mk_with_pure @x0 @x1) FStar.Stubs.Reflection.Types.term))
    :pattern ((Pulse.Reflection.Util.mk_with_pure @x0 @x1))
    :qid typing_Pulse.Reflection.Util.mk_with_pure))
  :named typing_Pulse.Reflection.Util.mk_with_pure))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.pulse_lib_core; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(31,4-31,18); use=Pulse.Reflection.Util.fst(31,4-31,18)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.pulse_lib_core @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.pulse_lib_core @u0))
    :qid typing_Pulse.Reflection.Util.pulse_lib_core))
  :named typing_Pulse.Reflection.Util.pulse_lib_core))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.pulse_lib_forall; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(132,4-132,20); use=Pulse.Reflection.Util.fst(132,4-132,20)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.pulse_lib_forall @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.pulse_lib_forall @u0))
    :qid typing_Pulse.Reflection.Util.pulse_lib_forall))
  :named typing_Pulse.Reflection.Util.pulse_lib_forall))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.pure_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(130,4-130,12); use=Pulse.Reflection.Util.fst(130,4-130,12)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.pure_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.pure_lid @u0))
    :qid typing_Pulse.Reflection.Util.pure_lid))
  :named typing_Pulse.Reflection.Util.pure_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.slprop_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(44,4-44,14); use=Pulse.Reflection.Util.fst(44,4-44,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.slprop_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.slprop_lid @u0))
    :qid typing_Pulse.Reflection.Util.slprop_lid))
  :named typing_Pulse.Reflection.Util.slprop_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.star_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(122,4-122,12); use=Pulse.Reflection.Util.fst(122,4-122,12)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.star_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.star_lid @u0))
    :qid typing_Pulse.Reflection.Util.star_lid))
  :named typing_Pulse.Reflection.Util.star_lid))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.tm_is_unreachable; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(49,4-49,21); use=Pulse.Reflection.Util.fst(49,4-49,21)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.tm_is_unreachable @u0) FStar.Stubs.Reflection.Types.term)
    :pattern ((Pulse.Reflection.Util.tm_is_unreachable @u0))
    :qid typing_Pulse.Reflection.Util.tm_is_unreachable))
  :named typing_Pulse.Reflection.Util.tm_is_unreachable))
; free var typing
;;; Fact-ids: Name Pulse.Reflection.Util.with_pure_lid; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(316,4-316,17); use=Pulse.Reflection.Util.fst(316,4-316,17)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.with_pure_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.with_pure_lid @u0))
    :qid typing_Pulse.Reflection.Util.with_pure_lid))
  :named typing_Pulse.Reflection.Util.with_pure_lid))
; free var typing
;;; Fact-ids: Name Pulse.RuntimeUtils.binder_range; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(40,4-40,16); use=Pulse.RuntimeUtils.fsti(40,4-40,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.binder)
     (HasType (Pulse.RuntimeUtils.binder_range @x0) Pulse.RuntimeUtils.range))
    :pattern ((Pulse.RuntimeUtils.binder_range @x0))
    :qid typing_Pulse.RuntimeUtils.binder_range))
  :named typing_Pulse.RuntimeUtils.binder_range))
; free var typing
;;; Fact-ids: Name Pulse.RuntimeUtils.binder_set_range; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(39,4-39,20); use=Pulse.RuntimeUtils.fsti(39,4-39,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Stubs.Reflection.Types.binder) (HasType @x1 Pulse.RuntimeUtils.range))
     (HasType
      (Pulse.RuntimeUtils.binder_set_range @x0 @x1)
      (Tm_refine_29d72ba759bb35d182f146fcca2260a6 @x0)))
    :pattern ((Pulse.RuntimeUtils.binder_set_range @x0 @x1))
    :qid typing_Pulse.RuntimeUtils.binder_set_range))
  :named typing_Pulse.RuntimeUtils.binder_set_range))
; free var typing
;;; Fact-ids: Name Pulse.RuntimeUtils.range; Namespace Pulse.RuntimeUtils
(assert
 (! (HasType Pulse.RuntimeUtils.range (Tm_type U_zero)) :named typing_Pulse.RuntimeUtils.range))
; free var typing
;;; Fact-ids: Name Pulse.RuntimeUtils.range_of_term; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(41,4-41,17); use=Pulse.RuntimeUtils.fsti(41,4-41,17)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Tactics.NamedView.term)
     (HasType (Pulse.RuntimeUtils.range_of_term @x0) Pulse.RuntimeUtils.range))
    :pattern ((Pulse.RuntimeUtils.range_of_term @x0))
    :qid typing_Pulse.RuntimeUtils.range_of_term))
  :named typing_Pulse.RuntimeUtils.range_of_term))
; free var typing
;;; Fact-ids: Name Pulse.RuntimeUtils.set_range; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(43,4-43,13); use=Pulse.RuntimeUtils.fsti(43,4-43,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Tactics.NamedView.term) (HasType @x1 Pulse.RuntimeUtils.range))
     (HasType
      (Pulse.RuntimeUtils.set_range @x0 @x1)
      (Tm_refine_47c09a37d635981afecac162f584abde @x0)))
    :pattern ((Pulse.RuntimeUtils.set_range @x0 @x1))
    :qid typing_Pulse.RuntimeUtils.set_range))
  :named typing_Pulse.RuntimeUtils.set_range))
; free var typing
;;; Fact-ids: Name Pulse.RuntimeUtils.union_ranges; Namespace Pulse.RuntimeUtils
(assert
 (! ;; def=Pulse.RuntimeUtils.fsti(47,4-47,16); use=Pulse.RuntimeUtils.fsti(47,4-47,16)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.RuntimeUtils.range) (HasType @x1 Pulse.RuntimeUtils.range))
     (HasType (Pulse.RuntimeUtils.union_ranges @x0 @x1) Pulse.RuntimeUtils.range))
    :pattern ((Pulse.RuntimeUtils.union_ranges @x0 @x1))
    :qid typing_Pulse.RuntimeUtils.union_ranges))
  :named typing_Pulse.RuntimeUtils.union_ranges))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(92,2-92,15); use=Pulse.Syntax.Base.fsti(92,2-92,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.binder)
     (HasType (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname @x0) Pulse.Syntax.Base.ppname))
    :pattern ((Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname @x0))
    :qid typing_Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname))
  :named typing_Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ppname))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(91,2-91,11); use=Pulse.Syntax.Base.fsti(91,2-91,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.binder)
     (HasType (Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty @x0) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty @x0))
    :qid typing_Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty))
  :named typing_Pulse.Syntax.Base.__proj__Mkbinder__item__binder_ty))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkfv__item__fv_name; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(80,2-80,9); use=Pulse.Syntax.Base.fsti(80,2-80,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.fv)
     (HasType
      (Pulse.Syntax.Base.__proj__Mkfv__item__fv_name @x0)
      (FStar.Stubs.Reflection.Types.name Dummy_value)))
    :pattern ((Pulse.Syntax.Base.__proj__Mkfv__item__fv_name @x0))
    :qid typing_Pulse.Syntax.Base.__proj__Mkfv__item__fv_name))
  :named typing_Pulse.Syntax.Base.__proj__Mkfv__item__fv_name))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkfv__item__fv_range; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(81,2-81,10); use=Pulse.Syntax.Base.fsti(81,2-81,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.fv)
     (HasType (Pulse.Syntax.Base.__proj__Mkfv__item__fv_range @x0) Pulse.Syntax.Base.range))
    :pattern ((Pulse.Syntax.Base.__proj__Mkfv__item__fv_range @x0))
    :qid typing_Pulse.Syntax.Base.__proj__Mkfv__item__fv_range))
  :named typing_Pulse.Syntax.Base.__proj__Mkfv__item__fv_range))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkppname0__item__name; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(39,2-39,6); use=Pulse.Syntax.Base.fsti(39,2-39,6)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.ppname0)
     (HasType
      (Pulse.Syntax.Base.__proj__Mkppname0__item__name @x0)
      FStar.Reflection.Typing.pp_name_t))
    :pattern ((Pulse.Syntax.Base.__proj__Mkppname0__item__name @x0))
    :qid typing_Pulse.Syntax.Base.__proj__Mkppname0__item__name))
  :named typing_Pulse.Syntax.Base.__proj__Mkppname0__item__name))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.__proj__Mkppname0__item__range; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(40,2-40,7); use=Pulse.Syntax.Base.fsti(40,2-40,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.ppname0)
     (HasType (Pulse.Syntax.Base.__proj__Mkppname0__item__range @x0) Pulse.Syntax.Base.range))
    :pattern ((Pulse.Syntax.Base.__proj__Mkppname0__item__range @x0))
    :qid typing_Pulse.Syntax.Base.__proj__Mkppname0__item__range))
  :named typing_Pulse.Syntax.Base.__proj__Mkppname0__item__range))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.as_fv; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(83,4-83,9); use=Pulse.Syntax.Base.fsti(83,4-83,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Stubs.Reflection.Types.name Dummy_value))
     (HasType (Pulse.Syntax.Base.as_fv @x0) Pulse.Syntax.Base.fv))
    :pattern ((Pulse.Syntax.Base.as_fv @x0))
    :qid typing_Pulse.Syntax.Base.as_fv))
  :named typing_Pulse.Syntax.Base.as_fv))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.binder_attrs_default; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(386,4-386,24); use=Pulse.Syntax.Base.fsti(386,4-386,24)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Syntax.Base.binder_attrs_default @u0 @x1) (Prims.list @u0 @x1)))
    :pattern ((Pulse.Syntax.Base.binder_attrs_default @u0 @x1))
    :qid typing_Pulse.Syntax.Base.binder_attrs_default))
  :named typing_Pulse.Syntax.Base.binder_attrs_default))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.mk_binder_ppname; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(394,4-394,20); use=Pulse.Syntax.Base.fsti(394,4-394,20)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Syntax.Base.term) (HasType @x1 Pulse.Syntax.Base.ppname))
     (HasType (Pulse.Syntax.Base.mk_binder_ppname @x0 @x1) Pulse.Syntax.Base.binder))
    :pattern ((Pulse.Syntax.Base.mk_binder_ppname @x0 @x1))
    :qid typing_Pulse.Syntax.Base.mk_binder_ppname))
  :named typing_Pulse.Syntax.Base.mk_binder_ppname))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.mk_binder_with_attrs; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(383,4-383,24); use=Pulse.Syntax.Base.fsti(383,4-383,24)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Syntax.Base.term)
      (HasType @x1 Pulse.Syntax.Base.ppname)
      (HasType @x2 (Prims.list U_zero Pulse.Syntax.Base.term)))
     (HasType (Pulse.Syntax.Base.mk_binder_with_attrs @x0 @x1 @x2) Pulse.Syntax.Base.binder))
    :pattern ((Pulse.Syntax.Base.mk_binder_with_attrs @x0 @x1 @x2))
    :qid typing_Pulse.Syntax.Base.mk_binder_with_attrs))
  :named typing_Pulse.Syntax.Base.mk_binder_with_attrs))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.mk_ppname; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(50,4-50,13); use=Pulse.Syntax.Base.fsti(50,4-50,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Reflection.Typing.pp_name_t) (HasType @x1 Pulse.Syntax.Base.range))
     (HasType (Pulse.Syntax.Base.mk_ppname @x0 @x1) Pulse.Syntax.Base.ppname))
    :pattern ((Pulse.Syntax.Base.mk_ppname @x0 @x1))
    :qid typing_Pulse.Syntax.Base.mk_ppname))
  :named typing_Pulse.Syntax.Base.mk_ppname))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.ppname; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.ppname (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.ppname))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.range; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.range (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.range))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.range_0; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(35,4-35,11); use=Pulse.Syntax.Base.fsti(35,4-35,11)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Syntax.Base.range_0 @u0) Pulse.Syntax.Base.range)
    :pattern ((Pulse.Syntax.Base.range_0 @u0))
    :qid typing_Pulse.Syntax.Base.range_0))
  :named typing_Pulse.Syntax.Base.range_0))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.slprop; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.slprop (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.term; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.term (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.term))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.typ; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.typ (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.typ))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.universe; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.universe (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.universe))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.inspect_term; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(403,8-403,20); use=Pulse.Syntax.Pure.fst(403,8-403,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.term)
     (HasType (Pulse.Syntax.Pure.inspect_term @x0) (Tm_refine_df35b6bfe4d1f2974699760561354591 @x0)))
    :pattern ((Pulse.Syntax.Pure.inspect_term @x0))
    :qid typing_Pulse.Syntax.Pure.inspect_term))
  :named typing_Pulse.Syntax.Pure.inspect_term))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.is_view_of; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(375,4-375,14); use=Pulse.Syntax.Pure.fst(375,4-375,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Syntax.Pure.term_view) (HasType @x1 Pulse.Syntax.Base.term))
     (HasType (Pulse.Syntax.Pure.is_view_of @x0 @x1) Prims.prop))
    :pattern ((Pulse.Syntax.Pure.is_view_of @x0 @x1))
    :qid typing_Pulse.Syntax.Pure.is_view_of))
  :named typing_Pulse.Syntax.Pure.is_view_of))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.mk_squash; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(264,4-264,13); use=Pulse.Syntax.Pure.fst(264,4-264,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.term)
     (HasType (Pulse.Syntax.Pure.mk_squash @x0) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.mk_squash @x0))
    :qid typing_Pulse.Syntax.Pure.mk_squash))
  :named typing_Pulse.Syntax.Pure.mk_squash))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.pack_term_view; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(292,4-292,18); use=Pulse.Syntax.Pure.fst(292,4-292,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Syntax.Pure.term_view) (HasType @x1 Pulse.RuntimeUtils.range))
     (HasType (Pulse.Syntax.Pure.pack_term_view @x0 @x1) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.pack_term_view @x0 @x1))
    :qid typing_Pulse.Syntax.Pure.pack_term_view))
  :named typing_Pulse.Syntax.Pure.pack_term_view))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.pack_term_view_wr; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(342,4-342,21); use=Pulse.Syntax.Pure.fst(342,4-342,21)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Syntax.Pure.term_view) (HasType @x1 Pulse.RuntimeUtils.range))
     (HasType (Pulse.Syntax.Pure.pack_term_view_wr @x0 @x1) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.pack_term_view_wr @x0 @x1))
    :qid typing_Pulse.Syntax.Pure.pack_term_view_wr))
  :named typing_Pulse.Syntax.Pure.pack_term_view_wr))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_emp; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(345,4-345,10); use=Pulse.Syntax.Pure.fst(345,4-345,10)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Syntax.Pure.tm_emp @u0) Pulse.Syntax.Base.term)
    :pattern ((Pulse.Syntax.Pure.tm_emp @u0))
    :qid typing_Pulse.Syntax.Pure.tm_emp))
  :named typing_Pulse.Syntax.Pure.tm_emp))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_emp_inames; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(346,4-346,17); use=Pulse.Syntax.Pure.fst(346,4-346,17)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Syntax.Pure.tm_emp_inames @u0) Pulse.Syntax.Base.term)
    :pattern ((Pulse.Syntax.Pure.tm_emp_inames @u0))
    :qid typing_Pulse.Syntax.Pure.tm_emp_inames))
  :named typing_Pulse.Syntax.Pure.tm_emp_inames))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_exists_sl; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(355,4-355,16); use=Pulse.Syntax.Pure.fst(355,4-355,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Syntax.Base.universe)
      (HasType @x1 Pulse.Syntax.Base.binder)
      (HasType @x2 Pulse.Syntax.Base.slprop))
     (HasType (Pulse.Syntax.Pure.tm_exists_sl @x0 @x1 @x2) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.tm_exists_sl @x0 @x1 @x2))
    :qid typing_Pulse.Syntax.Pure.tm_exists_sl))
  :named typing_Pulse.Syntax.Pure.tm_exists_sl))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_forall_sl; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(358,4-358,16); use=Pulse.Syntax.Pure.fst(358,4-358,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Syntax.Base.universe)
      (HasType @x1 Pulse.Syntax.Base.binder)
      (HasType @x2 Pulse.Syntax.Base.slprop))
     (HasType (Pulse.Syntax.Pure.tm_forall_sl @x0 @x1 @x2) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.tm_forall_sl @x0 @x1 @x2))
    :qid typing_Pulse.Syntax.Pure.tm_forall_sl))
  :named typing_Pulse.Syntax.Pure.tm_forall_sl))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_fvar; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(56,4-56,11); use=Pulse.Syntax.Pure.fst(56,4-56,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.fv)
     (HasType (Pulse.Syntax.Pure.tm_fvar @x0) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.tm_fvar @x0))
    :qid typing_Pulse.Syntax.Pure.tm_fvar))
  :named typing_Pulse.Syntax.Pure.tm_fvar))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_inames; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(344,4-344,13); use=Pulse.Syntax.Pure.fst(344,4-344,13)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Syntax.Pure.tm_inames @u0) Pulse.Syntax.Base.term)
    :pattern ((Pulse.Syntax.Pure.tm_inames @u0))
    :qid typing_Pulse.Syntax.Pure.tm_inames))
  :named typing_Pulse.Syntax.Pure.tm_inames))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_inv; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(362,4-362,10); use=Pulse.Syntax.Pure.fst(362,4-362,10)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Syntax.Base.term) (HasType @x1 Pulse.Syntax.Base.term))
     (HasType (Pulse.Syntax.Pure.tm_inv @x0 @x1) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.tm_inv @x0 @x1))
    :qid typing_Pulse.Syntax.Pure.tm_inv))
  :named typing_Pulse.Syntax.Pure.tm_inv))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_pure; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(348,4-348,11); use=Pulse.Syntax.Pure.fst(348,4-348,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.term)
     (HasType (Pulse.Syntax.Pure.tm_pure @x0) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.tm_pure @x0))
    :qid typing_Pulse.Syntax.Pure.tm_pure))
  :named typing_Pulse.Syntax.Pure.tm_pure))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_pureapp; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(81,4-81,14); use=Pulse.Syntax.Pure.fst(81,4-81,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Syntax.Base.term)
      (HasType @x1 (FStar.Pervasives.Native.option U_zero Pulse.Syntax.Base.qualifier))
      (HasType @x2 Pulse.Syntax.Base.term))
     (HasType (Pulse.Syntax.Pure.tm_pureapp @x0 @x1 @x2) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.tm_pureapp @x0 @x1 @x2))
    :qid typing_Pulse.Syntax.Pure.tm_pureapp))
  :named typing_Pulse.Syntax.Pure.tm_pureapp))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_slprop; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(343,4-343,13); use=Pulse.Syntax.Pure.fst(343,4-343,13)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Syntax.Pure.tm_slprop @u0) Pulse.Syntax.Base.term)
    :pattern ((Pulse.Syntax.Pure.tm_slprop @u0))
    :qid typing_Pulse.Syntax.Pure.tm_slprop))
  :named typing_Pulse.Syntax.Pure.tm_slprop))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_star; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(349,4-349,11); use=Pulse.Syntax.Pure.fst(349,4-349,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Syntax.Base.slprop) (HasType @x1 Pulse.Syntax.Base.slprop))
     (HasType (Pulse.Syntax.Pure.tm_star @x0 @x1) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.tm_star @x0 @x1))
    :qid typing_Pulse.Syntax.Pure.tm_star))
  :named typing_Pulse.Syntax.Pure.tm_star))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_unknown; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(347,4-347,14); use=Pulse.Syntax.Pure.fst(347,4-347,14)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Syntax.Pure.tm_unknown @u0) Pulse.Syntax.Base.term)
    :pattern ((Pulse.Syntax.Pure.tm_unknown @u0))
    :qid typing_Pulse.Syntax.Pure.tm_unknown))
  :named typing_Pulse.Syntax.Pure.tm_unknown))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.tm_with_pure; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(352,4-352,16); use=Pulse.Syntax.Pure.fst(352,4-352,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Syntax.Base.term)
      (HasType @x1 Pulse.Syntax.Base.ppname)
      (HasType @x2 Pulse.Syntax.Base.slprop))
     (HasType (Pulse.Syntax.Pure.tm_with_pure @x0 @x1 @x2) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.tm_with_pure @x0 @x1 @x2))
    :qid typing_Pulse.Syntax.Pure.tm_with_pure))
  :named typing_Pulse.Syntax.Pure.tm_with_pure))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.uu___is_Tm_ExistsSL; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(280,4-280,15); use=Pulse.Syntax.Pure.fst(280,4-280,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Pure.term_view)
     (HasType (Pulse.Syntax.Pure.uu___is_Tm_ExistsSL @x0) Prims.bool))
    :pattern ((Pulse.Syntax.Pure.uu___is_Tm_ExistsSL @x0))
    :qid typing_Pulse.Syntax.Pure.uu___is_Tm_ExistsSL))
  :named typing_Pulse.Syntax.Pure.uu___is_Tm_ExistsSL))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.uu___is_Tm_Pure; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(278,4-278,11); use=Pulse.Syntax.Pure.fst(278,4-278,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Pure.term_view)
     (HasType (Pulse.Syntax.Pure.uu___is_Tm_Pure @x0) Prims.bool))
    :pattern ((Pulse.Syntax.Pure.uu___is_Tm_Pure @x0))
    :qid typing_Pulse.Syntax.Pure.uu___is_Tm_Pure))
  :named typing_Pulse.Syntax.Pure.uu___is_Tm_Pure))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.uu___is_Tm_Star; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(279,4-279,11); use=Pulse.Syntax.Pure.fst(279,4-279,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Pure.term_view)
     (HasType (Pulse.Syntax.Pure.uu___is_Tm_Star @x0) Prims.bool))
    :pattern ((Pulse.Syntax.Pure.uu___is_Tm_Star @x0))
    :qid typing_Pulse.Syntax.Pure.uu___is_Tm_Star))
  :named typing_Pulse.Syntax.Pure.uu___is_Tm_Star))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Pure.wr; Namespace Pulse.Syntax.Pure
(assert
 (! ;; def=Pulse.Syntax.Pure.fst(290,4-290,6); use=Pulse.Syntax.Pure.fst(290,4-290,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Syntax.Base.term) (HasType @x1 Pulse.RuntimeUtils.range))
     (HasType (Pulse.Syntax.Pure.wr @x0 @x1) Pulse.Syntax.Base.term))
    :pattern ((Pulse.Syntax.Pure.wr @x0 @x1))
    :qid typing_Pulse.Syntax.Pure.wr))
  :named typing_Pulse.Syntax.Pure.wr))
; free var typing
;;; Fact-ids: Name Pulse.Typing.Env.env; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.env (Tm_type U_zero)) :named typing_Pulse.Typing.Env.env))
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.C_False@tok FStar.Stubs.Reflection.V2.Data.vconst)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.C_False@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.C_Reify@tok FStar.Stubs.Reflection.V2.Data.vconst)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.C_Reify@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.C_True@tok FStar.Stubs.Reflection.V2.Data.vconst)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.C_True@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.vconst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Unit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Int; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_True; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_False; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_String; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Range; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reify; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Reflect; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Real; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.C_Char; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.C_Unit@tok FStar.Stubs.Reflection.V2.Data.vconst)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.C_Unit@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Q_Equality@tok FStar.Stubs.Reflection.V2.Data.aqualv)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Q_Equality@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok FStar.Stubs.Reflection.V2.Data.aqualv)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.aqualv; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Implicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Explicit; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Equality; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Q_Meta; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok FStar.Stubs.Reflection.V2.Data.aqualv)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Tv_Unknown@tok FStar.Stubs.Reflection.V2.Data.term_view)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Tv_Unknown@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.term_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Var; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_BVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_UInst; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_App; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Abs; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Arrow; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Type; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Refine; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Const; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Uvar; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Let; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Match; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedT; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_AscribedC; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unknown; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Tv_Unsupp; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.Tv_Unsupp@tok FStar.Stubs.Reflection.V2.Data.term_view)
  :named typing_tok_FStar.Stubs.Reflection.V2.Data.Tv_Unsupp@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.Implicit@tok Pulse.Syntax.Base.qualifier)
  :named typing_tok_Pulse.Syntax.Base.Implicit@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Syntax.Base.qualifier; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Implicit; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.TcArg; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Meta; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.TcArg@tok Pulse.Syntax.Base.qualifier)
  :named typing_tok_Pulse.Syntax.Base.TcArg@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (HasType Pulse.Syntax.Pure.Tm_Emp@tok Pulse.Syntax.Pure.term_view)
  :named typing_tok_Pulse.Syntax.Pure.Tm_Emp@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (HasType Pulse.Syntax.Pure.Tm_EmpInames@tok Pulse.Syntax.Pure.term_view)
  :named typing_tok_Pulse.Syntax.Pure.Tm_EmpInames@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (HasType Pulse.Syntax.Pure.Tm_Inames@tok Pulse.Syntax.Pure.term_view)
  :named typing_tok_Pulse.Syntax.Pure.Tm_Inames@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (HasType Pulse.Syntax.Pure.Tm_IsUnreachable@tok Pulse.Syntax.Pure.term_view)
  :named typing_tok_Pulse.Syntax.Pure.Tm_IsUnreachable@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (HasType Pulse.Syntax.Pure.Tm_SLProp@tok Pulse.Syntax.Pure.term_view)
  :named typing_tok_Pulse.Syntax.Pure.Tm_SLProp@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Syntax.Pure.term_view; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Emp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_IsUnreachable; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Pure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Star; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ExistsSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_ForallSL; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_WithPure; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_SLProp; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inv; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Inames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_EmpInames; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_Unknown; Namespace Pulse.Syntax.Pure; Name Pulse.Syntax.Pure.Tm_FStar; Namespace Pulse.Syntax.Pure
(assert
 (! (HasType Pulse.Syntax.Pure.Tm_Unknown@tok Pulse.Syntax.Pure.term_view)
  :named typing_tok_Pulse.Syntax.Pure.Tm_Unknown@tok))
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
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Checker.ImpureSpec.get_rewrites_to_from_post (Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Checker.ImpureSpec.get_rewrites_to_from_post@tok () Term)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: option Stubs.Reflection.Types.term -> prop
(declare-fun Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564 () Term)
; kinding_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564 (Tm_type U_zero))
  :named kinding_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Checker.ImpureSpec.fst(41,71-41,86); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
    :qid Pulse.Checker.ImpureSpec_pre_typing_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
  :named Pulse.Checker.ImpureSpec_pre_typing_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
; interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Checker.ImpureSpec.fst(41,71-41,86); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
     (and
      ;; def=Pulse.Checker.ImpureSpec.fst(41,71-41,86); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term))
         (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Checker.ImpureSpec_interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
    :qid Pulse.Checker.ImpureSpec_interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))
  :named Pulse.Checker.ImpureSpec_interpretation_Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564))














; Encoding query formula : forall (g: Pulse.Typing.Env.env) (xres: Prims.nat) (post: Pulse.Syntax.Base.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term -> Prims.prop)).
;     (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term). p r) ==>
;     (forall (k: (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term -> Prims.prop))
;       .
;         (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;             {:pattern Prims.guard_free (k r)}
;             k r) ==>
;         (forall (k:
;             (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term -> Prims.prop)).
;             (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                 {:pattern Prims.guard_free (k r)}
;                 k r) ==>
;             (Tm_Star? (Pulse.Syntax.Pure.inspect_term post) ==>
;               (forall (x: Pulse.Syntax.Base.slprop)
;                   (x: Pulse.Syntax.Base.slprop)
;                   (k:
;                   (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term -> Prims.prop
;                   )).
;                   (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                       {:pattern Prims.guard_free (k r)}
;                       k r) ==>
;                   Pulse.Syntax.Pure.inspect_term post == Pulse.Syntax.Pure.Tm_Star x x ==>
;                   (forall (k:
;                       (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                           -> Prims.prop)).
;                       (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                           {:pattern Prims.guard_free (k r)}
;                           k r) ==>
;                       (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term)
;                           (k:
;                           (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                               -> Prims.prop)).
;                           (forall (r:
;                               FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                               {:pattern Prims.guard_free (k r)}
;                               k r) ==>
;                           ~(None? r) /\ ~(Some? r) ==> Prims.l_False)))) /\
;             (~(Tm_Star? (Pulse.Syntax.Pure.inspect_term post)) ==>
;               (forall (k:
;                   (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term -> Prims.prop
;                   )).
;                   (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                       {:pattern Prims.guard_free (k r)}
;                       k r) ==>
;                   Tm_Pure? (Pulse.Syntax.Pure.inspect_term post) ==>
;                   (forall (x: Pulse.Syntax.Base.term)
;                       (k:
;                       (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                           -> Prims.prop)).
;                       (forall (r: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                           {:pattern Prims.guard_free (k r)}
;                           k r) ==>
;                       Pulse.Syntax.Pure.inspect_term post == Pulse.Syntax.Pure.Tm_Pure x ==>
;                       (forall (k:
;                           (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                               -> Prims.prop)).
;                           (forall (r:
;                               FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                               {:pattern Prims.guard_free (k r)}
;                               k r) ==>
;                           (~(None? (Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p x)) /\
;                             ~(Some? (Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p x)) ==>
;                             Prims.l_False) /\
;                           (forall (k:
;                               (_: FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                                   -> Prims.prop)).
;                               (forall (r:
;                                   FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term).
;                                   {:pattern Prims.guard_free (k r)}
;                                   k r) ==>
;                               ~(None? (Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p x)) ==>
;                               (forall (x: Pulse.Syntax.Base.term)
;                                   (x: Pulse.Syntax.Base.term)
;                                   (k:
;                                   (
;                                         _:
;                                           FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
; 
;                                       -> Prims.prop)).
;                                   (forall (r:
;                                       FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                                       ).
;                                       {:pattern Prims.guard_free (k r)}
;                                       k r) ==>
;                                   Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p x ==
;                                   FStar.Pervasives.Native.Some (x, x) ==>
;                                   (forall (k:
;                                       (
;                                             _:
;                                               FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
; 
;                                           -> Prims.prop)).
;                                       (forall (r:
;                                           FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                                           ).
;                                           {:pattern Prims.guard_free (k r)}
;                                           k r) ==>
;                                       (forall (k:
;                                           (
;                                                 _:
;                                                   FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
; 
;                                               -> Prims.prop)).
;                                           (forall (r:
;                                               FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                                               ).
;                                               {:pattern Prims.guard_free (k r)}
;                                               k r) ==>
;                                           Tv_Var? (FStar.Stubs.Reflection.V2.Builtins.inspect_ln x) ==>
;                                           (forall (x: FStar.Stubs.Reflection.Types.namedv)
;                                               (k:
;                                               (
;                                                     _:
;                                                       FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
; 
;                                                   -> Prims.prop)).
;                                               (forall (r:
;                                                   FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                                                   ).
;                                                   {:pattern Prims.guard_free (k r)}
;                                                   k r) ==>
;                                               FStar.Stubs.Reflection.V2.Builtins.inspect_ln x ==
;                                               FStar.Stubs.Reflection.V2.Data.Tv_Var x ==>
;                                               (forall (k:
;                                                   (
;                                                         _:
;                                                           FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
; 
;                                                       -> Prims.prop)).
;                                                   (forall (r:
;                                                       FStar.Pervasives.Native.option FStar.Stubs.Reflection.Types.term
;                                                       ).
;                                                       {:pattern Prims.guard_free (k r)}
;                                                       k r) ==>
;                                                   Prims.hasEq Prims.nat))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec get_rewrites_to_from_post’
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
       (HasType @x0 Pulse.Typing.Env.env)
       (HasType @x1 Prims.nat)
       (HasType @x2 Pulse.Syntax.Base.slprop))
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
          (forall ((@x4 Term))
           (! (implies
             (or
              label_1
              (HasType @x4 (FStar.Pervasives.Native.option U_zero FStar.Stubs.Reflection.Types.term)))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
             (forall ((@x5 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                (ApplyTT @x4 @x5))
               :pattern ((ApplyTT @x4 @x5))
               :qid @query.4)))
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                (forall ((@x6 Term))
                 (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                  (Valid
                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                   (ApplyTT @x5 @x6))
                  :pattern ((ApplyTT @x5 @x6))
                  :qid @query.6)))
               ;; def=FStar.Tactics.Effect.fsti(73,16-74,40); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
               (and
                (implies
                 ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                 (BoxBool_proj_0
                  (Pulse.Syntax.Pure.uu___is_Tm_Star (Pulse.Syntax.Pure.inspect_term @x2)))
                 ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 Pulse.Syntax.Base.slprop)
                    ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 Pulse.Syntax.Base.slprop)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                           ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                           (forall ((@x9 Term))
                            (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                             (Valid
                              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                              (ApplyTT @x8 @x9))
                             :pattern ((ApplyTT @x8 @x9))
                             :qid @query.10))
                           ;; def=Pulse.Checker.ImpureSpec.fst(42,8-43,15); use=Pulse.Checker.ImpureSpec.fst(42,8-43,15)
                           (=
                            (Pulse.Syntax.Pure.inspect_term @x2)
                            (Pulse.Syntax.Pure.Tm_Star @x6 @x7)))
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                              ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                              (forall ((@x10 Term))
                               (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                (Valid
                                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                 (ApplyTT @x9 @x10))
                                :pattern ((ApplyTT @x9 @x10))
                                :qid @query.12)))
                             ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Checker.ImpureSpec.fst(44,11-44,36)
                             (forall ((@x10 Term))
                              (! (implies
                                (HasType
                                 @x10
                                 (FStar.Pervasives.Native.option
                                  U_zero
                                  FStar.Stubs.Reflection.Types.term))
                                (forall ((@x11 Term))
                                 (! (implies
                                   (and
                                    (HasType @x11 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                                    ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                    (forall ((@x12 Term))
                                     (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                      (Valid
                                       ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                       (ApplyTT @x11 @x12))
                                      :pattern ((ApplyTT @x11 @x12))
                                      :qid @query.15))
                                    ;; def=Pulse.Checker.ImpureSpec.fst(44,11-44,45); use=Pulse.Checker.ImpureSpec.fst(44,11-44,45)
                                    (not
                                     ;; def=Pulse.Checker.ImpureSpec.fst(44,11-44,45); use=Pulse.Checker.ImpureSpec.fst(44,11-44,45)
                                     (BoxBool_proj_0
                                      (FStar.Pervasives.Native.uu___is_None
                                       U_zero
                                       FStar.Stubs.Reflection.Types.term
                                       @x10)))
                                    ;; def=Pulse.Checker.ImpureSpec.fst(44,11-44,45); use=Pulse.Checker.ImpureSpec.fst(44,11-44,45)
                                    (not
                                     ;; def=Pulse.Checker.ImpureSpec.fst(44,11-44,45); use=Pulse.Checker.ImpureSpec.fst(44,11-44,45)
                                     (BoxBool_proj_0
                                      (FStar.Pervasives.Native.uu___is_Some
                                       U_zero
                                       FStar.Stubs.Reflection.Types.term
                                       @x10))))
                                   label_2)
                                  :qid @query.14)))
                               :qid @query.13)))
                            :qid @query.11)))
                         :qid @query.9)))
                      :qid @query.8)))
                   :qid @query.7)))
                (implies
                 ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                 (not
                  ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                  (BoxBool_proj_0
                   (Pulse.Syntax.Pure.uu___is_Tm_Star (Pulse.Syntax.Pure.inspect_term @x2))))
                 (forall ((@x6 Term))
                  (! (implies
                    (and
                     (HasType @x6 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                     ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                     (forall ((@x7 Term))
                      (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                       (Valid
                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                        (ApplyTT @x6 @x7))
                       :pattern ((ApplyTT @x6 @x7))
                       :qid @query.17))
                     ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                     (BoxBool_proj_0
                      (Pulse.Syntax.Pure.uu___is_Tm_Pure (Pulse.Syntax.Pure.inspect_term @x2))))
                    ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 Pulse.Syntax.Base.term)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                           ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                           (forall ((@x9 Term))
                            (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                             (Valid
                              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                              (ApplyTT @x8 @x9))
                             :pattern ((ApplyTT @x8 @x9))
                             :qid @query.20))
                           ;; def=Pulse.Checker.ImpureSpec.fst(42,8-47,13); use=Pulse.Checker.ImpureSpec.fst(42,8-47,13)
                           (= (Pulse.Syntax.Pure.inspect_term @x2) (Pulse.Syntax.Pure.Tm_Pure @x7)))
                          (forall ((@x9 Term))
                           (! (implies
                             (and
                              (HasType @x9 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                              ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                              (forall ((@x10 Term))
                               (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                (Valid
                                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                 (ApplyTT @x9 @x10))
                                :pattern ((ApplyTT @x9 @x10))
                                :qid @query.22)))
                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                             (and
                              (implies
                               ;; def=Pulse.Checker.ImpureSpec.fst(48,11-48,29); use=Pulse.Checker.ImpureSpec.fst(48,11-48,29)
                               (and
                                ;; def=Pulse.Checker.ImpureSpec.fst(48,11-48,29); use=Pulse.Checker.ImpureSpec.fst(48,11-48,29)
                                (not
                                 ;; def=Pulse.Checker.ImpureSpec.fst(48,11-48,29); use=Pulse.Checker.ImpureSpec.fst(48,11-48,29)
                                 (BoxBool_proj_0
                                  (FStar.Pervasives.Native.uu___is_None
                                   U_zero
                                   (FStar.Pervasives.Native.tuple2
                                    U_zero
                                    U_zero
                                    Pulse.Syntax.Base.term
                                    Pulse.Syntax.Base.term)
                                   (Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p @x7))))
                                ;; def=Pulse.Checker.ImpureSpec.fst(48,11-48,29); use=Pulse.Checker.ImpureSpec.fst(48,11-48,29)
                                (not
                                 ;; def=Pulse.Checker.ImpureSpec.fst(48,11-48,29); use=Pulse.Checker.ImpureSpec.fst(48,11-48,29)
                                 (BoxBool_proj_0
                                  (FStar.Pervasives.Native.uu___is_Some
                                   U_zero
                                   (FStar.Pervasives.Native.tuple2
                                    U_zero
                                    U_zero
                                    Pulse.Syntax.Base.term
                                    Pulse.Syntax.Base.term)
                                   (Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p @x7)))))
                               label_3)
                              (forall ((@x10 Term))
                               (! (implies
                                 (and
                                  (HasType @x10 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                                  ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                  (forall ((@x11 Term))
                                   (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                    (Valid
                                     ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                     (ApplyTT @x10 @x11))
                                    :pattern ((ApplyTT @x10 @x11))
                                    :qid @query.24))
                                  ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                  (not
                                   ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                   (BoxBool_proj_0
                                    (FStar.Pervasives.Native.uu___is_None
                                     U_zero
                                     (FStar.Pervasives.Native.tuple2
                                      U_zero
                                      U_zero
                                      Pulse.Syntax.Base.term
                                      Pulse.Syntax.Base.term)
                                     (Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p @x7)))))
                                 ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (HasType @x11 Pulse.Syntax.Base.term)
                                    ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                    (forall ((@x12 Term))
                                     (! (implies
                                       (HasType @x12 Pulse.Syntax.Base.term)
                                       (forall ((@x13 Term))
                                        (! (implies
                                          (and
                                           (HasType @x13 Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                                           ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                           (forall ((@x14 Term))
                                            (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                             (Valid
                                              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                              (ApplyTT @x13 @x14))
                                             :pattern ((ApplyTT @x13 @x14))
                                             :qid @query.28))
                                           ;; def=Pulse.Checker.ImpureSpec.fst(48,11-50,21); use=Pulse.Checker.ImpureSpec.fst(48,11-50,21)
                                           (=
                                            (Pulse.Checker.Prover.RewritesTo.is_rewrites_to_p @x7)
                                            (FStar.Pervasives.Native.Some
                                             U_zero
                                             (FStar.Pervasives.Native.tuple2
                                              U_zero
                                              U_zero
                                              Pulse.Syntax.Base.term
                                              Pulse.Syntax.Base.term)
                                             (FStar.Pervasives.Native.Mktuple2
                                              U_zero
                                              U_zero
                                              Pulse.Syntax.Base.term
                                              Pulse.Syntax.Base.term
                                              @x11
                                              @x12))))
                                          (forall ((@x14 Term))
                                           (! (implies
                                             (and
                                              (HasType
                                               @x14
                                               Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                                              ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                              (forall ((@x15 Term))
                                               (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                (Valid
                                                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                 (ApplyTT @x14 @x15))
                                                :pattern ((ApplyTT @x14 @x15))
                                                :qid @query.30)))
                                             (forall ((@x15 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x15
                                                  Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                                                 ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                 (forall ((@x16 Term))
                                                  (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                   (Valid
                                                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                    (ApplyTT @x15 @x16))
                                                   :pattern ((ApplyTT @x15 @x16))
                                                   :qid @query.32))
                                                 ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                 (BoxBool_proj_0
                                                  (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_Var
                                                   (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                                                    @x11))))
                                                ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                (forall ((@x16 Term))
                                                 (! (implies
                                                   (HasType @x16 FStar.Stubs.Reflection.Types.namedv)
                                                   (forall ((@x17 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x17
                                                        Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                                                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                       (forall ((@x18 Term))
                                                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                         (Valid
                                                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                          (ApplyTT @x17 @x18))
                                                         :pattern ((ApplyTT @x17 @x18))
                                                         :qid @query.35))
                                                       ;; def=Pulse.Checker.ImpureSpec.fst(51,12-52,18); use=Pulse.Checker.ImpureSpec.fst(51,12-52,18)
                                                       (=
                                                        (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                                                         @x11)
                                                        (FStar.Stubs.Reflection.V2.Data.Tv_Var @x16)))
                                                      (forall ((@x18 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x18
                                                           Tm_arrow_e16d1e3e0806fdde35651c37e4aa3564)
                                                          ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                          (forall ((@x19 Term))
                                                           (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                            (Valid
                                                             ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Checker.ImpureSpec.fst(42,2-61,13)
                                                             (ApplyTT @x18 @x19))
                                                            :pattern ((ApplyTT @x18 @x19))
                                                            :qid @query.37)))
                                                         ;; def=Prims.fst(90,23-90,30); use=Pulse.Checker.ImpureSpec.fst(54,13-54,17)
                                                         (or
                                                          label_4
                                                          ;; def=Prims.fst(90,23-90,30); use=Pulse.Checker.ImpureSpec.fst(54,13-54,17)
                                                          (Valid
                                                           ;; def=Prims.fst(90,23-90,30); use=Pulse.Checker.ImpureSpec.fst(54,13-54,17)
                                                           (Prims.hasEq U_zero Prims.nat))))
                                                        :qid @query.36)))
                                                     :qid @query.34)))
                                                  :qid @query.33)))
                                               :qid @query.31)))
                                            :qid @query.29)))
                                         :qid @query.27)))
                                      :qid @query.26)))
                                   :qid @query.25)))
                                :qid @query.23))))
                            :qid @query.21)))
                         :qid @query.19)))
                      :qid @query.18)))
                   :qid @query.16)))))
              :qid @query.5)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Checker.ImpureSpec.get_rewrites_to_from_post, 1)
; STATUS: unsat
