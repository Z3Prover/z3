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
(declare-fun FStar.Reflection.Typing.pp_name_t () Term)
(declare-fun FStar.Reflection.V2.Collect.collect_app_ln (Term) Term)
(declare-fun FStar.Reflection.V2.Collect.collect_app_ln_ (Term Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Reflection.V2.Collect.collect_app_ln_.fuel_instrumented (Fuel Term Term) Term)
(declare-fun FStar.Reflection.V2.Collect.inspect_ln_unascribe (Term) Term)
; Fuel-instrumented function name
(declare-fun FStar.Reflection.V2.Collect.inspect_ln_unascribe.fuel_instrumented (Fuel Term) Term)
(declare-fun FStar.Sealed.Inhabited.is_sealed (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.seal (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed (Universe Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed_ (Universe Term Term) Term)
(declare-fun FStar.Sealed.seal (Universe Term Term) Term)
(declare-fun FStar.Sealed.sealed (Universe Term) Term)
(declare-fun FStar.Set.mem (Term Term Term) Term)
(declare-fun FStar.Set.set (Term) Term)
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
(declare-fun FStar.Stubs.Reflection.V2.Builtins.inspect_namedv (Term) Term)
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
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view (Term Term Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort (Term) Term)
; Projector
(declare-fun FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq (Term) Term)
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
(declare-fun FStar.Stubs.Reflection.V2.Data.__proj__Mkbinder_view__item__qual (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__a (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.aqualv () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.argv () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.binder_is_simple (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.binder_view () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.branch () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.namedv_view () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.notAscription (Term) Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.pattern () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.ppname_t () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.simple_binder () Term)
; Constructor
(declare-fun FStar.Stubs.Reflection.V2.Data.term_view () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.universes () Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedC (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Tv_AscribedT (Term) Term)
(declare-fun FStar.Stubs.Reflection.V2.Data.uu___is_Tv_FVar (Term) Term)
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
; Constructor
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial () Term)
; Constructor base
(declare-fun FStar.Tactics.V2.Derived.Goal_not_trivial@base () Term)
(declare-fun Non_total_Tm_arrow_0aa324f1db4c35f76a40454090139c29 (Term Term) Term)
(declare-fun Non_total_Tm_arrow_15e2c9ae87c8b5c6934f77f6ee8fc00d (Term) Term)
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
(declare-fun Prims.__proj__Cons__item__hd (Universe Term Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_Equality (Term Term Term) Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.string () Term)
(declare-fun Prims.unit () Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Pulse.Reflection.Util.mk_pulse_lib_core_lid (Term) Term)
(declare-fun Pulse.Reflection.Util.pulse_lib_core (Dummy_sort) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.C_ST (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.C_STAtomic (Term Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.C_STAtomic_@_2 (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.C_STAtomic_@inames (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.C_STAtomic_@obs (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.C_STDiv (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.C_STDiv_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.C_STGhost (Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.C_STGhost_@_1 (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.C_STGhost_@inames (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.C_ST_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.C_Tot (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.C_Tot_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Mkppname0 (Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkppname0_@name (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkppname0_@range (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Mkst_comp (Term Term Term Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkst_comp_@post (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkst_comp_@pre (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkst_comp_@res (Term) Term)
; Projector
(declare-fun Pulse.Syntax.Base.Mkst_comp_@u (Term) Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Neutral () Term)
; data constructor proxy: Pulse.Syntax.Base.Neutral
(declare-fun Pulse.Syntax.Base.Neutral@tok () Term)
; Constructor
(declare-fun Pulse.Syntax.Base.Observable () Term)
; data constructor proxy: Pulse.Syntax.Base.Observable
(declare-fun Pulse.Syntax.Base.Observable@tok () Term)
; Constructor
(declare-fun Pulse.Syntax.Base.comp () Term)
(declare-fun Pulse.Syntax.Base.comp_st () Term)
; Constructor
(declare-fun Pulse.Syntax.Base.observability () Term)
(declare-fun Pulse.Syntax.Base.ppname () Term)
; Constructor
(declare-fun Pulse.Syntax.Base.ppname0 () Term)
(declare-fun Pulse.Syntax.Base.range () Term)
(declare-fun Pulse.Syntax.Base.slprop () Term)
; Constructor
(declare-fun Pulse.Syntax.Base.st_comp () Term)
(declare-fun Pulse.Syntax.Base.stateful_comp (Term) Term)
(declare-fun Pulse.Syntax.Base.term () Term)
(declare-fun Pulse.Syntax.Base.typ () Term)
(declare-fun Pulse.Syntax.Base.universe () Term)
(declare-fun Pulse.Syntax.Base.uu___is_C_Tot (Term) Term)
(declare-fun Pulse.Syntax.Base.var () Term)
; Constructor
(declare-fun Pulse.Typing.Env.BindingGotoLabel (Term) Term)
; Projector
(declare-fun Pulse.Typing.Env.BindingGotoLabel_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Typing.Env.BindingPost (Term) Term)
; Projector
(declare-fun Pulse.Typing.Env.BindingPost_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Typing.Env.BindingVar (Term) Term)
; Projector
(declare-fun Pulse.Typing.Env.BindingVar_@_0 (Term) Term)
; Constructor
(declare-fun Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload (Term Term Term) Term)
; Projector
(declare-fun Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@n (Term) Term)
; Projector
(declare-fun Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@post (Term) Term)
; Projector
(declare-fun Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@x (Term) Term)
; Constructor
(declare-fun Pulse.Typing.Env.Mkbinding__BindingPost__payload (Term) Term)
; Projector
(declare-fun Pulse.Typing.Env.Mkbinding__BindingPost__payload_@post (Term) Term)
; Constructor
(declare-fun Pulse.Typing.Env.Mkvar_binding (Term Term Term) Term)
; Projector
(declare-fun Pulse.Typing.Env.Mkvar_binding_@n (Term) Term)
; Projector
(declare-fun Pulse.Typing.Env.Mkvar_binding_@ty (Term) Term)
; Projector
(declare-fun Pulse.Typing.Env.Mkvar_binding_@x (Term) Term)
; Constructor
(declare-fun Pulse.Typing.Env.binding () Term)
; Constructor
(declare-fun Pulse.Typing.Env.binding__BindingGotoLabel__payload () Term)
; Constructor
(declare-fun Pulse.Typing.Env.binding__BindingPost__payload () Term)
(declare-fun Pulse.Typing.Env.env () Term)
(declare-fun Pulse.Typing.Env.env_bindings () Term)
(declare-fun Pulse.Typing.Env.uu___is_BindingVar (Term) Term)
; Constructor
(declare-fun Pulse.Typing.Env.var_binding () Term)
(declare-fun Pulse.Typing.rewrites_to_p_lid (Dummy_sort) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; l: Prims.list 'a -> acc: Prims.list 'a -> Prims.list 'a
(declare-fun Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 (Universe) Term)
(declare-fun Tm_refine_0eeb5b6339b7f297859793f1f752562c (Term) Term)
(declare-fun Tm_refine_385f59c31213d29cc308b93df5d99dc9 () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_7cd1b0cd31f8b339af03eba3f30a1659 (Term) Term)
(declare-fun Tm_refine_7e75d739e79b03c778243bc861740e44 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_a8284b5e442b1496d78105f043903ddc () Term)
(declare-fun Tm_refine_ce618e257bb72c7bc0890dfed3cccc9e () Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a (Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
(define-fun is-FStar.Stubs.Reflection.V2.Data.Mknamedv_view ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 285)
  (=
   __@x0
   (FStar.Stubs.Reflection.V2.Data.Mknamedv_view
    (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort __@x0)
    (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname __@x0)))))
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
(define-fun is-Pulse.Syntax.Base.C_ST ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 245)
  (= __@x0 (Pulse.Syntax.Base.C_ST (Pulse.Syntax.Base.C_ST_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.C_STAtomic ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 255)
  (=
   __@x0
   (Pulse.Syntax.Base.C_STAtomic
    (Pulse.Syntax.Base.C_STAtomic_@inames __@x0)
    (Pulse.Syntax.Base.C_STAtomic_@obs __@x0)
    (Pulse.Syntax.Base.C_STAtomic_@_2 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.C_STDiv ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 250)
  (= __@x0 (Pulse.Syntax.Base.C_STDiv (Pulse.Syntax.Base.C_STDiv_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.C_STGhost ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 260)
  (=
   __@x0
   (Pulse.Syntax.Base.C_STGhost
    (Pulse.Syntax.Base.C_STGhost_@inames __@x0)
    (Pulse.Syntax.Base.C_STGhost_@_1 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.C_Tot ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 240)
  (= __@x0 (Pulse.Syntax.Base.C_Tot (Pulse.Syntax.Base.C_Tot_@_0 __@x0)))))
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
(define-fun is-Pulse.Syntax.Base.Mkst_comp ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 209)
  (=
   __@x0
   (Pulse.Syntax.Base.Mkst_comp
    (Pulse.Syntax.Base.Mkst_comp_@u __@x0)
    (Pulse.Syntax.Base.Mkst_comp_@res __@x0)
    (Pulse.Syntax.Base.Mkst_comp_@pre __@x0)
    (Pulse.Syntax.Base.Mkst_comp_@post __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.Neutral ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 227) (= __@x0 Pulse.Syntax.Base.Neutral)))
; Discriminator definition
(define-fun is-Pulse.Syntax.Base.Observable ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 229) (= __@x0 Pulse.Syntax.Base.Observable)))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.BindingGotoLabel ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 148)
  (= __@x0 (Pulse.Typing.Env.BindingGotoLabel (Pulse.Typing.Env.BindingGotoLabel_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.BindingPost ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 153)
  (= __@x0 (Pulse.Typing.Env.BindingPost (Pulse.Typing.Env.BindingPost_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.BindingVar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 143)
  (= __@x0 (Pulse.Typing.Env.BindingVar (Pulse.Typing.Env.BindingVar_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 133)
  (=
   __@x0
   (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload
    (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@n __@x0)
    (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@x __@x0)
    (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@post __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.Mkbinding__BindingPost__payload ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 138)
  (=
   __@x0
   (Pulse.Typing.Env.Mkbinding__BindingPost__payload
    (Pulse.Typing.Env.Mkbinding__BindingPost__payload_@post __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.Mkvar_binding ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 107)
  (=
   __@x0
   (Pulse.Typing.Env.Mkvar_binding
    (Pulse.Typing.Env.Mkvar_binding_@n __@x0)
    (Pulse.Typing.Env.Mkvar_binding_@x __@x0)
    (Pulse.Typing.Env.Mkvar_binding_@ty __@x0)))))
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
; Assumption: Pulse.Syntax.Base.observability__uu___haseq
;;; Fact-ids: Name Pulse.Syntax.Base.observability__uu___haseq; Namespace Pulse.Syntax.Base
(assert
 (! (Valid (Prims.hasEq U_zero Pulse.Syntax.Base.observability))
  :named assumption_Pulse.Syntax.Base.observability__uu___haseq))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 285 (Term_constr_id (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (= 279 (Term_constr_id FStar.Stubs.Reflection.V2.Data.namedv_view))
  :named constructor_distinct_FStar.Stubs.Reflection.V2.Data.namedv_view))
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
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(111,4-111,8); use=Pulse.Syntax.Base.fsti(111,4-111,8)
  (forall ((@x0 Term))
   (! (= 245 (Term_constr_id (Pulse.Syntax.Base.C_ST @x0)))
    :pattern ((Pulse.Syntax.Base.C_ST @x0))
    :qid constructor_distinct_Pulse.Syntax.Base.C_ST))
  :named constructor_distinct_Pulse.Syntax.Base.C_ST))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(113,4-113,14); use=Pulse.Syntax.Base.fsti(113,4-113,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 255 (Term_constr_id (Pulse.Syntax.Base.C_STAtomic @x0 @x1 @x2)))
    :pattern ((Pulse.Syntax.Base.C_STAtomic @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Syntax.Base.C_STAtomic))
  :named constructor_distinct_Pulse.Syntax.Base.C_STAtomic))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(112,4-112,11); use=Pulse.Syntax.Base.fsti(112,4-112,11)
  (forall ((@x0 Term))
   (! (= 250 (Term_constr_id (Pulse.Syntax.Base.C_STDiv @x0)))
    :pattern ((Pulse.Syntax.Base.C_STDiv @x0))
    :qid constructor_distinct_Pulse.Syntax.Base.C_STDiv))
  :named constructor_distinct_Pulse.Syntax.Base.C_STDiv))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(114,4-114,13); use=Pulse.Syntax.Base.fsti(114,4-114,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 260 (Term_constr_id (Pulse.Syntax.Base.C_STGhost @x0 @x1)))
    :pattern ((Pulse.Syntax.Base.C_STGhost @x0 @x1))
    :qid constructor_distinct_Pulse.Syntax.Base.C_STGhost))
  :named constructor_distinct_Pulse.Syntax.Base.C_STGhost))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(110,4-110,9); use=Pulse.Syntax.Base.fsti(110,4-110,9)
  (forall ((@x0 Term))
   (! (= 240 (Term_constr_id (Pulse.Syntax.Base.C_Tot @x0)))
    :pattern ((Pulse.Syntax.Base.C_Tot @x0))
    :qid constructor_distinct_Pulse.Syntax.Base.C_Tot))
  :named constructor_distinct_Pulse.Syntax.Base.C_Tot))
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
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(97,5-97,12); use=Pulse.Syntax.Base.fsti(97,5-97,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 209 (Term_constr_id (Pulse.Syntax.Base.Mkst_comp @x0 @x1 @x2 @x3)))
    :pattern ((Pulse.Syntax.Base.Mkst_comp @x0 @x1 @x2 @x3))
    :qid constructor_distinct_Pulse.Syntax.Base.Mkst_comp))
  :named constructor_distinct_Pulse.Syntax.Base.Mkst_comp))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! (= 227 (Term_constr_id Pulse.Syntax.Base.Neutral))
  :named constructor_distinct_Pulse.Syntax.Base.Neutral))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! (= 229 (Term_constr_id Pulse.Syntax.Base.Observable))
  :named constructor_distinct_Pulse.Syntax.Base.Observable))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! (= 234 (Term_constr_id Pulse.Syntax.Base.comp))
  :named constructor_distinct_Pulse.Syntax.Base.comp))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! (= 221 (Term_constr_id Pulse.Syntax.Base.observability))
  :named constructor_distinct_Pulse.Syntax.Base.observability))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! (= 101 (Term_constr_id Pulse.Syntax.Base.ppname0))
  :named constructor_distinct_Pulse.Syntax.Base.ppname0))
; Constructor distinct
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! (= 203 (Term_constr_id Pulse.Syntax.Base.st_comp))
  :named constructor_distinct_Pulse.Syntax.Base.st_comp))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@x0 Term))
   (! (= 148 (Term_constr_id (Pulse.Typing.Env.BindingGotoLabel @x0)))
    :pattern ((Pulse.Typing.Env.BindingGotoLabel @x0))
    :qid constructor_distinct_Pulse.Typing.Env.BindingGotoLabel))
  :named constructor_distinct_Pulse.Typing.Env.BindingGotoLabel))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@x0 Term))
   (! (= 153 (Term_constr_id (Pulse.Typing.Env.BindingPost @x0)))
    :pattern ((Pulse.Typing.Env.BindingPost @x0))
    :qid constructor_distinct_Pulse.Typing.Env.BindingPost))
  :named constructor_distinct_Pulse.Typing.Env.BindingPost))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(33,4-33,14); use=Pulse.Typing.Env.fsti(33,4-33,14)
  (forall ((@x0 Term))
   (! (= 143 (Term_constr_id (Pulse.Typing.Env.BindingVar @x0)))
    :pattern ((Pulse.Typing.Env.BindingVar @x0))
    :qid constructor_distinct_Pulse.Typing.Env.BindingVar))
  :named constructor_distinct_Pulse.Typing.Env.BindingVar))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 133 (Term_constr_id (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x0 @x1 @x2)))
    :pattern ((Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload))
  :named constructor_distinct_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@x0 Term))
   (! (= 138 (Term_constr_id (Pulse.Typing.Env.Mkbinding__BindingPost__payload @x0)))
    :pattern ((Pulse.Typing.Env.Mkbinding__BindingPost__payload @x0))
    :qid constructor_distinct_Pulse.Typing.Env.Mkbinding__BindingPost__payload))
  :named constructor_distinct_Pulse.Typing.Env.Mkbinding__BindingPost__payload))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(30,10-30,21); use=Pulse.Typing.Env.fsti(30,10-30,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 107 (Term_constr_id (Pulse.Typing.Env.Mkvar_binding @x0 @x1 @x2)))
    :pattern ((Pulse.Typing.Env.Mkvar_binding @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Typing.Env.Mkvar_binding))
  :named constructor_distinct_Pulse.Typing.Env.Mkvar_binding))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! (= 127 (Term_constr_id Pulse.Typing.Env.binding))
  :named constructor_distinct_Pulse.Typing.Env.binding))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! (= 117 (Term_constr_id Pulse.Typing.Env.binding__BindingGotoLabel__payload))
  :named constructor_distinct_Pulse.Typing.Env.binding__BindingGotoLabel__payload))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! (= 122 (Term_constr_id Pulse.Typing.Env.binding__BindingPost__payload))
  :named constructor_distinct_Pulse.Typing.Env.binding__BindingPost__payload))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! (= 101 (Term_constr_id Pulse.Typing.Env.var_binding))
  :named constructor_distinct_Pulse.Typing.Env.var_binding))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.namedv_view)
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid data_elim_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
  :named data_elim_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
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
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(111,4-111,8); use=Pulse.Syntax.Base.fsti(111,4-111,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_ST @x1) Pulse.Syntax.Base.comp)
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.st_comp))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_ST @x1) Pulse.Syntax.Base.comp))
    :qid data_elim_Pulse.Syntax.Base.C_ST))
  :named data_elim_Pulse.Syntax.Base.C_ST))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(113,4-113,14); use=Pulse.Syntax.Base.fsti(113,4-113,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STAtomic @x1 @x2 @x3) Pulse.Syntax.Base.comp)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.observability)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.st_comp)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STAtomic @x1 @x2 @x3) Pulse.Syntax.Base.comp))
    :qid data_elim_Pulse.Syntax.Base.C_STAtomic))
  :named data_elim_Pulse.Syntax.Base.C_STAtomic))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(112,4-112,11); use=Pulse.Syntax.Base.fsti(112,4-112,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STDiv @x1) Pulse.Syntax.Base.comp)
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.st_comp))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STDiv @x1) Pulse.Syntax.Base.comp))
    :qid data_elim_Pulse.Syntax.Base.C_STDiv))
  :named data_elim_Pulse.Syntax.Base.C_STDiv))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(114,4-114,13); use=Pulse.Syntax.Base.fsti(114,4-114,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STGhost @x1 @x2) Pulse.Syntax.Base.comp)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.st_comp)))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STGhost @x1 @x2) Pulse.Syntax.Base.comp))
    :qid data_elim_Pulse.Syntax.Base.C_STGhost))
  :named data_elim_Pulse.Syntax.Base.C_STGhost))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(110,4-110,9); use=Pulse.Syntax.Base.fsti(110,4-110,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_Tot @x1) Pulse.Syntax.Base.comp)
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_Tot @x1) Pulse.Syntax.Base.comp))
    :qid data_elim_Pulse.Syntax.Base.C_Tot))
  :named data_elim_Pulse.Syntax.Base.C_Tot))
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
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(97,5-97,12); use=Pulse.Syntax.Base.fsti(97,5-97,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Syntax.Base.Mkst_comp @x1 @x2 @x3 @x4)
      Pulse.Syntax.Base.st_comp)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.universe)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.slprop)
      (HasTypeFuel @u0 @x4 Pulse.Syntax.Base.slprop)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Syntax.Base.Mkst_comp @x1 @x2 @x3 @x4)
       Pulse.Syntax.Base.st_comp))
    :qid data_elim_Pulse.Syntax.Base.Mkst_comp))
  :named data_elim_Pulse.Syntax.Base.Mkst_comp))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingGotoLabel @x1) Pulse.Typing.Env.binding)
     (HasTypeFuel @u0 @x1 Pulse.Typing.Env.binding__BindingGotoLabel__payload))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingGotoLabel @x1) Pulse.Typing.Env.binding))
    :qid data_elim_Pulse.Typing.Env.BindingGotoLabel))
  :named data_elim_Pulse.Typing.Env.BindingGotoLabel))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingPost @x1) Pulse.Typing.Env.binding)
     (HasTypeFuel @u0 @x1 Pulse.Typing.Env.binding__BindingPost__payload))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingPost @x1) Pulse.Typing.Env.binding))
    :qid data_elim_Pulse.Typing.Env.BindingPost))
  :named data_elim_Pulse.Typing.Env.BindingPost))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(33,4-33,14); use=Pulse.Typing.Env.fsti(33,4-33,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingVar @x1) Pulse.Typing.Env.binding)
     (HasTypeFuel @u0 @x1 Pulse.Typing.Env.var_binding))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingVar @x1) Pulse.Typing.Env.binding))
    :qid data_elim_Pulse.Typing.Env.BindingVar))
  :named data_elim_Pulse.Typing.Env.BindingVar))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x1 @x2 @x3)
      Pulse.Typing.Env.binding__BindingGotoLabel__payload)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.var)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.comp_st)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x1 @x2 @x3)
       Pulse.Typing.Env.binding__BindingGotoLabel__payload))
    :qid data_elim_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload))
  :named data_elim_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Typing.Env.Mkbinding__BindingPost__payload @x1)
      Pulse.Typing.Env.binding__BindingPost__payload)
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Typing.Env.Mkbinding__BindingPost__payload @x1)
       Pulse.Typing.Env.binding__BindingPost__payload))
    :qid data_elim_Pulse.Typing.Env.Mkbinding__BindingPost__payload))
  :named data_elim_Pulse.Typing.Env.Mkbinding__BindingPost__payload))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(30,10-30,21); use=Pulse.Typing.Env.fsti(30,10-30,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Typing.Env.Mkvar_binding @x1 @x2 @x3)
      Pulse.Typing.Env.var_binding)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.var)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.typ)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Typing.Env.Mkvar_binding @x1 @x2 @x3)
       Pulse.Typing.Env.var_binding))
    :qid data_elim_Pulse.Typing.Env.Mkvar_binding))
  :named data_elim_Pulse.Typing.Env.Mkvar_binding))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.nat)
      (HasTypeFuel @u0 @x2 (FStar.Sealed.sealed U_zero FStar.Stubs.Reflection.Types.typ))
      (HasTypeFuel @u0 @x3 FStar.Stubs.Reflection.V2.Data.ppname_t))
     (HasTypeFuel
      @u0
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.namedv_view))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mknamedv_view@tok))
  :named data_typing_intro_FStar.Stubs.Reflection.V2.Data.Mknamedv_view@tok))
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
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(111,4-111,8); use=Pulse.Syntax.Base.fsti(111,4-111,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.st_comp)
     (HasTypeFuel @u0 (Pulse.Syntax.Base.C_ST @x1) Pulse.Syntax.Base.comp))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.C_ST @x1) Pulse.Syntax.Base.comp))
    :qid data_typing_intro_Pulse.Syntax.Base.C_ST@tok))
  :named data_typing_intro_Pulse.Syntax.Base.C_ST@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(113,4-113,14); use=Pulse.Syntax.Base.fsti(113,4-113,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.observability)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.st_comp))
     (HasTypeFuel @u0 (Pulse.Syntax.Base.C_STAtomic @x1 @x2 @x3) Pulse.Syntax.Base.comp))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.C_STAtomic @x1 @x2 @x3) Pulse.Syntax.Base.comp))
    :qid data_typing_intro_Pulse.Syntax.Base.C_STAtomic@tok))
  :named data_typing_intro_Pulse.Syntax.Base.C_STAtomic@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(112,4-112,11); use=Pulse.Syntax.Base.fsti(112,4-112,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.st_comp)
     (HasTypeFuel @u0 (Pulse.Syntax.Base.C_STDiv @x1) Pulse.Syntax.Base.comp))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.C_STDiv @x1) Pulse.Syntax.Base.comp))
    :qid data_typing_intro_Pulse.Syntax.Base.C_STDiv@tok))
  :named data_typing_intro_Pulse.Syntax.Base.C_STDiv@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(114,4-114,13); use=Pulse.Syntax.Base.fsti(114,4-114,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.st_comp))
     (HasTypeFuel @u0 (Pulse.Syntax.Base.C_STGhost @x1 @x2) Pulse.Syntax.Base.comp))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.C_STGhost @x1 @x2) Pulse.Syntax.Base.comp))
    :qid data_typing_intro_Pulse.Syntax.Base.C_STGhost@tok))
  :named data_typing_intro_Pulse.Syntax.Base.C_STGhost@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(110,4-110,9); use=Pulse.Syntax.Base.fsti(110,4-110,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
     (HasTypeFuel @u0 (Pulse.Syntax.Base.C_Tot @x1) Pulse.Syntax.Base.comp))
    :pattern ((HasTypeFuel @u0 (Pulse.Syntax.Base.C_Tot @x1) Pulse.Syntax.Base.comp))
    :qid data_typing_intro_Pulse.Syntax.Base.C_Tot@tok))
  :named data_typing_intro_Pulse.Syntax.Base.C_Tot@tok))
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
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(97,5-97,12); use=Pulse.Syntax.Base.fsti(97,5-97,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.universe)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.term)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.slprop)
      (HasTypeFuel @u0 @x4 Pulse.Syntax.Base.slprop))
     (HasTypeFuel @u0 (Pulse.Syntax.Base.Mkst_comp @x1 @x2 @x3 @x4) Pulse.Syntax.Base.st_comp))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Syntax.Base.Mkst_comp @x1 @x2 @x3 @x4) Pulse.Syntax.Base.st_comp))
    :qid data_typing_intro_Pulse.Syntax.Base.Mkst_comp@tok))
  :named data_typing_intro_Pulse.Syntax.Base.Mkst_comp@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(105,4-105,11); use=Pulse.Syntax.Base.fsti(105,4-105,11)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Syntax.Base.Neutral Pulse.Syntax.Base.observability)
    :pattern ((HasTypeFuel @u0 Pulse.Syntax.Base.Neutral Pulse.Syntax.Base.observability))
    :qid data_typing_intro_Pulse.Syntax.Base.Neutral@tok))
  :named data_typing_intro_Pulse.Syntax.Base.Neutral@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(106,4-106,14); use=Pulse.Syntax.Base.fsti(106,4-106,14)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 Pulse.Syntax.Base.Observable Pulse.Syntax.Base.observability)
    :pattern ((HasTypeFuel @u0 Pulse.Syntax.Base.Observable Pulse.Syntax.Base.observability))
    :qid data_typing_intro_Pulse.Syntax.Base.Observable@tok))
  :named data_typing_intro_Pulse.Syntax.Base.Observable@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Typing.Env.binding__BindingGotoLabel__payload)
     (HasTypeFuel @u0 (Pulse.Typing.Env.BindingGotoLabel @x1) Pulse.Typing.Env.binding))
    :pattern ((HasTypeFuel @u0 (Pulse.Typing.Env.BindingGotoLabel @x1) Pulse.Typing.Env.binding))
    :qid data_typing_intro_Pulse.Typing.Env.BindingGotoLabel@tok))
  :named data_typing_intro_Pulse.Typing.Env.BindingGotoLabel@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Typing.Env.binding__BindingPost__payload)
     (HasTypeFuel @u0 (Pulse.Typing.Env.BindingPost @x1) Pulse.Typing.Env.binding))
    :pattern ((HasTypeFuel @u0 (Pulse.Typing.Env.BindingPost @x1) Pulse.Typing.Env.binding))
    :qid data_typing_intro_Pulse.Typing.Env.BindingPost@tok))
  :named data_typing_intro_Pulse.Typing.Env.BindingPost@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(33,4-33,14); use=Pulse.Typing.Env.fsti(33,4-33,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Typing.Env.var_binding)
     (HasTypeFuel @u0 (Pulse.Typing.Env.BindingVar @x1) Pulse.Typing.Env.binding))
    :pattern ((HasTypeFuel @u0 (Pulse.Typing.Env.BindingVar @x1) Pulse.Typing.Env.binding))
    :qid data_typing_intro_Pulse.Typing.Env.BindingVar@tok))
  :named data_typing_intro_Pulse.Typing.Env.BindingVar@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.var)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.comp_st))
     (HasTypeFuel
      @u0
      (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x1 @x2 @x3)
      Pulse.Typing.Env.binding__BindingGotoLabel__payload))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x1 @x2 @x3)
       Pulse.Typing.Env.binding__BindingGotoLabel__payload))
    :qid data_typing_intro_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload@tok))
  :named data_typing_intro_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.term)
     (HasTypeFuel
      @u0
      (Pulse.Typing.Env.Mkbinding__BindingPost__payload @x1)
      Pulse.Typing.Env.binding__BindingPost__payload))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Typing.Env.Mkbinding__BindingPost__payload @x1)
       Pulse.Typing.Env.binding__BindingPost__payload))
    :qid data_typing_intro_Pulse.Typing.Env.Mkbinding__BindingPost__payload@tok))
  :named data_typing_intro_Pulse.Typing.Env.Mkbinding__BindingPost__payload@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(30,10-30,21); use=Pulse.Typing.Env.fsti(30,10-30,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.ppname)
      (HasTypeFuel @u0 @x2 Pulse.Syntax.Base.var)
      (HasTypeFuel @u0 @x3 Pulse.Syntax.Base.typ))
     (HasTypeFuel @u0 (Pulse.Typing.Env.Mkvar_binding @x1 @x2 @x3) Pulse.Typing.Env.var_binding))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Typing.Env.Mkvar_binding @x1 @x2 @x3) Pulse.Typing.Env.var_binding))
    :qid data_typing_intro_Pulse.Typing.Env.Mkvar_binding@tok))
  :named data_typing_intro_Pulse.Typing.Env.Mkvar_binding@tok))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10); use=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Tv_App @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_App))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_App))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11); use=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_FVar @x0)
     (BoxBool (is-FStar.Stubs.Reflection.V2.Data.Tv_FVar @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_FVar @x0))
    :qid disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_FVar))
  :named disc_equation_FStar.Stubs.Reflection.V2.Data.Tv_FVar))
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
;;; Fact-ids: Name Prims.uu___is_Nil; Namespace Prims
(assert
 (! ;; def=Prims.fst(577,4-577,7); use=Prims.fst(577,4-577,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.uu___is_Nil @u0 @x1 @x2) (BoxBool (is-Prims.Nil @x2)))
    :pattern ((Prims.uu___is_Nil @u0 @x1 @x2))
    :qid disc_equation_Prims.Nil))
  :named disc_equation_Prims.Nil))
; Discriminator equation
;;; Fact-ids: Name Pulse.Syntax.Base.uu___is_C_Tot; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(110,4-110,9); use=Pulse.Syntax.Base.fsti(110,4-110,9)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Base.uu___is_C_Tot @x0) (BoxBool (is-Pulse.Syntax.Base.C_Tot @x0)))
    :pattern ((Pulse.Syntax.Base.uu___is_C_Tot @x0))
    :qid disc_equation_Pulse.Syntax.Base.C_Tot))
  :named disc_equation_Pulse.Syntax.Base.C_Tot))
; Discriminator equation
;;; Fact-ids: Name Pulse.Typing.Env.uu___is_BindingVar; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(33,4-33,14); use=Pulse.Typing.Env.fsti(33,4-33,14)
  (forall ((@x0 Term))
   (! (= (Pulse.Typing.Env.uu___is_BindingVar @x0) (BoxBool (is-Pulse.Typing.Env.BindingVar @x0)))
    :pattern ((Pulse.Typing.Env.uu___is_BindingVar @x0))
    :qid disc_equation_Pulse.Typing.Env.BindingVar))
  :named disc_equation_Pulse.Typing.Env.BindingVar))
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
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.Neutral@tok Pulse.Syntax.Base.Neutral)
  :named equality_tok_Pulse.Syntax.Base.Neutral@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.Observable@tok Pulse.Syntax.Base.Observable)
  :named equality_tok_Pulse.Syntax.Base.Observable@tok))
; Equation for FStar.List.Tot.Base.op_At
;;; Fact-ids: Name FStar.List.Tot.Base.op_At; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(124,4-124,9); use=FStar.List.Tot.Base.fst(124,4-124,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3) (FStar.List.Tot.Base.append @u0 @x1 @x2 @x3))
    :pattern ((FStar.List.Tot.Base.op_At @u0 @x1 @x2 @x3))
    :qid equation_FStar.List.Tot.Base.op_At))
  :named equation_FStar.List.Tot.Base.op_At))
; Equation for FStar.Reflection.Typing.pp_name_t
;;; Fact-ids: Name FStar.Reflection.Typing.pp_name_t; Namespace FStar.Reflection.Typing
(assert
 (! (=
   FStar.Reflection.Typing.pp_name_t
   (FStar.Sealed.Inhabited.sealed U_zero Prims.string (BoxString (FString_const 0))))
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
   (FStar.Sealed.Inhabited.sealed U_zero Prims.string (BoxString (FString_const 1))))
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
      (BoxString (FString_const 2))
      (Prims.Cons
       U_zero
       Prims.string
       (BoxString (FString_const 3))
       (Prims.Cons U_zero Prims.string (BoxString (FString_const 4)) (Prims.Nil U_zero Prims.string)))))
    :pattern
     (;; def=Pulse.Reflection.Util.fst(31,4-31,18); use=Pulse.Reflection.Util.fst(31,4-31,18)
      (Pulse.Reflection.Util.pulse_lib_core @u0))
    :qid equation_Pulse.Reflection.Util.pulse_lib_core))
  :named equation_Pulse.Reflection.Util.pulse_lib_core))
; Equation for Pulse.Syntax.Base.comp_st
;;; Fact-ids: Name Pulse.Syntax.Base.comp_st; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.comp_st Tm_refine_385f59c31213d29cc308b93df5d99dc9)
  :named equation_Pulse.Syntax.Base.comp_st))
; Equation for Pulse.Syntax.Base.ppname
;;; Fact-ids: Name Pulse.Syntax.Base.ppname; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.ppname Pulse.Syntax.Base.ppname0) :named equation_Pulse.Syntax.Base.ppname))
; Equation for Pulse.Syntax.Base.range
;;; Fact-ids: Name Pulse.Syntax.Base.range; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.range (FStar.Sealed.sealed U_zero (FStar.Range.range Dummy_value)))
  :named equation_Pulse.Syntax.Base.range))
; Equation for Pulse.Syntax.Base.slprop
;;; Fact-ids: Name Pulse.Syntax.Base.slprop; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.slprop Pulse.Syntax.Base.term) :named equation_Pulse.Syntax.Base.slprop))
; Equation for Pulse.Syntax.Base.stateful_comp
;;; Fact-ids: Name Pulse.Syntax.Base.stateful_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(120,4-120,17); use=Pulse.Syntax.Base.fsti(120,4-120,17)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Syntax.Base.stateful_comp @x0)
     (Prims.op_Negation (Pulse.Syntax.Base.uu___is_C_Tot @x0)))
    :pattern ((Pulse.Syntax.Base.stateful_comp @x0))
    :qid equation_Pulse.Syntax.Base.stateful_comp))
  :named equation_Pulse.Syntax.Base.stateful_comp))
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
; Equation for Pulse.Syntax.Base.var
;;; Fact-ids: Name Pulse.Syntax.Base.var; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.var Prims.nat) :named equation_Pulse.Syntax.Base.var))
; Equation for Pulse.Typing.Env.env_bindings
;;; Fact-ids: Name Pulse.Typing.Env.env_bindings; Namespace Pulse.Typing.Env
(assert
 (! (= Pulse.Typing.Env.env_bindings (Prims.list U_zero Pulse.Typing.Env.binding))
  :named equation_Pulse.Typing.Env.env_bindings))
; Equation for Pulse.Typing.rewrites_to_p_lid
;;; Fact-ids: Name Pulse.Typing.rewrites_to_p_lid; Namespace Pulse.Typing
(assert
 (! ;; def=Pulse.Typing.fst(82,4-82,21); use=Pulse.Typing.fst(82,4-82,21)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Typing.fst(82,4-82,21); use=Pulse.Typing.fst(82,4-82,21)
     (Pulse.Typing.rewrites_to_p_lid @u0)
     (Pulse.Reflection.Util.mk_pulse_lib_core_lid (BoxString (FString_const 5))))
    :pattern
     (;; def=Pulse.Typing.fst(82,4-82,21); use=Pulse.Typing.fst(82,4-82,21)
      (Pulse.Typing.rewrites_to_p_lid @u0))
    :qid equation_Pulse.Typing.rewrites_to_p_lid))
  :named equation_Pulse.Typing.rewrites_to_p_lid))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.namedv_view)
     (is-FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.namedv_view))
  :named fuel_guarded_inversion_FStar.Stubs.Reflection.V2.Data.namedv_view))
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
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(109,5-109,9); use=Pulse.Syntax.Base.fsti(109,5-109,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Syntax.Base.comp)
     (or
      (is-Pulse.Syntax.Base.C_Tot @x1)
      (is-Pulse.Syntax.Base.C_ST @x1)
      (is-Pulse.Syntax.Base.C_STDiv @x1)
      (is-Pulse.Syntax.Base.C_STAtomic @x1)
      (is-Pulse.Syntax.Base.C_STGhost @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Syntax.Base.comp))
    :qid fuel_guarded_inversion_Pulse.Syntax.Base.comp))
  :named fuel_guarded_inversion_Pulse.Syntax.Base.comp))
; inversion axiom
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(104,5-104,18); use=Pulse.Syntax.Base.fsti(104,5-104,18)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Syntax.Base.observability)
     (or (is-Pulse.Syntax.Base.Neutral @x1) (is-Pulse.Syntax.Base.Observable @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Syntax.Base.observability))
    :qid fuel_guarded_inversion_Pulse.Syntax.Base.observability))
  :named fuel_guarded_inversion_Pulse.Syntax.Base.observability))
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
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(97,5-97,12); use=Pulse.Syntax.Base.fsti(97,5-97,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.st_comp) (is-Pulse.Syntax.Base.Mkst_comp @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Syntax.Base.st_comp))
    :qid fuel_guarded_inversion_Pulse.Syntax.Base.st_comp))
  :named fuel_guarded_inversion_Pulse.Syntax.Base.st_comp))
; inversion axiom
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(32,10-32,17); use=Pulse.Typing.Env.fsti(32,10-32,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 Pulse.Typing.Env.binding)
     (or
      (is-Pulse.Typing.Env.BindingVar @x1)
      (is-Pulse.Typing.Env.BindingGotoLabel @x1)
      (is-Pulse.Typing.Env.BindingPost @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 Pulse.Typing.Env.binding))
    :qid fuel_guarded_inversion_Pulse.Typing.Env.binding))
  :named fuel_guarded_inversion_Pulse.Typing.Env.binding))
; inversion axiom
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Typing.Env.binding__BindingGotoLabel__payload)
     (is-Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Typing.Env.binding__BindingGotoLabel__payload))
    :qid fuel_guarded_inversion_Pulse.Typing.Env.binding__BindingGotoLabel__payload))
  :named fuel_guarded_inversion_Pulse.Typing.Env.binding__BindingGotoLabel__payload))
; inversion axiom
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Typing.Env.binding__BindingPost__payload)
     (is-Pulse.Typing.Env.Mkbinding__BindingPost__payload @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Typing.Env.binding__BindingPost__payload))
    :qid fuel_guarded_inversion_Pulse.Typing.Env.binding__BindingPost__payload))
  :named fuel_guarded_inversion_Pulse.Typing.Env.binding__BindingPost__payload))
; inversion axiom
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(30,10-30,21); use=Pulse.Typing.Env.fsti(30,10-30,21)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Pulse.Typing.Env.var_binding)
     (is-Pulse.Typing.Env.Mkvar_binding @x1))
    :pattern ((HasTypeFuel @u0 @x1 Pulse.Typing.Env.var_binding))
    :qid fuel_guarded_inversion_Pulse.Typing.Env.var_binding))
  :named fuel_guarded_inversion_Pulse.Typing.Env.var_binding))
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
;;; Fact-ids: Name Pulse.Syntax.Base.comp_st; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.comp_st (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.comp_st))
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
;;; Fact-ids: Name Pulse.Syntax.Base.var; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.var (Tm_type U_zero))
  :named function_token_typing_Pulse.Syntax.Base.var))
; function token typing
;;; Fact-ids: Name Pulse.Typing.Env.env; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.env (Tm_type U_zero))
  :named function_token_typing_Pulse.Typing.Env.env))
; function token typing
;;; Fact-ids: Name Pulse.Typing.Env.env_bindings; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.env_bindings (Tm_type U_zero))
  :named function_token_typing_Pulse.Typing.Env.env_bindings))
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
; haseq for Tm_refine_385f59c31213d29cc308b93df5d99dc9
;;; Fact-ids: Name Pulse.Syntax.Base.comp_st; Namespace Pulse.Syntax.Base
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_385f59c31213d29cc308b93df5d99dc9))
   (Valid (Prims.hasEq U_zero Pulse.Syntax.Base.comp)))
  :named haseqTm_refine_385f59c31213d29cc308b93df5d99dc9))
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
; haseq for Tm_refine_ce618e257bb72c7bc0890dfed3cccc9e
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__hd; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_ce618e257bb72c7bc0890dfed3cccc9e))
   (Valid (Prims.hasEq U_zero FStar.Stubs.Reflection.V2.Data.term_view)))
  :named haseqTm_refine_ce618e257bb72c7bc0890dfed3cccc9e))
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
; haseq for Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_namedv; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(61,33-61,57); use=FStar.Stubs.Reflection.V2.Builtins.fsti(61,33-61,57)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a @x0)))
     (Valid (Prims.hasEq U_zero FStar.Stubs.Reflection.V2.Data.namedv_view)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a @x0))))
    :qid haseqTm_refine_e4b0dea445436ebe9a1ae62a48e7a26a))
  :named haseqTm_refine_e4b0dea445436ebe9a1ae62a48e7a26a))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType FStar.Stubs.Reflection.V2.Data.namedv_view (Tm_type U_zero))
  :named kinding_FStar.Stubs.Reflection.V2.Data.namedv_view@tok))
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
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.comp (Tm_type U_zero)) :named kinding_Pulse.Syntax.Base.comp@tok))
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.observability (Tm_type U_zero))
  :named kinding_Pulse.Syntax.Base.observability@tok))
;;; Fact-ids: Name Pulse.Syntax.Base.ppname0; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkppname0; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.ppname0 (Tm_type U_zero))
  :named kinding_Pulse.Syntax.Base.ppname0@tok))
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.st_comp (Tm_type U_zero))
  :named kinding_Pulse.Syntax.Base.st_comp@tok))
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.binding (Tm_type U_zero)) :named kinding_Pulse.Typing.Env.binding@tok))
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.binding__BindingGotoLabel__payload (Tm_type U_zero))
  :named kinding_Pulse.Typing.Env.binding__BindingGotoLabel__payload@tok))
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.binding__BindingPost__payload (Tm_type U_zero))
  :named kinding_Pulse.Typing.Env.binding__BindingPost__payload@tok))
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.var_binding (Tm_type U_zero))
  :named kinding_Pulse.Typing.Env.var_binding@tok))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17
;;; Fact-ids: Name FStar.List.Tot.Base.rev_acc; Namespace FStar.List.Tot.Base
(assert
 (! ;; def=FStar.List.Tot.Base.fst(107,13-107,48); use=FStar.List.Tot.Base.fst(108,8-108,15)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
  :named kinding_Tm_arrow_f008491dd128d51e4f4b5d8b7adfbe17))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__a; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,27-146,28); use=FStar.Stubs.Reflection.V2.Data.fsti(146,27-146,28)
  (forall ((@x0 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__a @x0)
     (FStar.Stubs.Reflection.V2.Data.Tv_App_@a @x0))
    :pattern ((FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__a @x0))
    :qid proj_equation_FStar.Stubs.Reflection.V2.Data.Tv_App_@a))
  :named proj_equation_FStar.Stubs.Reflection.V2.Data.Tv_App_@a))
; Projector equation
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,11-578,13); use=Prims.fst(578,11-578,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (Prims.__proj__Cons__item__hd @u0 @x1 @x2) (Prims.Cons_@hd @x2))
    :pattern ((Prims.__proj__Cons__item__hd @u0 @x1 @x2))
    :qid proj_equation_Prims.Cons_@hd))
  :named proj_equation_Prims.Cons_@hd))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
     @x2)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@ppname))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
     @x1)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@sort))
; Projection inverse
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
     @x0)
    :pattern ((FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x0 @x1 @x2))
    :qid projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq))
  :named projection_inverse_FStar.Stubs.Reflection.V2.Data.Mknamedv_view_@uniq))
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
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(113,4-113,14); use=Pulse.Syntax.Base.fsti(113,4-113,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Base.C_STAtomic_@_2 (Pulse.Syntax.Base.C_STAtomic @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Syntax.Base.C_STAtomic @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Base.C_STAtomic_@_2))
  :named projection_inverse_Pulse.Syntax.Base.C_STAtomic_@_2))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(113,4-113,14); use=Pulse.Syntax.Base.fsti(113,4-113,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Base.C_STAtomic_@inames (Pulse.Syntax.Base.C_STAtomic @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Syntax.Base.C_STAtomic @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Base.C_STAtomic_@inames))
  :named projection_inverse_Pulse.Syntax.Base.C_STAtomic_@inames))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(113,4-113,14); use=Pulse.Syntax.Base.fsti(113,4-113,14)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Syntax.Base.C_STAtomic_@obs (Pulse.Syntax.Base.C_STAtomic @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Syntax.Base.C_STAtomic @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Syntax.Base.C_STAtomic_@obs))
  :named projection_inverse_Pulse.Syntax.Base.C_STAtomic_@obs))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(112,4-112,11); use=Pulse.Syntax.Base.fsti(112,4-112,11)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Base.C_STDiv_@_0 (Pulse.Syntax.Base.C_STDiv @x0)) @x0)
    :pattern ((Pulse.Syntax.Base.C_STDiv @x0))
    :qid projection_inverse_Pulse.Syntax.Base.C_STDiv_@_0))
  :named projection_inverse_Pulse.Syntax.Base.C_STDiv_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(114,4-114,13); use=Pulse.Syntax.Base.fsti(114,4-114,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Base.C_STGhost_@_1 (Pulse.Syntax.Base.C_STGhost @x0 @x1)) @x1)
    :pattern ((Pulse.Syntax.Base.C_STGhost @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Base.C_STGhost_@_1))
  :named projection_inverse_Pulse.Syntax.Base.C_STGhost_@_1))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(114,4-114,13); use=Pulse.Syntax.Base.fsti(114,4-114,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Syntax.Base.C_STGhost_@inames (Pulse.Syntax.Base.C_STGhost @x0 @x1)) @x0)
    :pattern ((Pulse.Syntax.Base.C_STGhost @x0 @x1))
    :qid projection_inverse_Pulse.Syntax.Base.C_STGhost_@inames))
  :named projection_inverse_Pulse.Syntax.Base.C_STGhost_@inames))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(111,4-111,8); use=Pulse.Syntax.Base.fsti(111,4-111,8)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Base.C_ST_@_0 (Pulse.Syntax.Base.C_ST @x0)) @x0)
    :pattern ((Pulse.Syntax.Base.C_ST @x0))
    :qid projection_inverse_Pulse.Syntax.Base.C_ST_@_0))
  :named projection_inverse_Pulse.Syntax.Base.C_ST_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(110,4-110,9); use=Pulse.Syntax.Base.fsti(110,4-110,9)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Base.C_Tot_@_0 (Pulse.Syntax.Base.C_Tot @x0)) @x0)
    :pattern ((Pulse.Syntax.Base.C_Tot @x0))
    :qid projection_inverse_Pulse.Syntax.Base.C_Tot_@_0))
  :named projection_inverse_Pulse.Syntax.Base.C_Tot_@_0))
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
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(97,5-97,12); use=Pulse.Syntax.Base.fsti(97,5-97,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Syntax.Base.Mkst_comp_@post (Pulse.Syntax.Base.Mkst_comp @x0 @x1 @x2 @x3)) @x3)
    :pattern ((Pulse.Syntax.Base.Mkst_comp @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Syntax.Base.Mkst_comp_@post))
  :named projection_inverse_Pulse.Syntax.Base.Mkst_comp_@post))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(97,5-97,12); use=Pulse.Syntax.Base.fsti(97,5-97,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Syntax.Base.Mkst_comp_@pre (Pulse.Syntax.Base.Mkst_comp @x0 @x1 @x2 @x3)) @x2)
    :pattern ((Pulse.Syntax.Base.Mkst_comp @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Syntax.Base.Mkst_comp_@pre))
  :named projection_inverse_Pulse.Syntax.Base.Mkst_comp_@pre))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(97,5-97,12); use=Pulse.Syntax.Base.fsti(97,5-97,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Syntax.Base.Mkst_comp_@res (Pulse.Syntax.Base.Mkst_comp @x0 @x1 @x2 @x3)) @x1)
    :pattern ((Pulse.Syntax.Base.Mkst_comp @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Syntax.Base.Mkst_comp_@res))
  :named projection_inverse_Pulse.Syntax.Base.Mkst_comp_@res))
; Projection inverse
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(97,5-97,12); use=Pulse.Syntax.Base.fsti(97,5-97,12)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (Pulse.Syntax.Base.Mkst_comp_@u (Pulse.Syntax.Base.Mkst_comp @x0 @x1 @x2 @x3)) @x0)
    :pattern ((Pulse.Syntax.Base.Mkst_comp @x0 @x1 @x2 @x3))
    :qid projection_inverse_Pulse.Syntax.Base.Mkst_comp_@u))
  :named projection_inverse_Pulse.Syntax.Base.Mkst_comp_@u))
; Projection inverse
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@x0 Term))
   (! (= (Pulse.Typing.Env.BindingGotoLabel_@_0 (Pulse.Typing.Env.BindingGotoLabel @x0)) @x0)
    :pattern ((Pulse.Typing.Env.BindingGotoLabel @x0))
    :qid projection_inverse_Pulse.Typing.Env.BindingGotoLabel_@_0))
  :named projection_inverse_Pulse.Typing.Env.BindingGotoLabel_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@x0 Term))
   (! (= (Pulse.Typing.Env.BindingPost_@_0 (Pulse.Typing.Env.BindingPost @x0)) @x0)
    :pattern ((Pulse.Typing.Env.BindingPost @x0))
    :qid projection_inverse_Pulse.Typing.Env.BindingPost_@_0))
  :named projection_inverse_Pulse.Typing.Env.BindingPost_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(33,4-33,14); use=Pulse.Typing.Env.fsti(33,4-33,14)
  (forall ((@x0 Term))
   (! (= (Pulse.Typing.Env.BindingVar_@_0 (Pulse.Typing.Env.BindingVar @x0)) @x0)
    :pattern ((Pulse.Typing.Env.BindingVar @x0))
    :qid projection_inverse_Pulse.Typing.Env.BindingVar_@_0))
  :named projection_inverse_Pulse.Typing.Env.BindingVar_@_0))
; Projection inverse
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@n
      (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x0 @x1 @x2))
     @x0)
    :pattern ((Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@n))
  :named projection_inverse_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@n))
; Projection inverse
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@post
      (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x0 @x1 @x2))
     @x2)
    :pattern ((Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@post))
  :named projection_inverse_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@post))
; Projection inverse
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@x
      (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x0 @x1 @x2))
     @x1)
    :pattern ((Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@x))
  :named projection_inverse_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@x))
; Projection inverse
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Typing.Env.Mkbinding__BindingPost__payload_@post
      (Pulse.Typing.Env.Mkbinding__BindingPost__payload @x0))
     @x0)
    :pattern ((Pulse.Typing.Env.Mkbinding__BindingPost__payload @x0))
    :qid projection_inverse_Pulse.Typing.Env.Mkbinding__BindingPost__payload_@post))
  :named projection_inverse_Pulse.Typing.Env.Mkbinding__BindingPost__payload_@post))
; Projection inverse
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(30,10-30,21); use=Pulse.Typing.Env.fsti(30,10-30,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Typing.Env.Mkvar_binding_@n (Pulse.Typing.Env.Mkvar_binding @x0 @x1 @x2)) @x0)
    :pattern ((Pulse.Typing.Env.Mkvar_binding @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Typing.Env.Mkvar_binding_@n))
  :named projection_inverse_Pulse.Typing.Env.Mkvar_binding_@n))
; Projection inverse
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(30,10-30,21); use=Pulse.Typing.Env.fsti(30,10-30,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Typing.Env.Mkvar_binding_@ty (Pulse.Typing.Env.Mkvar_binding @x0 @x1 @x2)) @x2)
    :pattern ((Pulse.Typing.Env.Mkvar_binding @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Typing.Env.Mkvar_binding_@ty))
  :named projection_inverse_Pulse.Typing.Env.Mkvar_binding_@ty))
; Projection inverse
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(30,10-30,21); use=Pulse.Typing.Env.fsti(30,10-30,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= (Pulse.Typing.Env.Mkvar_binding_@x (Pulse.Typing.Env.Mkvar_binding @x0 @x1 @x2)) @x1)
    :pattern ((Pulse.Typing.Env.Mkvar_binding @x0 @x1 @x2))
    :qid projection_inverse_Pulse.Typing.Env.Mkvar_binding_@x))
  :named projection_inverse_Pulse.Typing.Env.Mkvar_binding_@x))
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
;;; Fact-ids: Name Pulse.Syntax.Base.comp_st; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(121,14-121,40); use=Pulse.Syntax.Base.fsti(121,14-121,40)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_385f59c31213d29cc308b93df5d99dc9)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Syntax.Base.comp)
      ;; def=Pulse.Syntax.Base.fsti(121,23-121,38); use=Pulse.Syntax.Base.fsti(121,23-121,38)
      (BoxBool_proj_0 (Pulse.Syntax.Base.stateful_comp @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_385f59c31213d29cc308b93df5d99dc9))
    :qid refinement_interpretation_Tm_refine_385f59c31213d29cc308b93df5d99dc9))
  :named refinement_interpretation_Tm_refine_385f59c31213d29cc308b93df5d99dc9))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__hd; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10); use=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_ce618e257bb72c7bc0890dfed3cccc9e)
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.term_view)
      ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10); use=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10)
      (BoxBool_proj_0 (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_ce618e257bb72c7bc0890dfed3cccc9e))
    :qid refinement_interpretation_Tm_refine_ce618e257bb72c7bc0890dfed3cccc9e))
  :named refinement_interpretation_Tm_refine_ce618e257bb72c7bc0890dfed3cccc9e))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_namedv; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(61,33-61,57); use=FStar.Stubs.Reflection.V2.Builtins.fsti(61,33-61,57)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a @x2))
     (and
      (HasTypeFuel @u0 @x1 FStar.Stubs.Reflection.V2.Data.namedv_view)
      ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(61,49-61,56); use=FStar.Stubs.Reflection.V2.Builtins.fsti(61,49-61,56)
      (Valid
       ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(61,49-61,56); use=FStar.Stubs.Reflection.V2.Builtins.fsti(61,49-61,56)
       (Prims.precedes
        U_zero
        U_zero
        FStar.Stubs.Reflection.V2.Data.namedv_view
        FStar.Stubs.Reflection.Types.namedv
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a @x2)))
    :qid refinement_interpretation_Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a))
  :named refinement_interpretation_Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a))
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
;;; Fact-ids: Name Pulse.Syntax.Base.comp_st; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Tm_refine_385f59c31213d29cc308b93df5d99dc9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_385f59c31213d29cc308b93df5d99dc9))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__hd; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! (HasType Tm_refine_ce618e257bb72c7bc0890dfed3cccc9e (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_ce618e257bb72c7bc0890dfed3cccc9e))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_namedv; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(61,33-61,57); use=FStar.Stubs.Reflection.V2.Builtins.fsti(61,33-61,57)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a))
  :named refinement_kinding_Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.namedv_view; Namespace FStar.Stubs.Reflection.V2.Data; Name FStar.Stubs.Reflection.V2.Data.Mknamedv_view; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16); use=FStar.Stubs.Reflection.V2.Data.fsti(87,5-87,16)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
      FStar.Stubs.Reflection.V2.Data.namedv_view)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.Stubs.Reflection.V2.Data.Mknamedv_view @x1 @x2 @x3)
       FStar.Stubs.Reflection.V2.Data.namedv_view))
    :qid subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
  :named subterm_ordering_FStar.Stubs.Reflection.V2.Data.Mknamedv_view))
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
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(111,4-111,8); use=Pulse.Syntax.Base.fsti(111,4-111,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_ST @x1) Pulse.Syntax.Base.comp)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Syntax.Base.C_ST @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_ST @x1) Pulse.Syntax.Base.comp))
    :qid subterm_ordering_Pulse.Syntax.Base.C_ST))
  :named subterm_ordering_Pulse.Syntax.Base.C_ST))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(113,4-113,14); use=Pulse.Syntax.Base.fsti(113,4-113,14)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STAtomic @x1 @x2 @x3) Pulse.Syntax.Base.comp)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Syntax.Base.C_STAtomic @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Syntax.Base.C_STAtomic @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Syntax.Base.C_STAtomic @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STAtomic @x1 @x2 @x3) Pulse.Syntax.Base.comp))
    :qid subterm_ordering_Pulse.Syntax.Base.C_STAtomic))
  :named subterm_ordering_Pulse.Syntax.Base.C_STAtomic))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(112,4-112,11); use=Pulse.Syntax.Base.fsti(112,4-112,11)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STDiv @x1) Pulse.Syntax.Base.comp)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Syntax.Base.C_STDiv @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STDiv @x1) Pulse.Syntax.Base.comp))
    :qid subterm_ordering_Pulse.Syntax.Base.C_STDiv))
  :named subterm_ordering_Pulse.Syntax.Base.C_STDiv))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(114,4-114,13); use=Pulse.Syntax.Base.fsti(114,4-114,13)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STGhost @x1 @x2) Pulse.Syntax.Base.comp)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Syntax.Base.C_STGhost @x1 @x2)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Syntax.Base.C_STGhost @x1 @x2)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_STGhost @x1 @x2) Pulse.Syntax.Base.comp))
    :qid subterm_ordering_Pulse.Syntax.Base.C_STGhost))
  :named subterm_ordering_Pulse.Syntax.Base.C_STGhost))
; subterm ordering
;;; Fact-ids: Name Pulse.Syntax.Base.comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_Tot; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_ST; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STDiv; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STAtomic; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.C_STGhost; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(110,4-110,9); use=Pulse.Syntax.Base.fsti(110,4-110,9)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_Tot @x1) Pulse.Syntax.Base.comp)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Syntax.Base.C_Tot @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Syntax.Base.C_Tot @x1) Pulse.Syntax.Base.comp))
    :qid subterm_ordering_Pulse.Syntax.Base.C_Tot))
  :named subterm_ordering_Pulse.Syntax.Base.C_Tot))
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
;;; Fact-ids: Name Pulse.Syntax.Base.st_comp; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Mkst_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(97,5-97,12); use=Pulse.Syntax.Base.fsti(97,5-97,12)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Syntax.Base.Mkst_comp @x1 @x2 @x3 @x4)
      Pulse.Syntax.Base.st_comp)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Syntax.Base.Mkst_comp @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Syntax.Base.Mkst_comp @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Syntax.Base.Mkst_comp @x1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Syntax.Base.Mkst_comp @x1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Syntax.Base.Mkst_comp @x1 @x2 @x3 @x4)
       Pulse.Syntax.Base.st_comp))
    :qid subterm_ordering_Pulse.Syntax.Base.Mkst_comp))
  :named subterm_ordering_Pulse.Syntax.Base.Mkst_comp))
; subterm ordering
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingGotoLabel @x1) Pulse.Typing.Env.binding)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (Pulse.Typing.Env.BindingGotoLabel @x1))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingGotoLabel @x1) Pulse.Typing.Env.binding))
    :qid subterm_ordering_Pulse.Typing.Env.BindingGotoLabel))
  :named subterm_ordering_Pulse.Typing.Env.BindingGotoLabel))
; subterm ordering
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingPost @x1) Pulse.Typing.Env.binding)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Typing.Env.BindingPost @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingPost @x1) Pulse.Typing.Env.binding))
    :qid subterm_ordering_Pulse.Typing.Env.BindingPost))
  :named subterm_ordering_Pulse.Typing.Env.BindingPost))
; subterm ordering
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(33,4-33,14); use=Pulse.Typing.Env.fsti(33,4-33,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingVar @x1) Pulse.Typing.Env.binding)
     (Valid
      (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (Pulse.Typing.Env.BindingVar @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (Pulse.Typing.Env.BindingVar @x1) Pulse.Typing.Env.binding))
    :qid subterm_ordering_Pulse.Typing.Env.BindingVar))
  :named subterm_ordering_Pulse.Typing.Env.BindingVar))
; subterm ordering
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x1 @x2 @x3)
      Pulse.Typing.Env.binding__BindingGotoLabel__payload)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x1 @x2 @x3)
       Pulse.Typing.Env.binding__BindingGotoLabel__payload))
    :qid subterm_ordering_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload))
  :named subterm_ordering_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload))
; subterm ordering
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Typing.Env.Mkbinding__BindingPost__payload @x1)
      Pulse.Typing.Env.binding__BindingPost__payload)
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x1
       (Pulse.Typing.Env.Mkbinding__BindingPost__payload @x1))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Typing.Env.Mkbinding__BindingPost__payload @x1)
       Pulse.Typing.Env.binding__BindingPost__payload))
    :qid subterm_ordering_Pulse.Typing.Env.Mkbinding__BindingPost__payload))
  :named subterm_ordering_Pulse.Typing.Env.Mkbinding__BindingPost__payload))
; subterm ordering
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(30,10-30,21); use=Pulse.Typing.Env.fsti(30,10-30,21)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Typing.Env.Mkvar_binding @x1 @x2 @x3)
      Pulse.Typing.Env.var_binding)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (Pulse.Typing.Env.Mkvar_binding @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (Pulse.Typing.Env.Mkvar_binding @x1 @x2 @x3)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Typing.Env.Mkvar_binding @x1 @x2 @x3)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Typing.Env.Mkvar_binding @x1 @x2 @x3)
       Pulse.Typing.Env.var_binding))
    :qid subterm_ordering_Pulse.Typing.Env.Mkvar_binding))
  :named subterm_ordering_Pulse.Typing.Env.Mkvar_binding))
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
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! ;; def=FStar.Range.fsti(30,4-30,9); use=FStar.Range.fsti(30,4-30,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Range.range @u0) Prims.eqtype)
    :pattern ((FStar.Range.range @u0))
    :qid typing_FStar.Range.range))
  :named typing_FStar.Range.range))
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
;;; Fact-ids: Name FStar.Set.mem; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(29,4-29,7); use=FStar.Set.fsti(29,4-29,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x0 Prims.eqtype) (HasType @x1 @x0) (HasType @x2 (FStar.Set.set @x0)))
     (HasType (FStar.Set.mem @x0 @x1 @x2) Prims.bool))
    :pattern ((FStar.Set.mem @x0 @x1 @x2))
    :qid typing_FStar.Set.mem))
  :named typing_FStar.Set.mem))
; free var typing
;;; Fact-ids: Name FStar.Set.set; Namespace FStar.Set
(assert
 (! ;; def=FStar.Set.fsti(21,4-21,7); use=FStar.Set.fsti(21,4-21,7)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.eqtype) (HasType (FStar.Set.set @x0) (Tm_type U_zero)))
    :pattern ((FStar.Set.set @x0))
    :qid typing_FStar.Set.set))
  :named typing_FStar.Set.set))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Builtins.inspect_namedv; Namespace FStar.Stubs.Reflection.V2.Builtins
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Builtins.fsti(61,4-61,18); use=FStar.Stubs.Reflection.V2.Builtins.fsti(61,4-61,18)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.Types.namedv)
     (HasType
      (FStar.Stubs.Reflection.V2.Builtins.inspect_namedv @x0)
      (Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a @x0)))
    :pattern ((FStar.Stubs.Reflection.V2.Builtins.inspect_namedv @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Builtins.inspect_namedv))
  :named typing_FStar.Stubs.Reflection.V2.Builtins.inspect_namedv))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__a; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,27-146,28); use=FStar.Stubs.Reflection.V2.Data.fsti(146,27-146,28)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_ce618e257bb72c7bc0890dfed3cccc9e)
     (HasType
      (FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__a @x0)
      FStar.Stubs.Reflection.V2.Data.argv))
    :pattern ((FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__a @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__a))
  :named typing_FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__a))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10); use=FStar.Stubs.Reflection.V2.Data.fsti(146,4-146,10)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.term_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.V2.Data.uu___is_Tv_FVar; Namespace FStar.Stubs.Reflection.V2.Data
(assert
 (! ;; def=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11); use=FStar.Stubs.Reflection.V2.Data.fsti(144,4-144,11)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Stubs.Reflection.V2.Data.term_view)
     (HasType (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_FVar @x0) Prims.bool))
    :pattern ((FStar.Stubs.Reflection.V2.Data.uu___is_Tv_FVar @x0))
    :qid typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_FVar))
  :named typing_FStar.Stubs.Reflection.V2.Data.uu___is_Tv_FVar))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Syntax.Syntax.match_returns_ascription; Namespace FStar.Stubs.Syntax.Syntax
(assert
 (! (HasType FStar.Stubs.Syntax.Syntax.match_returns_ascription (Tm_type U_zero))
  :named typing_FStar.Stubs.Syntax.Syntax.match_returns_ascription))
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
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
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
;;; Fact-ids: Name Pulse.Reflection.Util.pulse_lib_core; Namespace Pulse.Reflection.Util
(assert
 (! ;; def=Pulse.Reflection.Util.fst(31,4-31,18); use=Pulse.Reflection.Util.fst(31,4-31,18)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Reflection.Util.pulse_lib_core @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Reflection.Util.pulse_lib_core @u0))
    :qid typing_Pulse.Reflection.Util.pulse_lib_core))
  :named typing_Pulse.Reflection.Util.pulse_lib_core))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.comp_st; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.comp_st (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.comp_st))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.ppname; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.ppname (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.ppname))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.range; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.range (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.range))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.slprop; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.slprop (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.stateful_comp; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(120,4-120,17); use=Pulse.Syntax.Base.fsti(120,4-120,17)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.comp)
     (HasType (Pulse.Syntax.Base.stateful_comp @x0) Prims.bool))
    :pattern ((Pulse.Syntax.Base.stateful_comp @x0))
    :qid typing_Pulse.Syntax.Base.stateful_comp))
  :named typing_Pulse.Syntax.Base.stateful_comp))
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
;;; Fact-ids: Name Pulse.Syntax.Base.uu___is_C_Tot; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(110,4-110,9); use=Pulse.Syntax.Base.fsti(110,4-110,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Syntax.Base.comp)
     (HasType (Pulse.Syntax.Base.uu___is_C_Tot @x0) Prims.bool))
    :pattern ((Pulse.Syntax.Base.uu___is_C_Tot @x0))
    :qid typing_Pulse.Syntax.Base.uu___is_C_Tot))
  :named typing_Pulse.Syntax.Base.uu___is_C_Tot))
; free var typing
;;; Fact-ids: Name Pulse.Syntax.Base.var; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.var (Tm_type U_zero)) :named typing_Pulse.Syntax.Base.var))
; free var typing
;;; Fact-ids: Name Pulse.Typing.Env.env; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.env (Tm_type U_zero)) :named typing_Pulse.Typing.Env.env))
; free var typing
;;; Fact-ids: Name Pulse.Typing.Env.env_bindings; Namespace Pulse.Typing.Env
(assert
 (! (HasType Pulse.Typing.Env.env_bindings (Tm_type U_zero))
  :named typing_Pulse.Typing.Env.env_bindings))
; free var typing
;;; Fact-ids: Name Pulse.Typing.Env.uu___is_BindingVar; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(33,4-33,14); use=Pulse.Typing.Env.fsti(33,4-33,14)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Typing.Env.binding)
     (HasType (Pulse.Typing.Env.uu___is_BindingVar @x0) Prims.bool))
    :pattern ((Pulse.Typing.Env.uu___is_BindingVar @x0))
    :qid typing_Pulse.Typing.Env.uu___is_BindingVar))
  :named typing_Pulse.Typing.Env.uu___is_BindingVar))
; free var typing
;;; Fact-ids: Name Pulse.Typing.rewrites_to_p_lid; Namespace Pulse.Typing
(assert
 (! ;; def=Pulse.Typing.fst(82,4-82,21); use=Pulse.Typing.fst(82,4-82,21)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Typing.rewrites_to_p_lid @u0) (Prims.list U_zero Prims.string))
    :pattern ((Pulse.Typing.rewrites_to_p_lid @u0))
    :qid typing_Pulse.Typing.rewrites_to_p_lid))
  :named typing_Pulse.Typing.rewrites_to_p_lid))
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
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.Neutral@tok Pulse.Syntax.Base.observability)
  :named typing_tok_Pulse.Syntax.Base.Neutral@tok))
; typing for data constructor proxy
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! (HasType Pulse.Syntax.Base.Observable@tok Pulse.Syntax.Base.observability)
  :named typing_tok_Pulse.Syntax.Base.Observable@tok))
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
(declare-fun Pulse.JoinComp.close_post (Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.JoinComp.close_post@tok () Term)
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
; _: slprop -> prop
(declare-fun Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15 () Term)
; kinding_Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15 (Tm_type U_zero))
  :named kinding_Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(37,8-37,14); use=Pulse.JoinComp.fst(38,1-90,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15))
    :qid Pulse.JoinComp_pre_typing_Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15))
  :named Pulse.JoinComp_pre_typing_Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15))
; interpretation_Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(37,8-37,14); use=Pulse.JoinComp.fst(38,1-90,31)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
     (and
      ;; def=Pulse.JoinComp.fst(37,8-37,14); use=Pulse.JoinComp.fst(38,1-90,31)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Syntax.Base.slprop) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.JoinComp_interpretation_Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15))
    :qid Pulse.JoinComp_interpretation_Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15))
  :named Pulse.JoinComp_interpretation_Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15))

; _: term -> prop
(declare-fun Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1 () Term)
; kinding_Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1 (Tm_type U_zero))
  :named kinding_Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(86,14-86,18); use=Pulse.JoinComp.fst(39,4-44,5)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1))
    :qid Pulse.JoinComp_pre_typing_Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1))
  :named Pulse.JoinComp_pre_typing_Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1))
; interpretation_Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(86,14-86,18); use=Pulse.JoinComp.fst(39,4-44,5)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1)
     (and
      ;; def=Pulse.Syntax.Base.fsti(86,14-86,18); use=Pulse.JoinComp.fst(39,4-44,5)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Syntax.Base.term) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.JoinComp_interpretation_Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1))
    :qid Pulse.JoinComp_interpretation_Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1))
  :named Pulse.JoinComp_interpretation_Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1))



(declare-fun Non_total_Tm_arrow_077cd8759e6e87aac4d62f60a7fdcc6b () Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! (HasType Non_total_Tm_arrow_077cd8759e6e87aac4d62f60a7fdcc6b (Tm_type U_unknown))
  :named non_total_function_typing_Non_total_Tm_arrow_077cd8759e6e87aac4d62f60a7fdcc6b))




(declare-fun Non_total_Tm_arrow_a940fd7b5717c10c02d7c554cd1bd31a () Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! (HasType Non_total_Tm_arrow_a940fd7b5717c10c02d7c554cd1bd31a (Tm_type U_unknown))
  :named non_total_function_typing_Non_total_Tm_arrow_a940fd7b5717c10c02d7c554cd1bd31a))






















; Imprecise function encoding
(declare-fun Tm_abs_Pulse.JoinComp_183 (Term) Term)
; Imprecise function encoding
(declare-fun Tm_abs_Pulse.JoinComp_184 (Term) Term)
; Encoding query formula : forall (x_ret: Prims.nat)
;   (dom_g: FStar.Set.set Pulse.Syntax.Base.var)
;   (g1: Pulse.Typing.Env.env)
;   (bs1: Pulse.Typing.Env.env_bindings)
;   (post: Pulse.Syntax.Base.slprop).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;     (forall (r: Pulse.Syntax.Base.slprop). p r) ==>
;     (forall (k: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;         (forall (r: Pulse.Syntax.Base.slprop). {:pattern Prims.guard_free (k r)} k r) ==>
;         (forall (_: Pulse.Syntax.Base.ppname & Pulse.Syntax.Base.var & Pulse.Syntax.Base.term)
;             (post: Pulse.Syntax.Base.slprop).
;             (* - Could not prove post-condition *)
;             forall (p: (_: Pulse.Syntax.Base.term -> Prims.prop)).
;               (forall (r: Pulse.Syntax.Base.term). p r) ==>
;               (forall (k: (_: Pulse.Syntax.Base.term -> Prims.prop)).
;                   (forall (r: Pulse.Syntax.Base.term). {:pattern Prims.guard_free (k r)} k r) ==>
;                   (forall (x: Pulse.Syntax.Base.ppname)
;                       (x: Pulse.Syntax.Base.var)
;                       (x: Pulse.Syntax.Base.term)
;                       (k: (_: Pulse.Syntax.Base.term -> Prims.prop)).
;                       (forall (r: Pulse.Syntax.Base.term). {:pattern Prims.guard_free (k r)} k r) ==>
;                       _ == (x, x, x) ==>
;                       (forall (k: (_: Pulse.Syntax.Base.term -> Prims.prop)).
;                           (forall (r: Pulse.Syntax.Base.term). {:pattern Prims.guard_free (k r)} k r
;                           ) ==>
;                           Prims.hasEq Pulse.Syntax.Base.var)))) /\
;         (forall (any_result:
;             (
;                   _: Pulse.Syntax.Base.ppname & Pulse.Syntax.Base.var & Pulse.Syntax.Base.term ->
;                   post: Pulse.Syntax.Base.slprop
;                 -> FStar.Tactics.Effect.Tac Pulse.Syntax.Base.term))
;             (k: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;             (forall (r: Pulse.Syntax.Base.slprop). {:pattern Prims.guard_free (k r)} k r) ==>
;             (fun _ post ->
;                 (let n, y, ty = _ in
;                   (match
;                       Prims.op_Negation (FStar.Set.mem y (Pulse.Syntax.Naming.freevars post))
;                     with
;                     | true -> post
;                     | _ ->
;                       let b = Pulse.Syntax.Base.Mkbinder ty n [] in
;                       let u38661 = Pulse.Checker.Pure.universe_of_well_typed_term g1 ty in
;                       Pulse.Syntax.Pure.tm_exists_sl u38661
;                         b
;                         (Pulse.Syntax.Naming.close_term post y))
;                   <:
;                   Pulse.Syntax.Base.term)
;                 <:
;                 Pulse.Syntax.Base.term) ==
;             any_result ==>
;             (forall (k: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;                 (forall (r: Pulse.Syntax.Base.slprop). {:pattern Prims.guard_free (k r)} k r) ==>
;                 (forall (pr: Pulse.Syntax.Base.ppname & FStar.Stubs.Reflection.Types.term)
;                     (post: Pulse.Syntax.Base.term).
;                     (* - Could not prove post-condition *)
;                     forall (p: (_: Pulse.Syntax.Base.term -> Prims.prop)).
;                       (forall (r: Pulse.Syntax.Base.term). p r) ==>
;                       (forall (b: Pulse.Syntax.Base.ppname & FStar.Stubs.Reflection.Types.term).
;                           pr == b ==>
;                           (forall (b: Pulse.Syntax.Base.ppname)
;                               (b: FStar.Stubs.Reflection.Types.term).
;                               b == (b, b) ==>
;                               (forall (b:
;                                   FStar.Stubs.Reflection.Types.term &
;                                   Prims.list FStar.Stubs.Reflection.V2.Data.argv).
;                                   FStar.Reflection.V2.Collect.collect_app_ln b == b ==>
;                                   (forall (b: FStar.Stubs.Reflection.Types.term)
;                                       (b: Prims.list FStar.Stubs.Reflection.V2.Data.argv).
;                                       b == (b, b) ==>
;                                       (forall (k: Prims.pure_post Pulse.Syntax.Base.term).
;                                           (forall (x: Pulse.Syntax.Base.term).
;                                               {:pattern Prims.guard_free (k x)}
;                                               k x) ==>
;                                           (forall (b: FStar.Stubs.Reflection.Types.fv)
;                                               (b: FStar.Stubs.Reflection.Types.universe)
;                                               (b: FStar.Stubs.Reflection.Types.term)
;                                               (b: FStar.Stubs.Reflection.Types.term)
;                                               (b: FStar.Stubs.Reflection.Types.term).
;                                               (FStar.Stubs.Reflection.V2.Builtins.inspect_ln b,
;                                               b) ==
;                                               (FStar.Stubs.Reflection.V2.Data.Tv_UInst b [b],
;                                               [
;                                                 b, FStar.Stubs.Reflection.V2.Data.Q_Implicit;
;                                                 b, FStar.Stubs.Reflection.V2.Data.Q_Explicit;
;                                                 b, FStar.Stubs.Reflection.V2.Data.Q_Explicit
;                                               ]) ==>
;                                               Prims.hasEq (Prims.list Prims.string) /\
;                                               (forall (return_val: Prims.eqtype).
;                                                   return_val == Prims.list Prims.string ==>
;                                                   (forall (any_result: Prims.bool).
;                                                       FStar.Stubs.Reflection.V2.Builtins.inspect_fv b
;                                                        =
;                                                       Pulse.Typing.rewrites_to_p_lid ==
;                                                       any_result ==>
;                                                       (forall (k:
;                                                           Prims.pure_post Pulse.Syntax.Base.term).
;                                                           (forall (x: Pulse.Syntax.Base.term).
;                                                               {:pattern Prims.guard_free (k x)}
;                                                               k x) ==>
;                                                           FStar.Stubs.Reflection.V2.Builtins.inspect_fv
;                                                             b =
;                                                           Pulse.Typing.rewrites_to_p_lid ==
;                                                           true ==>
;                                                           (forall (k:
;                                                               Prims.pure_post Pulse.Syntax.Base.term)
;                                                             .
;                                                               (forall (x: Pulse.Syntax.Base.term).
;                                                                   {:pattern Prims.guard_free (k x)}
;                                                                   k x) ==>
;                                                               (forall (b:
;                                                                   FStar.Stubs.Reflection.Types.namedv)
;                                                                 .
;                                                                   FStar.Stubs.Reflection.V2.Builtins.inspect_ln
;                                                                     b ==
;                                                                   FStar.Stubs.Reflection.V2.Data.Tv_Var
;                                                                   b ==>
;                                                                   (forall (b:
;                                                                       nv:
;                                                                       FStar.Stubs.Reflection.V2.Data.namedv_view
;                                                                         {nv << b}).
;                                                                       FStar.Stubs.Reflection.V2.Builtins.inspect_namedv
;                                                                         b ==
;                                                                       b ==>
;                                                                       Prims.hasEq Prims.nat)))))))))
;                               )))) /\
;                 (forall (any_result:
;                     (
;                           pr: Pulse.Syntax.Base.ppname & FStar.Stubs.Reflection.Types.term ->
;                           post: Pulse.Syntax.Base.term
;                         -> FStar.Tactics.Effect.Tac Pulse.Syntax.Base.term))
;                     (k: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;                     (forall (r: Pulse.Syntax.Base.slprop). {:pattern Prims.guard_free (k r)} k r) ==>
;                     (fun pr post ->
;                         ((let n, property = pr in
;                             (let hd, args = FStar.Reflection.V2.Collect.collect_app_ln property in
;                               (match FStar.Stubs.Reflection.V2.Builtins.inspect_ln hd, args with
;                                 | FStar.Stubs.Reflection.V2.Data.Tv_UInst hd [u38705],
;                                 [
;                                   typ, FStar.Stubs.Reflection.V2.Data.Q_Implicit ;
;                                   lhs, FStar.Stubs.Reflection.V2.Data.Q_Explicit ;
;                                   rhs, FStar.Stubs.Reflection.V2.Data.Q_Explicit
;                                 ] ->
;                                   (match
;                                       FStar.Stubs.Reflection.V2.Builtins.inspect_fv hd =
;                                       Pulse.Typing.rewrites_to_p_lid
;                                     with
;                                     | true ->
;                                       (match FStar.Stubs.Reflection.V2.Builtins.inspect_ln lhs with
;                                         | FStar.Stubs.Reflection.V2.Data.Tv_Var n1 ->
;                                           (match
;                                               (FStar.Stubs.Reflection.V2.Builtins.inspect_namedv n1)
;                                                 .uniq =
;                                               x_ret
;                                             with
;                                             | true ->
;                                               Pulse.Syntax.Pure.tm_with_pure (FStar.Reflection.Typing.eq2
;                                                     u38705
;                                                     typ
;                                                     lhs
;                                                     rhs)
;                                                 n
;                                                 post
;                                             | _ ->
;                                               Pulse.Syntax.Naming.subst_term post
;                                                 [
;                                                   FStar.Reflection.Typing.NT
;                                                     (FStar.Stubs.Reflection.V2.Builtins.inspect_namedv
;                                                         n1)
;                                                       .uniq rhs
;                                                 ])
;                                           <:
;                                           Pulse.Syntax.Base.term
;                                         | _ ->
;                                           Pulse.Syntax.Pure.tm_with_pure (FStar.Reflection.Typing.eq2
;                                                 u38705
;                                                 typ
;                                                 lhs
;                                                 rhs)
;                                             n
;                                             post)
;                                       <:
;                                       Pulse.Syntax.Base.term
;                                     | _ -> Pulse.Syntax.Pure.tm_with_pure property n post)
;                                   <:
;                                   Pulse.Syntax.Base.term
;                                 | _ -> Pulse.Syntax.Pure.tm_with_pure property n post)
;                               <:
;                               Pulse.Syntax.Base.term)
;                             <:
;                             Pulse.Syntax.Base.term)
;                           <:
;                           Pulse.Syntax.Base.term)
;                         <:
;                         FStar.Tactics.Effect.Tac Pulse.Syntax.Base.term) ==
;                     any_result ==>
;                     (forall (k: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;                         (forall (r: Pulse.Syntax.Base.slprop). {:pattern Prims.guard_free (k r)} k r
;                         ) ==>
;                         (~(Nil? bs1) /\ ~(Cons? bs1 && BindingVar? bs1.hd) /\ ~(Cons? bs1) ==>
;                           Prims.l_False) /\
;                         (forall (k: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;                             (forall (r: Pulse.Syntax.Base.slprop). {:pattern Prims.guard_free (k r)}
;                                 k r) ==>
;                             ~(Nil? bs1) ==>
;                             (forall (k: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;                                 (forall (r: Pulse.Syntax.Base.slprop).
;                                     {:pattern Prims.guard_free (k r)}
;                                     k r) ==>
;                                 Cons? bs1 && BindingVar? bs1.hd ==>
;                                 (forall (x: Pulse.Syntax.Base.ppname)
;                                     (x: Pulse.Syntax.Base.var)
;                                     (x: Pulse.Syntax.Base.typ)
;                                     (x: Prims.list Pulse.Typing.Env.binding)
;                                     (k: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;                                     (forall (r: Pulse.Syntax.Base.slprop).
;                                         {:pattern Prims.guard_free (k r)}
;                                         k r) ==>
;                                     bs1 ==
;                                     Pulse.Typing.Env.BindingVar
;                                     (Pulse.Typing.Env.Mkvar_binding x x x) ::
;                                     x ==>
;                                     (forall (k: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;                                         (forall (r: Pulse.Syntax.Base.slprop).
;                                             {:pattern Prims.guard_free (k r)}
;                                             k r) ==>
;                                         Prims.hasEq Prims.nat /\
;                                         (forall (any_result: Type0).
;                                             Prims.nat == any_result ==>
;                                             (forall (any_result: Prims.bool)
;                                                 (k: (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;                                                 (forall (r: Pulse.Syntax.Base.slprop).
;                                                     {:pattern Prims.guard_free (k r)}
;                                                     k r) ==>
;                                                 x = x_ret == any_result ==>
;                                                 (forall (k:
;                                                     (_: Pulse.Syntax.Base.slprop -> Prims.prop)).
;                                                     (forall (r: Pulse.Syntax.Base.slprop).
;                                                         {:pattern Prims.guard_free (k r)}
;                                                         k r) ==>
;                                                     (forall (k:
;                                                         (_: Pulse.Syntax.Base.slprop -> Prims.prop))
;                                                       .
;                                                         (forall (r: Pulse.Syntax.Base.slprop).
;                                                             {:pattern Prims.guard_free (k r)}
;                                                             k r) ==>
;                                                         ~(x = x_ret = true) ==>
;                                                         (forall (x: Prims.bool)
;                                                             (k:
;                                                             (_: Pulse.Syntax.Base.slprop
;                                                                 -> Prims.prop)).
;                                                             (forall (r: Pulse.Syntax.Base.slprop).
;                                                                 {:pattern Prims.guard_free (k r)}
;                                                                 k r) ==>
;                                                             x = x_ret == x ==>
;                                                             (forall (k:
;                                                                 (_: Pulse.Syntax.Base.slprop
;                                                                     -> Prims.prop)).
;                                                                 (forall (r:
;                                                                     Pulse.Syntax.Base.slprop).
;                                                                     {:pattern
;                                                                     Prims.guard_free (k r)}
;                                                                     k r) ==>
;                                                                 Prims.hasEq Pulse.Syntax.Base.var /\
;                                                                 (forall (any_result: Type0).
;                                                                     Pulse.Syntax.Base.var ==
;                                                                     any_result ==>
;                                                                     (forall (any_result: Prims.bool)
;                                                                         (k:
;                                                                         (_: Pulse.Syntax.Base.slprop
;                                                                             -> Prims.prop)).
;                                                                         (forall (r:
;                                                                             Pulse.Syntax.Base.slprop)
;                                                                           .
;                                                                             {:pattern
;                                                                             Prims.guard_free (k r)}
;                                                                             k r) ==>
;                                                                         FStar.Set.mem x dom_g ==
;                                                                         any_result ==>
;                                                                         (forall (k:
;                                                                             (
;                                                                                   _:
;                                                                                     Pulse.Syntax.Base.slprop
;                                                                                 -> Prims.prop)).
;                                                                             (forall (r:
;                                                                                 Pulse.Syntax.Base.slprop)
;                                                                               .
;                                                                                 {:pattern
; 
;                                                                                   Prims.guard_free (k
;                                                                                         r)}
;                                                                                 k r) ==>
;                                                                             (forall (k:
;                                                                                 (
;                                                                                       _:
;                                                                                         Pulse.Syntax.Base.slprop
;                                                                                     -> Prims.prop)).
;                                                                                 (forall (r:
;                                                                                     Pulse.Syntax.Base.slprop)
;                                                                                   .
;                                                                                     {:pattern
; 
;                                                                                       Prims.guard_free
;                                                                                         (k r)}
;                                                                                     k r) ==>
;                                                                                 ~(FStar.Set.mem x
;                                                                                     dom_g =
;                                                                                   true) ==>
;                                                                                 (forall (x:
;                                                                                     Prims.bool)
;                                                                                     (k:
;                                                                                     (
;                                                                                           _:
;                                                                                             Pulse.Syntax.Base.slprop
;                                                                                         -> Prims.prop
;                                                                                     )).
;                                                                                     (forall (r:
;                                                                                         Pulse.Syntax.Base.slprop)
;                                                                                       .
;                                                                                         {:pattern
; 
;                                                                                           Prims.guard_free
;                                                                                             (k r)}
;                                                                                         k r) ==>
;                                                                                     FStar.Set.mem x
;                                                                                       dom_g ==
;                                                                                     x ==>
;                                                                                     (forall (k:
;                                                                                         (
;                                                                                               _:
;                                                                                                 Pulse.Syntax.Base.slprop
;                                                                                             -> Prims.prop
;                                                                                         )).
;                                                                                         (forall (r:
;                                                                                             Pulse.Syntax.Base.slprop)
;                                                                                           .
;                                                                                             {:pattern
; 
;                                                                                               Prims.guard_free
;                                                                                                 (k r
;                                                                                                 )}
;                                                                                             k r) ==>
;                                                                                         (forall (k:
;                                                                                             (
;                                                                                                   _:
;                                                                                                     Pulse.Syntax.Base.slprop
;                                                                                                 -> Prims.prop
;                                                                                             )).
;                                                                                             (forall (r:
;                                                                                                 Pulse.Syntax.Base.slprop)
;                                                                                               .
;                                                                                                 {:pattern
; 
;                                                                                                   Prims.guard_free
;                                                                                                     (
;                                                                                                       k
;                                                                                                         r
; 
;                                                                                                     )
;                                                                                                   }
;                                                                                                 k r) ==>
;                                                                                             Tv_App? (
;                                                                                                 FStar.Stubs.Reflection.V2.Builtins.inspect_ln
;                                                                                                   x) &&
;                                                                                             Q_Explicit?
;                                                                                               (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
;                                                                                                   x)
;                                                                                                 .a
;                                                                                                 ._2 ==>
;                                                                                             (forall (x:
;                                                                                                 FStar.Stubs.Reflection.Types.term)
;                                                                                                 (x:
;                                                                                                 FStar.Stubs.Reflection.Types.term)
;                                                                                                 (k:
;                                                                                                 (
;                                                                                                       _:
;                                                                                                         Pulse.Syntax.Base.slprop
;                                                                                                     -> Prims.prop
;                                                                                                 )).
;                                                                                                 (forall
;                                                                                                     (r:
;                                                                                                     Pulse.Syntax.Base.slprop)
;                                                                                                   .
;                                                                                                     {:pattern
; 
;                                                                                                       Prims.guard_free
;                                                                                                         (
;                                                                                                           k
;                                                                                                             r
; 
;                                                                                                         )
;                                                                                                       }
;                                                                                                     k
;                                                                                                       r
; 
;                                                                                                 ) ==>
;                                                                                                 FStar.Stubs.Reflection.V2.Builtins.inspect_ln
;                                                                                                   x ==
;                                                                                                 FStar.Stubs.Reflection.V2.Data.Tv_App
;                                                                                                   x
;                                                                                                   (x,
;                                                                                                   FStar.Stubs.Reflection.V2.Data.Q_Explicit) ==>
;                                                                                                 (forall
;                                                                                                     (k:
;                                                                                                     (
; 
;                                                                                                           _:
;                                                                                                             Pulse.Syntax.Base.slprop
;                                                                                                         -> Prims.prop
;                                                                                                     ))
;                                                                                                   .
;                                                                                                     (
;                                                                                                       forall
;                                                                                                         (r:
;                                                                                                         Pulse.Syntax.Base.slprop)
;                                                                                                       .
;                                                                                                         {:pattern
; 
;                                                                                                           Prims.guard_free
;                                                                                                             (
;                                                                                                               k
;                                                                                                                 r
; 
;                                                                                                             )
;                                                                                                           }
;                                                                                                         k
;                                                                                                           r
; 
;                                                                                                     ) ==>
;                                                                                                     (
;                                                                                                       forall
;                                                                                                         (k:
;                                                                                                         (
; 
;                                                                                                               _:
;                                                                                                                 Pulse.Syntax.Base.slprop
;                                                                                                             -> Prims.prop
;                                                                                                         ))
;                                                                                                       .
;                                                                                                         (
;                                                                                                           forall
;                                                                                                             (r:
;                                                                                                             Pulse.Syntax.Base.slprop)
;                                                                                                           .
;                                                                                                             {:pattern
; 
;                                                                                                               Prims.guard_free
;                                                                                                                 (
;                                                                                                                   k
;                                                                                                                     r
; 
;                                                                                                                 )
;                                                                                                               }
;                                                                                                             k
;                                                                                                               r
; 
;                                                                                                         ) ==>
;                                                                                                         Tv_FVar?
;                                                                                                           (
;                                                                                                             FStar.Stubs.Reflection.V2.Builtins.inspect_ln
;                                                                                                               x
; 
;                                                                                                           )
;                                                                                                          ==>
;                                                                                                         (
;                                                                                                           forall
;                                                                                                             (x:
;                                                                                                             FStar.Stubs.Reflection.Types.fv)
;                                                                                                             (k:
;                                                                                                             (
; 
;                                                                                                                   _:
;                                                                                                                     Pulse.Syntax.Base.slprop
;                                                                                                                 -> Prims.prop
;                                                                                                             ))
;                                                                                                           .
;                                                                                                             (
;                                                                                                               forall
;                                                                                                                 (r:
;                                                                                                                 Pulse.Syntax.Base.slprop)
;                                                                                                               .
;                                                                                                                 {:pattern
; 
;                                                                                                                   Prims.guard_free
;                                                                                                                     (
;                                                                                                                       k
;                                                                                                                         r
; 
;                                                                                                                     )
;                                                                                                                   }
;                                                                                                                 k
;                                                                                                                   r
; 
;                                                                                                             ) ==>
;                                                                                                             FStar.Stubs.Reflection.V2.Builtins.inspect_ln
;                                                                                                               x
;                                                                                                              ==
;                                                                                                             FStar.Stubs.Reflection.V2.Data.Tv_FVar
;                                                                                                             x ==>
;                                                                                                             (
;                                                                                                               forall
;                                                                                                                 (k:
;                                                                                                                 (
; 
;                                                                                                                       _:
;                                                                                                                         Pulse.Syntax.Base.slprop
;                                                                                                                     -> Prims.prop
;                                                                                                                 ))
;                                                                                                               .
;                                                                                                                 (
;                                                                                                                   forall
;                                                                                                                     (r:
;                                                                                                                     Pulse.Syntax.Base.slprop)
;                                                                                                                   .
;                                                                                                                     {:pattern
; 
;                                                                                                                       Prims.guard_free
;                                                                                                                         (
;                                                                                                                           k
;                                                                                                                             r
; 
;                                                                                                                         )
;                                                                                                                       }
;                                                                                                                     k
;                                                                                                                       r
; 
;                                                                                                                 ) ==>
;                                                                                                                 Prims.hasEq
;                                                                                                                   (
;                                                                                                                     Prims.list
;                                                                                                                       Prims.string
; 
;                                                                                                                   )
; 
;                                                                                                             )
;                                                                                                         )
;                                                                                                     )
;                                                                                                 ))))
;                                                                                 ))))))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec close_post’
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
       (HasType @x0 Prims.nat)
       (HasType @x1 (FStar.Set.set Pulse.Syntax.Base.var))
       (HasType @x2 Pulse.Typing.Env.env)
       (HasType @x3 Pulse.Typing.Env.env_bindings)
       (HasType @x4 Pulse.Syntax.Base.slprop))
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.JoinComp.fst(38,1-90,31)
          (forall ((@x6 Term))
           (! (implies
             (or label_1 (HasType @x6 Pulse.Syntax.Base.slprop))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(38,1-90,31)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(38,1-90,31)
              (ApplyTT @x5 @x6)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(38,1-90,31)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(38,1-90,31)
               (ApplyTT @x5 @x6)))
            :qid @query.2)))
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
             (forall ((@x7 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                (ApplyTT @x6 @x7))
               :pattern ((ApplyTT @x6 @x7))
               :qid @query.4)))
            ;; def=Prims.fst(427,77-427,89); use=Pulse.JoinComp.fst(38,1-90,31)
            (and
             ;; def=Pulse.JoinComp.fst(38,1-90,31); use=Pulse.JoinComp.fst(38,1-90,31)
             (forall ((@x7 Term) (@x8 Term))
              (! (implies
                (and
                 (HasType
                  @x7
                  (FStar.Pervasives.Native.tuple3
                   U_zero
                   U_zero
                   U_zero
                   Pulse.Syntax.Base.ppname
                   Pulse.Syntax.Base.var
                   Pulse.Syntax.Base.term))
                 (HasType @x8 Pulse.Syntax.Base.slprop))
                ;; def=Pulse.JoinComp.fst(38,1-90,31); use=Pulse.JoinComp.fst(38,1-90,31)
                (forall ((@x9 Term))
                 (! (implies
                   (and
                    (HasType @x9 Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1)
                    ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.JoinComp.fst(39,4-44,5)
                    (forall ((@x10 Term))
                     (! (implies
                       (or label_2 (HasType @x10 Pulse.Syntax.Base.term))
                       ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(39,4-44,5)
                       (Valid
                        ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(39,4-44,5)
                        (ApplyTT @x9 @x10)))
                      :pattern
                       (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(39,4-44,5)
                        (Valid
                         ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(39,4-44,5)
                         (ApplyTT @x9 @x10)))
                      :qid @query.7)))
                   ;; def=Pulse.JoinComp.fst(38,1-90,31); use=Pulse.JoinComp.fst(38,1-90,31)
                   (forall ((@x10 Term))
                    (! (implies
                      (and
                       (HasType @x10 Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1)
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(39,4-44,5)
                       (forall ((@x11 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(39,4-44,5)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(39,4-44,5)
                          (ApplyTT @x10 @x11))
                         :pattern ((ApplyTT @x10 @x11))
                         :qid @query.9)))
                      ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(39,4-44,5)
                      (forall ((@x11 Term))
                       (! (implies
                         (HasType @x11 Pulse.Syntax.Base.ppname)
                         ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(39,4-44,5)
                         (forall ((@x12 Term))
                          (! (implies
                            (HasType @x12 Pulse.Syntax.Base.var)
                            ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(39,4-44,5)
                            (forall ((@x13 Term))
                             (! (implies
                               (HasType @x13 Pulse.Syntax.Base.term)
                               ;; def=Pulse.JoinComp.fst(38,1-90,31); use=Pulse.JoinComp.fst(38,1-90,31)
                               (forall ((@x14 Term))
                                (! (implies
                                  (and
                                   (HasType @x14 Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1)
                                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(39,4-44,5)
                                   (forall ((@x15 Term))
                                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(39,4-44,5)
                                     (Valid
                                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(39,4-44,5)
                                      (ApplyTT @x14 @x15))
                                     :pattern ((ApplyTT @x14 @x15))
                                     :qid @query.14))
                                   ;; def=Pulse.JoinComp.fst(38,19-38,26); use=Pulse.JoinComp.fst(39,4-44,5)
                                   (=
                                    @x7
                                    (FStar.Pervasives.Native.Mktuple3
                                     U_zero
                                     U_zero
                                     U_zero
                                     Pulse.Syntax.Base.ppname
                                     Pulse.Syntax.Base.var
                                     Pulse.Syntax.Base.term
                                     @x11
                                     @x12
                                     @x13)))
                                  ;; def=Pulse.JoinComp.fst(38,1-90,31); use=Pulse.JoinComp.fst(38,1-90,31)
                                  (forall ((@x15 Term))
                                   (! (implies
                                     (and
                                      (HasType @x15 Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1)
                                      ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(39,4-44,5)
                                      (forall ((@x16 Term))
                                       (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(39,4-44,5)
                                        (Valid
                                         ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(39,4-44,5)
                                         (ApplyTT @x15 @x16))
                                        :pattern ((ApplyTT @x15 @x16))
                                        :qid @query.16)))
                                     ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(39,24-39,32)
                                     (or
                                      label_3
                                      ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(39,24-39,32)
                                      (Valid
                                       ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(39,24-39,32)
                                       (Prims.hasEq U_zero Pulse.Syntax.Base.var))))
                                    :qid @query.15)))
                                 :qid @query.13)))
                              :qid @query.12)))
                           :qid @query.11)))
                        :qid @query.10)))
                     :qid @query.8)))
                  :qid @query.6)))
               :qid @query.5))
             ;; def=Prims.fst(419,66-419,102); use=Pulse.JoinComp.fst(38,1-90,31)
             (forall ((@x7 Term))
              (! (implies
                (HasType @x7 Non_total_Tm_arrow_077cd8759e6e87aac4d62f60a7fdcc6b)
                (forall ((@x8 Term))
                 (! (implies
                   (and
                    (HasType @x8 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                    ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                    (forall ((@x9 Term))
                     (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                      (Valid
                       ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                       (ApplyTT @x8 @x9))
                      :pattern ((ApplyTT @x8 @x9))
                      :qid @query.19))
                    ;; def=Pulse.JoinComp.fst(38,6-44,5); use=Pulse.JoinComp.fst(38,6-44,5)
                    (= (Tm_abs_Pulse.JoinComp_184 @x2) @x7))
                   (forall ((@x9 Term))
                    (! (implies
                      (and
                       (HasType @x9 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                       (forall ((@x10 Term))
                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                         (Valid
                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                          (ApplyTT @x9 @x10))
                         :pattern ((ApplyTT @x9 @x10))
                         :qid @query.21)))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.JoinComp.fst(38,1-90,31)
                      (and
                       ;; def=Pulse.JoinComp.fst(38,1-90,31); use=Pulse.JoinComp.fst(38,1-90,31)
                       (forall ((@x10 Term) (@x11 Term))
                        (! (implies
                          (and
                           (HasType
                            @x10
                            (FStar.Pervasives.Native.tuple2
                             U_zero
                             U_zero
                             Pulse.Syntax.Base.ppname
                             FStar.Stubs.Reflection.Types.term))
                           (HasType @x11 Pulse.Syntax.Base.term))
                          ;; def=Pulse.JoinComp.fst(38,1-90,31); use=Pulse.JoinComp.fst(38,1-90,31)
                          (forall ((@x12 Term))
                           (! (implies
                             (and
                              (HasType @x12 Tm_arrow_adfcbea59a64efcb8c50b6c19f4975c1)
                              ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.JoinComp.fst(46,58-66,39)
                              (forall ((@x13 Term))
                               (! (implies
                                 (or label_4 (HasType @x13 Pulse.Syntax.Base.term))
                                 ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(46,58-66,39)
                                 (Valid
                                  ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(46,58-66,39)
                                  (ApplyTT @x12 @x13)))
                                :pattern
                                 (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(46,58-66,39)
                                  (Valid
                                   ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.JoinComp.fst(46,58-66,39)
                                   (ApplyTT @x12 @x13)))
                                :qid @query.24)))
                             ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                             (forall ((@x13 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x13
                                  (FStar.Pervasives.Native.tuple2
                                   U_zero
                                   U_zero
                                   Pulse.Syntax.Base.ppname
                                   FStar.Stubs.Reflection.Types.term))
                                 ;; def=Pulse.JoinComp.fst(46,29-47,19); use=Pulse.JoinComp.fst(47,8-47,24)
                                 (= @x10 @x13))
                                ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                (forall ((@x14 Term))
                                 (! (implies
                                   (HasType @x14 Pulse.Syntax.Base.ppname)
                                   ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                   (forall ((@x15 Term))
                                    (! (implies
                                      (and
                                       (HasType @x15 FStar.Stubs.Reflection.Types.term)
                                       ;; def=Pulse.JoinComp.fst(47,8-47,19); use=Pulse.JoinComp.fst(47,8-47,19)
                                       (=
                                        @x13
                                        (FStar.Pervasives.Native.Mktuple2
                                         U_zero
                                         U_zero
                                         Pulse.Syntax.Base.ppname
                                         FStar.Stubs.Reflection.Types.term
                                         @x14
                                         @x15)))
                                      ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                      (forall ((@x16 Term))
                                       (! (implies
                                         (and
                                          (HasType
                                           @x16
                                           (FStar.Pervasives.Native.tuple2
                                            U_zero
                                            U_zero
                                            FStar.Stubs.Reflection.Types.term
                                            (Prims.list U_zero FStar.Stubs.Reflection.V2.Data.argv)))
                                          ;; def=Pulse.JoinComp.fst(49,8-49,44); use=Pulse.JoinComp.fst(49,8-49,44)
                                          (= (FStar.Reflection.V2.Collect.collect_app_ln @x15) @x16))
                                         ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                         (forall ((@x17 Term))
                                          (! (implies
                                            (HasType @x17 FStar.Stubs.Reflection.Types.term)
                                            ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                            (forall ((@x18 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x18
                                                 (Prims.list
                                                  U_zero
                                                  FStar.Stubs.Reflection.V2.Data.argv))
                                                ;; def=Pulse.JoinComp.fst(49,8-49,16); use=Pulse.JoinComp.fst(49,8-49,16)
                                                (=
                                                 @x16
                                                 (FStar.Pervasives.Native.Mktuple2
                                                  U_zero
                                                  U_zero
                                                  FStar.Stubs.Reflection.Types.term
                                                  (Prims.list
                                                   U_zero
                                                   FStar.Stubs.Reflection.V2.Data.argv)
                                                  @x17
                                                  @x18)))
                                               ;; def=Pulse.JoinComp.fst(38,1-90,31); use=Pulse.JoinComp.fst(38,1-90,31)
                                               (forall ((@x19 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x19
                                                    (Prims.pure_post U_zero Pulse.Syntax.Base.term))
                                                   ;; def=Prims.fst(368,29-368,90); use=Pulse.JoinComp.fst(46,58-66,39)
                                                   (forall ((@x20 Term))
                                                    (! ;; def=Prims.fst(368,86-368,89); use=Pulse.JoinComp.fst(46,58-66,39)
                                                     (Valid
                                                      ;; def=Prims.fst(368,86-368,89); use=Pulse.JoinComp.fst(46,58-66,39)
                                                      (ApplyTT @x19 @x20))
                                                     :pattern ((ApplyTT @x19 @x20))
                                                     :qid @query.32)))
                                                  ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                                  (forall ((@x20 Term))
                                                   (! (implies
                                                     (HasType @x20 FStar.Stubs.Reflection.Types.fv)
                                                     ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                                     (forall ((@x21 Term))
                                                      (! (implies
                                                        (HasType
                                                         @x21
                                                         FStar.Stubs.Reflection.Types.universe)
                                                        ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                                        (forall ((@x22 Term))
                                                         (! (implies
                                                           (HasType
                                                            @x22
                                                            FStar.Stubs.Reflection.Types.term)
                                                           ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                                           (forall ((@x23 Term))
                                                            (! (implies
                                                              (HasType
                                                               @x23
                                                               FStar.Stubs.Reflection.Types.term)
                                                              ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                                              (forall ((@x24 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x24
                                                                   FStar.Stubs.Reflection.Types.term)
                                                                  ;; def=Pulse.JoinComp.fst(50,10-51,80); use=Pulse.JoinComp.fst(50,10-51,80)
                                                                  (=
                                                                   (FStar.Pervasives.Native.Mktuple2
                                                                    U_zero
                                                                    U_zero
                                                                    FStar.Stubs.Reflection.V2.Data.term_view
                                                                    (Prims.list
                                                                     U_zero
                                                                     (FStar.Pervasives.Native.tuple2
                                                                      U_zero
                                                                      U_zero
                                                                      FStar.Stubs.Reflection.Types.term
                                                                      FStar.Stubs.Reflection.V2.Data.aqualv))
                                                                    (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                                                                     @x17)
                                                                    @x18)
                                                                   (FStar.Pervasives.Native.Mktuple2
                                                                    U_zero
                                                                    U_zero
                                                                    FStar.Stubs.Reflection.V2.Data.term_view
                                                                    (Prims.list
                                                                     U_zero
                                                                     (FStar.Pervasives.Native.tuple2
                                                                      U_zero
                                                                      U_zero
                                                                      FStar.Stubs.Reflection.Types.term
                                                                      FStar.Stubs.Reflection.V2.Data.aqualv))
                                                                    (FStar.Stubs.Reflection.V2.Data.Tv_UInst
                                                                     @x20
                                                                     (Prims.Cons
                                                                      U_zero
                                                                      FStar.Stubs.Reflection.Types.universe
                                                                      @x21
                                                                      (Prims.Nil
                                                                       U_zero
                                                                       FStar.Stubs.Reflection.Types.universe)))
                                                                    (Prims.Cons
                                                                     U_zero
                                                                     (FStar.Pervasives.Native.tuple2
                                                                      U_zero
                                                                      U_zero
                                                                      FStar.Stubs.Reflection.Types.term
                                                                      FStar.Stubs.Reflection.V2.Data.aqualv)
                                                                     (FStar.Pervasives.Native.Mktuple2
                                                                      U_zero
                                                                      U_zero
                                                                      FStar.Stubs.Reflection.Types.term
                                                                      FStar.Stubs.Reflection.V2.Data.aqualv
                                                                      @x22
                                                                      FStar.Stubs.Reflection.V2.Data.Q_Implicit@tok)
                                                                     (Prims.Cons
                                                                      U_zero
                                                                      (FStar.Pervasives.Native.tuple2
                                                                       U_zero
                                                                       U_zero
                                                                       FStar.Stubs.Reflection.Types.term
                                                                       FStar.Stubs.Reflection.V2.Data.aqualv)
                                                                      (FStar.Pervasives.Native.Mktuple2
                                                                       U_zero
                                                                       U_zero
                                                                       FStar.Stubs.Reflection.Types.term
                                                                       FStar.Stubs.Reflection.V2.Data.aqualv
                                                                       @x23
                                                                       FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok)
                                                                      (Prims.Cons
                                                                       U_zero
                                                                       (FStar.Pervasives.Native.tuple2
                                                                        U_zero
                                                                        U_zero
                                                                        FStar.Stubs.Reflection.Types.term
                                                                        FStar.Stubs.Reflection.V2.Data.aqualv)
                                                                       (FStar.Pervasives.Native.Mktuple2
                                                                        U_zero
                                                                        U_zero
                                                                        FStar.Stubs.Reflection.Types.term
                                                                        FStar.Stubs.Reflection.V2.Data.aqualv
                                                                        @x24
                                                                        FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok)
                                                                       (Prims.Nil
                                                                        U_zero
                                                                        (FStar.Pervasives.Native.tuple2
                                                                         U_zero
                                                                         U_zero
                                                                         FStar.Stubs.Reflection.Types.term
                                                                         FStar.Stubs.Reflection.V2.Data.aqualv))))))))
                                                                 ;; def=Prims.fst(427,77-427,89); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                 (and
                                                                  ;; def=Prims.fst(90,23-90,30); use=FStar.Stubs.Reflection.Types.fsti(37,21-37,32)
                                                                  (or
                                                                   label_5
                                                                   ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                   (Valid
                                                                    ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                    (Prims.hasEq
                                                                     U_zero
                                                                     (Prims.list U_zero Prims.string))))
                                                                  ;; def=Prims.fst(322,2-322,58); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                  (forall ((@x25 Term))
                                                                   (! (implies
                                                                     (and
                                                                      (HasType @x25 Prims.eqtype)
                                                                      ;; def=Prims.fst(322,26-322,41); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                      (=
                                                                       @x25
                                                                       (Prims.list
                                                                        U_zero
                                                                        Prims.string)))
                                                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                     (forall ((@x26 Term))
                                                                      (! (implies
                                                                        (and
                                                                         (HasType @x26 Prims.bool)
                                                                         ;; def=Pulse.JoinComp.fst(52,9-52,44); use=Pulse.JoinComp.fst(52,9-52,44)
                                                                         (=
                                                                          (Prims.op_Equality
                                                                           (Prims.list
                                                                            U_zero
                                                                            Prims.string)
                                                                           (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                                                                            @x20)
                                                                           (Pulse.Typing.rewrites_to_p_lid
                                                                            Dummy_value))
                                                                          @x26))
                                                                        ;; def=Pulse.JoinComp.fst(38,1-90,31); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                        (forall ((@x27 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType
                                                                             @x27
                                                                             (Prims.pure_post
                                                                              U_zero
                                                                              Pulse.Syntax.Base.term))
                                                                            ;; def=Prims.fst(368,29-368,90); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                            (forall ((@x28 Term))
                                                                             (! ;; def=Prims.fst(368,86-368,89); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                              (Valid
                                                                               ;; def=Prims.fst(368,86-368,89); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                               (ApplyTT @x27 @x28))
                                                                              :pattern
                                                                               ((ApplyTT @x27 @x28))
                                                                              :qid @query.41))
                                                                            ;; def=Pulse.JoinComp.fst(52,9-52,44); use=Pulse.JoinComp.fst(52,9-52,44)
                                                                            (=
                                                                             (Prims.op_Equality
                                                                              (Prims.list
                                                                               U_zero
                                                                               Prims.string)
                                                                              (FStar.Stubs.Reflection.V2.Builtins.inspect_fv
                                                                               @x20)
                                                                              (Pulse.Typing.rewrites_to_p_lid
                                                                               Dummy_value))
                                                                             (BoxBool true)))
                                                                           ;; def=Pulse.JoinComp.fst(38,1-90,31); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                           (forall ((@x28 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x28
                                                                                (Prims.pure_post
                                                                                 U_zero
                                                                                 Pulse.Syntax.Base.term))
                                                                               ;; def=Prims.fst(368,29-368,90); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                               (forall ((@x29 Term))
                                                                                (! ;; def=Prims.fst(368,86-368,89); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                                 (Valid
                                                                                  ;; def=Prims.fst(368,86-368,89); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                                  (ApplyTT @x28 @x29))
                                                                                 :pattern
                                                                                  ((ApplyTT
                                                                                    @x28
                                                                                    @x29))
                                                                                 :qid @query.43)))
                                                                              ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                              (forall ((@x29 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x29
                                                                                   FStar.Stubs.Reflection.Types.namedv)
                                                                                  ;; def=Pulse.JoinComp.fst(54,14-55,19); use=Pulse.JoinComp.fst(54,14-55,19)
                                                                                  (=
                                                                                   (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                                                                                    @x23)
                                                                                   (FStar.Stubs.Reflection.V2.Data.Tv_Var
                                                                                    @x29)))
                                                                                 ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(46,58-66,39)
                                                                                 (forall
                                                                                   ((@x30 Term))
                                                                                  (! (implies
                                                                                    (and
                                                                                     (HasType
                                                                                      @x30
                                                                                      (Tm_refine_e4b0dea445436ebe9a1ae62a48e7a26a
                                                                                       @x29))
                                                                                     ;; def=Pulse.JoinComp.fst(56,14-56,36); use=Pulse.JoinComp.fst(56,14-56,36)
                                                                                     (=
                                                                                      (FStar.Stubs.Reflection.V2.Builtins.inspect_namedv
                                                                                       @x29)
                                                                                      @x30))
                                                                                    ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(57,16-57,20)
                                                                                    (or
                                                                                     label_6
                                                                                     ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(57,16-57,20)
                                                                                     (Valid
                                                                                      ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(57,16-57,20)
                                                                                      (Prims.hasEq
                                                                                       U_zero
                                                                                       Prims.nat))))
                                                                                   :qid @query.45)))
                                                                                :qid @query.44)))
                                                                             :qid @query.42)))
                                                                          :qid @query.40)))
                                                                       :qid @query.39)))
                                                                    :qid @query.38))))
                                                                :qid @query.37)))
                                                             :qid @query.36)))
                                                          :qid @query.35)))
                                                       :qid @query.34)))
                                                    :qid @query.33)))
                                                 :qid @query.31)))
                                              :qid @query.30)))
                                           :qid @query.29)))
                                        :qid @query.28)))
                                     :qid @query.27)))
                                  :qid @query.26)))
                               :qid @query.25)))
                            :qid @query.23)))
                         :qid @query.22))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.JoinComp.fst(38,1-90,31)
                       (forall ((@x10 Term))
                        (! (implies
                          (HasType @x10 Non_total_Tm_arrow_a940fd7b5717c10c02d7c554cd1bd31a)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType @x11 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                              ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                              (forall ((@x12 Term))
                               (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                (Valid
                                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                 (ApplyTT @x11 @x12))
                                :pattern ((ApplyTT @x11 @x12))
                                :qid @query.48))
                              ;; def=Pulse.JoinComp.fst(46,6-66,39); use=Pulse.JoinComp.fst(46,6-66,39)
                              (= (Tm_abs_Pulse.JoinComp_183 @x0) @x10))
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType @x12 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                 ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                 (forall ((@x13 Term))
                                  (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                   (Valid
                                    ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                    (ApplyTT @x12 @x13))
                                   :pattern ((ApplyTT @x12 @x13))
                                   :qid @query.50)))
                                ;; def=Prims.fst(427,77-427,89); use=Pulse.JoinComp.fst(38,1-90,31)
                                (and
                                 (implies
                                  ;; def=Pulse.JoinComp.fst(36,35-90,31); use=Pulse.JoinComp.fst(69,2-90,31)
                                  (and
                                   ;; def=Pulse.JoinComp.fst(36,35-36,38); use=Pulse.JoinComp.fst(69,8-69,11)
                                   (not
                                    ;; def=Pulse.JoinComp.fst(36,35-36,38); use=Pulse.JoinComp.fst(69,8-69,11)
                                    (BoxBool_proj_0
                                     (Prims.uu___is_Nil U_zero Pulse.Typing.Env.binding @x3)))
                                   ;; def=Pulse.JoinComp.fst(69,2-90,31); use=Pulse.JoinComp.fst(69,2-90,31)
                                   (not
                                    ;; def=Pulse.JoinComp.fst(69,2-90,31); use=Pulse.JoinComp.fst(69,2-90,31)
                                    (and
                                     (BoxBool_proj_0
                                      (Prims.uu___is_Cons U_zero Pulse.Typing.Env.binding @x3))
                                     (BoxBool_proj_0
                                      (Pulse.Typing.Env.uu___is_BindingVar
                                       (Prims.__proj__Cons__item__hd
                                        U_zero
                                        Pulse.Typing.Env.binding
                                        @x3)))))
                                   ;; def=Pulse.JoinComp.fst(36,35-36,38); use=Pulse.JoinComp.fst(69,8-69,11)
                                   (not
                                    ;; def=Pulse.JoinComp.fst(36,35-36,38); use=Pulse.JoinComp.fst(69,8-69,11)
                                    (BoxBool_proj_0
                                     (Prims.uu___is_Cons U_zero Pulse.Typing.Env.binding @x3))))
                                  label_7)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType @x13 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                     ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                     (forall ((@x14 Term))
                                      (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                       (Valid
                                        ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                        (ApplyTT @x13 @x14))
                                       :pattern ((ApplyTT @x13 @x14))
                                       :qid @query.52))
                                     ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=Pulse.JoinComp.fst(38,1-90,31)
                                     (not
                                      ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.JoinComp.fst(38,1-90,31)
                                      (BoxBool_proj_0
                                       (Prims.uu___is_Nil U_zero Pulse.Typing.Env.binding @x3))))
                                    (forall ((@x14 Term))
                                     (! (implies
                                       (and
                                        (HasType @x14 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                        ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                        (forall ((@x15 Term))
                                         (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                          (Valid
                                           ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                           (ApplyTT @x14 @x15))
                                          :pattern ((ApplyTT @x14 @x15))
                                          :qid @query.54))
                                        (BoxBool_proj_0
                                         (Prims.uu___is_Cons U_zero Pulse.Typing.Env.binding @x3))
                                        (BoxBool_proj_0
                                         (Pulse.Typing.Env.uu___is_BindingVar
                                          (Prims.__proj__Cons__item__hd
                                           U_zero
                                           Pulse.Typing.Env.binding
                                           @x3))))
                                       ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(38,1-90,31)
                                       (forall ((@x15 Term))
                                        (! (implies
                                          (HasType @x15 Pulse.Syntax.Base.ppname)
                                          ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(38,1-90,31)
                                          (forall ((@x16 Term))
                                           (! (implies
                                             (HasType @x16 Pulse.Syntax.Base.var)
                                             ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(38,1-90,31)
                                             (forall ((@x17 Term))
                                              (! (implies
                                                (HasType @x17 Pulse.Syntax.Base.typ)
                                                ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(38,1-90,31)
                                                (forall ((@x18 Term))
                                                 (! (implies
                                                   (HasType
                                                    @x18
                                                    (Prims.list U_zero Pulse.Typing.Env.binding))
                                                   (forall ((@x19 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType
                                                        @x19
                                                        Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                       (forall ((@x20 Term))
                                                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                         (Valid
                                                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                          (ApplyTT @x19 @x20))
                                                         :pattern ((ApplyTT @x19 @x20))
                                                         :qid @query.60))
                                                       ;; def=Pulse.JoinComp.fst(36,35-71,29); use=Pulse.JoinComp.fst(69,8-71,29)
                                                       (=
                                                        @x3
                                                        (Prims.Cons
                                                         U_zero
                                                         Pulse.Typing.Env.binding
                                                         (Pulse.Typing.Env.BindingVar
                                                          (Pulse.Typing.Env.Mkvar_binding
                                                           @x15
                                                           @x16
                                                           @x17))
                                                         @x18)))
                                                      (forall ((@x20 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x20
                                                           Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                          ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                          (forall ((@x21 Term))
                                                           (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                            (Valid
                                                             ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                             (ApplyTT @x20 @x21))
                                                            :pattern ((ApplyTT @x20 @x21))
                                                            :qid @query.62)))
                                                         ;; def=Prims.fst(427,77-427,89); use=Pulse.JoinComp.fst(38,1-90,31)
                                                         (and
                                                          ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(72,7-72,8)
                                                          (or
                                                           label_8
                                                           ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(72,7-72,8)
                                                           (Valid
                                                            ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(72,7-72,8)
                                                            (Prims.hasEq U_zero Prims.nat)))
                                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.JoinComp.fst(38,1-90,31)
                                                          (forall ((@x21 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x21 (Tm_type U_zero))
                                                              ;; def=Prims.fst(556,31-556,32); use=Pulse.JoinComp.fst(38,1-90,31)
                                                              (= Prims.nat @x21))
                                                             ;; def=Prims.fst(419,66-419,102); use=Pulse.JoinComp.fst(38,1-90,31)
                                                             (forall ((@x22 Term))
                                                              (! (implies
                                                                (HasType @x22 Prims.bool)
                                                                (forall ((@x23 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType
                                                                     @x23
                                                                     Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                    ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                    (forall ((@x24 Term))
                                                                     (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                      (Valid
                                                                       ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                       (ApplyTT @x23 @x24))
                                                                      :pattern ((ApplyTT @x23 @x24))
                                                                      :qid @query.66))
                                                                    ;; def=Pulse.JoinComp.fst(72,7-72,16); use=Pulse.JoinComp.fst(72,7-72,16)
                                                                    (=
                                                                     (Prims.op_Equality
                                                                      Prims.nat
                                                                      @x16
                                                                      @x0)
                                                                     @x22))
                                                                   (forall ((@x24 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType
                                                                        @x24
                                                                        Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                       (forall ((@x25 Term))
                                                                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                         (Valid
                                                                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                          (ApplyTT @x24 @x25))
                                                                         :pattern
                                                                          ((ApplyTT @x24 @x25))
                                                                         :qid @query.68)))
                                                                      (forall ((@x25 Term))
                                                                       (! (implies
                                                                         (and
                                                                          (HasType
                                                                           @x25
                                                                           Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                          ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                          (forall ((@x26 Term))
                                                                           (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                            (Valid
                                                                             ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                             (ApplyTT @x25 @x26))
                                                                            :pattern
                                                                             ((ApplyTT @x25 @x26))
                                                                            :qid @query.70))
                                                                          ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                          (not
                                                                           ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                           (=
                                                                            (Prims.op_Equality
                                                                             Prims.nat
                                                                             @x16
                                                                             @x0)
                                                                            (BoxBool true))))
                                                                         ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                         (forall ((@x26 Term))
                                                                          (! (implies
                                                                            (HasType @x26 Prims.bool)
                                                                            (forall ((@x27 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x27
                                                                                 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                (forall
                                                                                  ((@x28 Term))
                                                                                 (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                  (Valid
                                                                                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                   (ApplyTT
                                                                                    @x27
                                                                                    @x28))
                                                                                  :pattern
                                                                                   ((ApplyTT
                                                                                     @x27
                                                                                     @x28))
                                                                                  :qid @query.73))
                                                                                ;; def=Pulse.JoinComp.fst(72,7-88,5); use=Pulse.JoinComp.fst(72,7-88,5)
                                                                                (=
                                                                                 (Prims.op_Equality
                                                                                  Prims.nat
                                                                                  @x16
                                                                                  @x0)
                                                                                 @x26))
                                                                               (forall ((@x28 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x28
                                                                                    Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                   (forall
                                                                                     ((@x29 Term))
                                                                                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                     (Valid
                                                                                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                      (ApplyTT
                                                                                       @x28
                                                                                       @x29))
                                                                                     :pattern
                                                                                      ((ApplyTT
                                                                                        @x28
                                                                                        @x29))
                                                                                     :qid @query.75)))
                                                                                  ;; def=Prims.fst(427,77-427,89); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                  (and
                                                                                   ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(74,12-74,13)
                                                                                   (or
                                                                                    label_9
                                                                                    ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(74,12-74,13)
                                                                                    (Valid
                                                                                     ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(74,12-74,13)
                                                                                     (Prims.hasEq
                                                                                      U_zero
                                                                                      Pulse.Syntax.Base.var)))
                                                                                   ;; def=Prims.fst(419,66-419,102); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                   (forall
                                                                                     ((@x29 Term))
                                                                                    (! (implies
                                                                                      (and
                                                                                       (HasType
                                                                                        @x29
                                                                                        (Tm_type
                                                                                         U_zero))
                                                                                       ;; def=FStar.Set.fsti(29,10-29,11); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                       (=
                                                                                        Pulse.Syntax.Base.var
                                                                                        @x29))
                                                                                      ;; def=Prims.fst(419,66-419,102); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                      (forall
                                                                                        ((@x30 Term))
                                                                                       (! (implies
                                                                                         (HasType
                                                                                          @x30
                                                                                          Prims.bool)
                                                                                         (forall
                                                                                           ((@x31
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x31
                                                                                              Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                             (forall
                                                                                               ((@x32
                                                                                                 Term))
                                                                                              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                               (Valid
                                                                                                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                (ApplyTT
                                                                                                 @x31
                                                                                                 @x32))
                                                                                               :pattern
                                                                                                ((ApplyTT
                                                                                                  @x31
                                                                                                  @x32))
                                                                                               :qid
                                                                                                @query.79))
                                                                                             ;; def=Pulse.JoinComp.fst(74,12-74,29); use=Pulse.JoinComp.fst(74,12-74,29)
                                                                                             (=
                                                                                              (FStar.Set.mem
                                                                                               Pulse.Syntax.Base.var
                                                                                               @x16
                                                                                               @x1)
                                                                                              @x30))
                                                                                            (forall
                                                                                              ((@x32
                                                                                                Term))
                                                                                             (! (implies
                                                                                               (and
                                                                                                (HasType
                                                                                                 @x32
                                                                                                 Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                                ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                (forall
                                                                                                  ((@x33
                                                                                                    Term))
                                                                                                 (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                  (Valid
                                                                                                   ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                   (ApplyTT
                                                                                                    @x32
                                                                                                    @x33))
                                                                                                  :pattern
                                                                                                   ((ApplyTT
                                                                                                     @x32
                                                                                                     @x33))
                                                                                                  :qid
                                                                                                   @query.81)))
                                                                                               (forall
                                                                                                 ((@x33
                                                                                                   Term))
                                                                                                (! (implies
                                                                                                  (and
                                                                                                   (HasType
                                                                                                    @x33
                                                                                                    Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                                   ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                   (forall
                                                                                                     ((@x34
                                                                                                       Term))
                                                                                                    (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                     (Valid
                                                                                                      ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                      (ApplyTT
                                                                                                       @x33
                                                                                                       @x34))
                                                                                                     :pattern
                                                                                                      ((ApplyTT
                                                                                                        @x33
                                                                                                        @x34))
                                                                                                     :qid
                                                                                                      @query.83))
                                                                                                   ;; def=FStar.Tactics.Effect.fsti(74,17-74,22); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                   (not
                                                                                                    ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                    (=
                                                                                                     (FStar.Set.mem
                                                                                                      Pulse.Syntax.Base.var
                                                                                                      @x16
                                                                                                      @x1)
                                                                                                     (BoxBool
                                                                                                      true))))
                                                                                                  ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                  (forall
                                                                                                    ((@x34
                                                                                                      Term))
                                                                                                   (! (implies
                                                                                                     (HasType
                                                                                                      @x34
                                                                                                      Prims.bool)
                                                                                                     (forall
                                                                                                       ((@x35
                                                                                                         Term))
                                                                                                      (! (implies
                                                                                                        (and
                                                                                                         (HasType
                                                                                                          @x35
                                                                                                          Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                                         ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                         (forall
                                                                                                           ((@x36
                                                                                                             Term))
                                                                                                          (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                           (Valid
                                                                                                            ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                            (ApplyTT
                                                                                                             @x35
                                                                                                             @x36))
                                                                                                           :pattern
                                                                                                            ((ApplyTT
                                                                                                              @x35
                                                                                                              @x36))
                                                                                                           :qid
                                                                                                            @query.86))
                                                                                                         ;; def=Pulse.JoinComp.fst(74,12-88,5); use=Pulse.JoinComp.fst(74,12-88,5)
                                                                                                         (=
                                                                                                          (FStar.Set.mem
                                                                                                           Pulse.Syntax.Base.var
                                                                                                           @x16
                                                                                                           @x1)
                                                                                                          @x34))
                                                                                                        (forall
                                                                                                          ((@x36
                                                                                                            Term))
                                                                                                         (! (implies
                                                                                                           (and
                                                                                                            (HasType
                                                                                                             @x36
                                                                                                             Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                                            ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                            (forall
                                                                                                              ((@x37
                                                                                                                Term))
                                                                                                             (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                              (Valid
                                                                                                               ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                               (ApplyTT
                                                                                                                @x36
                                                                                                                @x37))
                                                                                                              :pattern
                                                                                                               ((ApplyTT
                                                                                                                 @x36
                                                                                                                 @x37))
                                                                                                              :qid
                                                                                                               @query.88)))
                                                                                                           (forall
                                                                                                             ((@x37
                                                                                                               Term))
                                                                                                            (! (implies
                                                                                                              (and
                                                                                                               (HasType
                                                                                                                @x37
                                                                                                                Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                                               ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                               (forall
                                                                                                                 ((@x38
                                                                                                                   Term))
                                                                                                                (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                 (Valid
                                                                                                                  ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                  (ApplyTT
                                                                                                                   @x37
                                                                                                                   @x38))
                                                                                                                 :pattern
                                                                                                                  ((ApplyTT
                                                                                                                    @x37
                                                                                                                    @x38))
                                                                                                                 :qid
                                                                                                                  @query.90))
                                                                                                               (BoxBool_proj_0
                                                                                                                (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_App
                                                                                                                 (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                                                                                                                  @x17)))
                                                                                                               (BoxBool_proj_0
                                                                                                                (FStar.Stubs.Reflection.V2.Data.uu___is_Q_Explicit
                                                                                                                 (FStar.Pervasives.Native.__proj__Mktuple2__item___2
                                                                                                                  U_zero
                                                                                                                  U_zero
                                                                                                                  FStar.Stubs.Reflection.Types.term
                                                                                                                  FStar.Stubs.Reflection.V2.Data.aqualv
                                                                                                                  (FStar.Stubs.Reflection.V2.Data.__proj__Tv_App__item__a
                                                                                                                   (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                                                                                                                    @x17))))))
                                                                                                              ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                              (forall
                                                                                                                ((@x38
                                                                                                                  Term))
                                                                                                               (! (implies
                                                                                                                 (HasType
                                                                                                                  @x38
                                                                                                                  FStar.Stubs.Reflection.Types.term)
                                                                                                                 ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                 (forall
                                                                                                                   ((@x39
                                                                                                                     Term))
                                                                                                                  (! (implies
                                                                                                                    (HasType
                                                                                                                     @x39
                                                                                                                     FStar.Stubs.Reflection.Types.term)
                                                                                                                    (forall
                                                                                                                      ((@x40
                                                                                                                        Term))
                                                                                                                     (! (implies
                                                                                                                       (and
                                                                                                                        (HasType
                                                                                                                         @x40
                                                                                                                         Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                                                        ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                        (forall
                                                                                                                          ((@x41
                                                                                                                            Term))
                                                                                                                         (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                          (Valid
                                                                                                                           ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                           (ApplyTT
                                                                                                                            @x40
                                                                                                                            @x41))
                                                                                                                          :pattern
                                                                                                                           ((ApplyTT
                                                                                                                             @x40
                                                                                                                             @x41))
                                                                                                                          :qid
                                                                                                                           @query.94))
                                                                                                                        ;; def=Pulse.JoinComp.fst(78,12-79,33); use=Pulse.JoinComp.fst(78,12-79,33)
                                                                                                                        (=
                                                                                                                         (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                                                                                                                          @x17)
                                                                                                                         (FStar.Stubs.Reflection.V2.Data.Tv_App
                                                                                                                          @x38
                                                                                                                          (FStar.Pervasives.Native.Mktuple2
                                                                                                                           U_zero
                                                                                                                           U_zero
                                                                                                                           FStar.Stubs.Reflection.Types.term
                                                                                                                           FStar.Stubs.Reflection.V2.Data.aqualv
                                                                                                                           @x39
                                                                                                                           FStar.Stubs.Reflection.V2.Data.Q_Explicit@tok))))
                                                                                                                       (forall
                                                                                                                         ((@x41
                                                                                                                           Term))
                                                                                                                        (! (implies
                                                                                                                          (and
                                                                                                                           (HasType
                                                                                                                            @x41
                                                                                                                            Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                                                           ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                           (forall
                                                                                                                             ((@x42
                                                                                                                               Term))
                                                                                                                            (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                             (Valid
                                                                                                                              ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                              (ApplyTT
                                                                                                                               @x41
                                                                                                                               @x42))
                                                                                                                             :pattern
                                                                                                                              ((ApplyTT
                                                                                                                                @x41
                                                                                                                                @x42))
                                                                                                                             :qid
                                                                                                                              @query.96)))
                                                                                                                          (forall
                                                                                                                            ((@x42
                                                                                                                              Term))
                                                                                                                           (! (implies
                                                                                                                             (and
                                                                                                                              (HasType
                                                                                                                               @x42
                                                                                                                               Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                                                              ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                              (forall
                                                                                                                                ((@x43
                                                                                                                                  Term))
                                                                                                                               (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                                (Valid
                                                                                                                                 ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                                 (ApplyTT
                                                                                                                                  @x42
                                                                                                                                  @x43))
                                                                                                                                :pattern
                                                                                                                                 ((ApplyTT
                                                                                                                                   @x42
                                                                                                                                   @x43))
                                                                                                                                :qid
                                                                                                                                 @query.98))
                                                                                                                              ;; def=FStar.Tactics.Effect.fsti(71,77-71,78); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                              (BoxBool_proj_0
                                                                                                                               (FStar.Stubs.Reflection.V2.Data.uu___is_Tv_FVar
                                                                                                                                (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                                                                                                                                 @x38))))
                                                                                                                             ;; def=FStar.Tactics.Effect.fsti(98,26-98,51); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                             (forall
                                                                                                                               ((@x43
                                                                                                                                 Term))
                                                                                                                              (! (implies
                                                                                                                                (HasType
                                                                                                                                 @x43
                                                                                                                                 FStar.Stubs.Reflection.Types.fv)
                                                                                                                                (forall
                                                                                                                                  ((@x44
                                                                                                                                    Term))
                                                                                                                                 (! (implies
                                                                                                                                   (and
                                                                                                                                    (HasType
                                                                                                                                     @x44
                                                                                                                                     Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                                                                    ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                                    (forall
                                                                                                                                      ((@x45
                                                                                                                                        Term))
                                                                                                                                     (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                                      (Valid
                                                                                                                                       ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                                       (ApplyTT
                                                                                                                                        @x44
                                                                                                                                        @x45))
                                                                                                                                      :pattern
                                                                                                                                       ((ApplyTT
                                                                                                                                         @x44
                                                                                                                                         @x45))
                                                                                                                                      :qid
                                                                                                                                       @query.101))
                                                                                                                                    ;; def=Pulse.JoinComp.fst(80,14-81,20); use=Pulse.JoinComp.fst(80,14-81,20)
                                                                                                                                    (=
                                                                                                                                     (FStar.Stubs.Reflection.V2.Builtins.inspect_ln
                                                                                                                                      @x38)
                                                                                                                                     (FStar.Stubs.Reflection.V2.Data.Tv_FVar
                                                                                                                                      @x43)))
                                                                                                                                   (forall
                                                                                                                                     ((@x45
                                                                                                                                       Term))
                                                                                                                                    (! (implies
                                                                                                                                      (and
                                                                                                                                       (HasType
                                                                                                                                        @x45
                                                                                                                                        Tm_arrow_1a8ebd600b12b1dc3f802088a8517f15)
                                                                                                                                       ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                                       (forall
                                                                                                                                         ((@x46
                                                                                                                                           Term))
                                                                                                                                        (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                                         (Valid
                                                                                                                                          ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.JoinComp.fst(38,1-90,31)
                                                                                                                                          (ApplyTT
                                                                                                                                           @x45
                                                                                                                                           @x46))
                                                                                                                                         :pattern
                                                                                                                                          ((ApplyTT
                                                                                                                                            @x45
                                                                                                                                            @x46))
                                                                                                                                         :qid
                                                                                                                                          @query.103)))
                                                                                                                                      ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(82,31-82,40)
                                                                                                                                      (or
                                                                                                                                       label_10
                                                                                                                                       ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(82,31-82,40)
                                                                                                                                       (Valid
                                                                                                                                        ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(82,31-82,40)
                                                                                                                                        (Prims.hasEq
                                                                                                                                         U_zero
                                                                                                                                         (Prims.list
                                                                                                                                          U_zero
                                                                                                                                          Prims.string)))))
                                                                                                                                     :qid
                                                                                                                                      @query.102)))
                                                                                                                                  :qid
                                                                                                                                   @query.100)))
                                                                                                                               :qid
                                                                                                                                @query.99)))
                                                                                                                            :qid
                                                                                                                             @query.97)))
                                                                                                                         :qid
                                                                                                                          @query.95)))
                                                                                                                      :qid
                                                                                                                       @query.93)))
                                                                                                                   :qid
                                                                                                                    @query.92)))
                                                                                                                :qid
                                                                                                                 @query.91)))
                                                                                                             :qid
                                                                                                              @query.89)))
                                                                                                          :qid
                                                                                                           @query.87)))
                                                                                                       :qid
                                                                                                        @query.85)))
                                                                                                    :qid
                                                                                                     @query.84)))
                                                                                                 :qid
                                                                                                  @query.82)))
                                                                                              :qid
                                                                                               @query.80)))
                                                                                           :qid
                                                                                            @query.78)))
                                                                                        :qid
                                                                                         @query.77)))
                                                                                     :qid @query.76))))
                                                                                 :qid @query.74)))
                                                                              :qid @query.72)))
                                                                           :qid @query.71)))
                                                                        :qid @query.69)))
                                                                     :qid @query.67)))
                                                                  :qid @query.65)))
                                                               :qid @query.64)))
                                                            :qid @query.63))))
                                                        :qid @query.61)))
                                                     :qid @query.59)))
                                                  :qid @query.58)))
                                               :qid @query.57)))
                                            :qid @query.56)))
                                         :qid @query.55)))
                                      :qid @query.53)))
                                   :qid @query.51))))
                               :qid @query.49)))
                            :qid @query.47)))
                         :qid @query.46))))
                     :qid @query.20)))
                  :qid @query.18)))
               :qid @query.17))))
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

; QUERY ID: (Pulse.JoinComp.close_post, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (x_ret: Prims.nat).
;   (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;   Prims.hasEq Pulse.Syntax.Base.var
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec close_post’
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
   ;; def=Pulse.JoinComp.fst(36,0-90,31); use=Pulse.JoinComp.fst(36,0-90,31)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 Prims.nat)
      ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(74,19-74,22)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(74,19-74,22)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(74,19-74,22)
        (Prims.hasEq U_zero Pulse.Syntax.Base.var))))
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

; QUERY ID: (Pulse.JoinComp.close_post, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; uu___1 : Pulse.Typing.Env.env_bindings (Pulse.Typing.Env.env_bindings)
(declare-fun x_03e4a955386b4b7921f90aae3bc1f615_0 () Term)
; binder_x_03e4a955386b4b7921f90aae3bc1f615_0
;;; Fact-ids: 
(assert
 (! (HasType x_03e4a955386b4b7921f90aae3bc1f615_0 Pulse.Typing.Env.env_bindings)
  :named binder_x_03e4a955386b4b7921f90aae3bc1f615_0))
(declare-fun Tm_refine_cf73fca3837e96a0949640ccccac8efa () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_cf73fca3837e96a0949640ccccac8efa (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_cf73fca3837e96a0949640ccccac8efa))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_cf73fca3837e96a0949640ccccac8efa)
     (and
      (HasTypeFuel @u0 @x1 Pulse.Typing.Env.env_bindings)
      ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
      ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
      (Valid
       ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
       (Prims.precedes
        U_zero
        U_zero
        Pulse.Typing.Env.env_bindings
        Pulse.Typing.Env.env_bindings
        @x1
        x_03e4a955386b4b7921f90aae3bc1f615_0))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_cf73fca3837e96a0949640ccccac8efa))
    :qid refinement_interpretation_Tm_refine_cf73fca3837e96a0949640ccccac8efa))
  :named refinement_interpretation_Tm_refine_cf73fca3837e96a0949640ccccac8efa))
; haseq for Tm_refine_cf73fca3837e96a0949640ccccac8efa
;;; Fact-ids: 
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_cf73fca3837e96a0949640ccccac8efa))
   (Valid (Prims.hasEq U_zero Pulse.Typing.Env.env_bindings)))
  :named haseqTm_refine_cf73fca3837e96a0949640ccccac8efa))
(declare-fun Pulse.JoinComp.bindings_var_dom (Term) Term)

; _: _: env_bindings{_ << _} -> Set.set var
(declare-fun Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e () Term)
; kinding_Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e (Tm_type U_zero))
  :named kinding_Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(92,43-95,34); use=Pulse.JoinComp.fst(92,43-95,34)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e))
    :qid Pulse.JoinComp_pre_typing_Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e))
  :named Pulse.JoinComp_pre_typing_Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e))
; interpretation_Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(92,43-95,34); use=Pulse.JoinComp.fst(92,43-95,34)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e)
     (and
      ;; def=Pulse.JoinComp.fst(92,43-95,34); use=Pulse.JoinComp.fst(92,43-95,34)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 Tm_refine_cf73fca3837e96a0949640ccccac8efa)
         (HasType (ApplyTT @x0 @x1) (FStar.Set.set Pulse.Syntax.Base.var)))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.JoinComp_interpretation_Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e))
    :qid Pulse.JoinComp_interpretation_Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e))
  :named Pulse.JoinComp_interpretation_Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e))
(declare-fun Pulse.JoinComp.bindings_var_dom@tok () Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(92,8-92,24); use=Pulse.JoinComp.fst(92,8-92,24)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.JoinComp.bindings_var_dom@tok @x0) (Pulse.JoinComp.bindings_var_dom @x0))
    :pattern ((ApplyTT Pulse.JoinComp.bindings_var_dom@tok @x0))
    :qid token_correspondence_Pulse.JoinComp.bindings_var_dom))
  :named token_correspondence_Pulse.JoinComp.bindings_var_dom))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(92,8-92,24); use=Pulse.JoinComp.fst(92,8-92,24)
  (forall ((@x0 Term))
   (! (and
     (NoHoist
      @x0
      (HasType Pulse.JoinComp.bindings_var_dom@tok Tm_arrow_ab3b825e0b2aae90dc8e4ca286f9107e))
     ;; def=Pulse.JoinComp.fst(92,8-92,24); use=Pulse.JoinComp.fst(92,8-92,24)
     (forall ((@x1 Term))
      (! (= (ApplyTT Pulse.JoinComp.bindings_var_dom@tok @x1) (Pulse.JoinComp.bindings_var_dom @x1))
       :pattern ((Pulse.JoinComp.bindings_var_dom @x1))
       :qid function_token_typing_Pulse.JoinComp.bindings_var_dom.1)))
    :pattern ((ApplyTT @x0 Pulse.JoinComp.bindings_var_dom@tok))
    :qid function_token_typing_Pulse.JoinComp.bindings_var_dom))
  :named function_token_typing_Pulse.JoinComp.bindings_var_dom))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(92,8-92,24); use=Pulse.JoinComp.fst(92,8-92,24)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Tm_refine_cf73fca3837e96a0949640ccccac8efa)
     (HasType (Pulse.JoinComp.bindings_var_dom @x0) (FStar.Set.set Pulse.Syntax.Base.var)))
    :pattern ((Pulse.JoinComp.bindings_var_dom @x0))
    :qid typing_Pulse.JoinComp.bindings_var_dom))
  :named typing_Pulse.JoinComp.bindings_var_dom))
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq Pulse.Syntax.Base.var /\
; (forall (k: Prims.pure_post (FStar.Set.set Pulse.Syntax.Base.var)).
;     (forall (x: FStar.Set.set Pulse.Syntax.Base.var). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(Nil? _) /\ ~(Cons? _ && BindingVar? _.hd) /\ ~(Cons? _) ==> Prims.l_False) /\
;     (_ == [] ==> Prims.hasEq Pulse.Syntax.Base.var) /\
;     (~(Nil? _) ==>
;       (forall (b: Pulse.Syntax.Base.ppname)
;           (b: Pulse.Syntax.Base.var)
;           (b: Pulse.Syntax.Base.typ)
;           (b: Prims.list Pulse.Typing.Env.binding).
;           _ == Pulse.Typing.Env.BindingVar (Pulse.Typing.Env.Mkvar_binding b b b) :: b ==>
;           Prims.hasEq Pulse.Syntax.Base.var /\
;           (forall (any_result: Type0). Pulse.Syntax.Base.var == any_result ==> b << _)) /\
;       (~(Cons? _ && BindingVar? _.hd) ==>
;         (forall (b: Pulse.Typing.Env.binding) (b: Prims.list Pulse.Typing.Env.binding).
;             _ == b :: b ==> b << _))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec bindings_var_dom’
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
   ;; def=Prims.fst(427,77-427,89); use=Pulse.JoinComp.fst(92,57-95,34)
   (and
    ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(92,51-92,54)
    (or
     label_1
     ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(92,57-95,34)
     (Valid
      ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(92,57-95,34)
      (Prims.hasEq U_zero Pulse.Syntax.Base.var)))
    (forall ((@x0 Term))
     (! (implies
       (and
        (HasType @x0 (Prims.pure_post U_zero (FStar.Set.set Pulse.Syntax.Base.var)))
        ;; def=Prims.fst(368,29-368,90); use=Pulse.JoinComp.fst(92,57-95,34)
        (forall ((@x1 Term))
         (! ;; def=Prims.fst(368,86-368,89); use=Pulse.JoinComp.fst(92,57-95,34)
          (Valid
           ;; def=Prims.fst(368,86-368,89); use=Pulse.JoinComp.fst(92,57-95,34)
           (ApplyTT @x0 @x1))
          :pattern ((ApplyTT @x0 @x1))
          :qid @query.1)))
       ;; def=Prims.fst(427,77-427,89); use=Pulse.JoinComp.fst(92,57-95,34)
       (and
        (implies
         ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
         (and
          ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
          (not
           ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
           (BoxBool_proj_0
            (Prims.uu___is_Nil U_zero Pulse.Typing.Env.binding x_03e4a955386b4b7921f90aae3bc1f615_0)))
          ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
          (not
           ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
           (and
            (BoxBool_proj_0
             (Prims.uu___is_Cons
              U_zero
              Pulse.Typing.Env.binding
              x_03e4a955386b4b7921f90aae3bc1f615_0))
            (BoxBool_proj_0
             (Pulse.Typing.Env.uu___is_BindingVar
              (Prims.__proj__Cons__item__hd
               U_zero
               Pulse.Typing.Env.binding
               x_03e4a955386b4b7921f90aae3bc1f615_0)))))
          ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
          (not
           ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
           (BoxBool_proj_0
            (Prims.uu___is_Cons U_zero Pulse.Typing.Env.binding x_03e4a955386b4b7921f90aae3bc1f615_0))))
         label_2)
        (implies
         ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
         (= x_03e4a955386b4b7921f90aae3bc1f615_0 (Prims.Nil U_zero Pulse.Typing.Env.binding))
         ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(92,51-92,54)
         (or
          label_3
          ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(92,57-95,34)
          (Valid
           ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(92,57-95,34)
           (Prims.hasEq U_zero Pulse.Syntax.Base.var))))
        (implies
         ;; def=Prims.fst(355,19-355,21); use=Pulse.JoinComp.fst(92,57-95,34)
         (not
          ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
          (BoxBool_proj_0
           (Prims.uu___is_Nil U_zero Pulse.Typing.Env.binding x_03e4a955386b4b7921f90aae3bc1f615_0)))
         ;; def=Prims.fst(355,2-355,39); use=Pulse.JoinComp.fst(92,57-95,34)
         (and
          ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(92,57-95,34)
          (forall ((@x1 Term))
           (! (implies
             (HasType @x1 Pulse.Syntax.Base.ppname)
             ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(92,57-95,34)
             (forall ((@x2 Term))
              (! (implies
                (HasType @x2 Pulse.Syntax.Base.var)
                ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(92,57-95,34)
                (forall ((@x3 Term))
                 (! (implies
                   (HasType @x3 Pulse.Syntax.Base.typ)
                   ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(92,57-95,34)
                   (forall ((@x4 Term))
                    (! (implies
                      (and
                       (HasType @x4 (Prims.list U_zero Pulse.Typing.Env.binding))
                       ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
                       (=
                        x_03e4a955386b4b7921f90aae3bc1f615_0
                        (Prims.Cons
                         U_zero
                         Pulse.Typing.Env.binding
                         (Pulse.Typing.Env.BindingVar (Pulse.Typing.Env.Mkvar_binding @x1 @x2 @x3))
                         @x4)))
                      ;; def=Prims.fst(427,77-427,89); use=Pulse.JoinComp.fst(92,57-95,34)
                      (and
                       ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(94,39-94,55)
                       (or
                        label_4
                        ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(94,39-94,55)
                        (Valid
                         ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(94,39-94,55)
                         (Prims.hasEq U_zero Pulse.Syntax.Base.var)))
                       ;; def=Prims.fst(419,66-419,102); use=Pulse.JoinComp.fst(92,57-95,34)
                       (forall ((@x5 Term))
                        (! (implies
                          (and
                           (HasType @x5 (Tm_type U_zero))
                           ;; def=FStar.Set.fsti(52,10-52,11); use=Pulse.JoinComp.fst(92,57-95,34)
                           (= Pulse.Syntax.Base.var @x5))
                          ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(94,56-94,58)
                          (or
                           label_5
                           ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(94,56-94,58)
                           (Valid
                            ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(94,56-94,58)
                            (Prims.precedes
                             U_zero
                             U_zero
                             Pulse.Typing.Env.env_bindings
                             Pulse.Typing.Env.env_bindings
                             @x4
                             x_03e4a955386b4b7921f90aae3bc1f615_0))))
                         :qid @query.6))))
                     :qid @query.5)))
                  :qid @query.4)))
               :qid @query.3)))
            :qid @query.2))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.JoinComp.fst(92,57-95,34)
           (not
            ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
            (and
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               U_zero
               Pulse.Typing.Env.binding
               x_03e4a955386b4b7921f90aae3bc1f615_0))
             (BoxBool_proj_0
              (Pulse.Typing.Env.uu___is_BindingVar
               (Prims.__proj__Cons__item__hd
                U_zero
                Pulse.Typing.Env.binding
                x_03e4a955386b4b7921f90aae3bc1f615_0)))))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(92,57-95,34)
           (forall ((@x1 Term))
            (! (implies
              (HasType @x1 Pulse.Typing.Env.binding)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.JoinComp.fst(92,57-95,34)
              (forall ((@x2 Term))
               (! (implies
                 (and
                  (HasType @x2 (Prims.list U_zero Pulse.Typing.Env.binding))
                  ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
                  (=
                   x_03e4a955386b4b7921f90aae3bc1f615_0
                   (Prims.Cons U_zero Pulse.Typing.Env.binding @x1 @x2)))
                 ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(95,32-95,34)
                 (or
                  label_6
                  ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(95,32-95,34)
                  (Valid
                   ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(95,32-95,34)
                   (Prims.precedes
                    U_zero
                    U_zero
                    Pulse.Typing.Env.env_bindings
                    Pulse.Typing.Env.env_bindings
                    @x2
                    x_03e4a955386b4b7921f90aae3bc1f615_0))))
                :qid @query.8)))
             :qid @query.7)))))))
      :qid @query))))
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

; QUERY ID: (Pulse.JoinComp.bindings_var_dom, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_078292112cf2e5b774706b2035502216 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_078292112cf2e5b774706b2035502216 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_078292112cf2e5b774706b2035502216 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_078292112cf2e5b774706b2035502216))
  :named refinement_kinding_Tm_refine_078292112cf2e5b774706b2035502216))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_078292112cf2e5b774706b2035502216 @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Typing.Env.env_bindings)
      ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
      ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
      (Valid
       ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
       (Prims.precedes
        U_zero
        U_zero
        Pulse.Typing.Env.env_bindings
        Pulse.Typing.Env.env_bindings
        @x1
        @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_078292112cf2e5b774706b2035502216 @x2)))
    :qid refinement_interpretation_Tm_refine_078292112cf2e5b774706b2035502216))
  :named refinement_interpretation_Tm_refine_078292112cf2e5b774706b2035502216))
; haseq for Tm_refine_078292112cf2e5b774706b2035502216
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.JoinComp.fst(92,57-95,34); use=Pulse.JoinComp.fst(92,57-95,34)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_078292112cf2e5b774706b2035502216 @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Typing.Env.env_bindings)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_078292112cf2e5b774706b2035502216 @x0))))
    :qid haseqTm_refine_078292112cf2e5b774706b2035502216))
  :named haseqTm_refine_078292112cf2e5b774706b2035502216))
; Encoding query formula : forall (_: Pulse.Typing.Env.env_bindings) (_: _: Pulse.Typing.Env.env_bindings{_ << _}).
;   (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;   Prims.hasEq Pulse.Syntax.Base.var
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec bindings_var_dom’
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
   ;; def=Pulse.JoinComp.fst(92,0-95,34); use=Pulse.JoinComp.fst(92,0-95,34)
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 Pulse.Typing.Env.env_bindings)
       (HasType @x1 (Tm_refine_078292112cf2e5b774706b2035502216 @x0)))
      ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(92,51-92,54)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(92,51-92,54)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(92,51-92,54)
        (Prims.hasEq U_zero Pulse.Syntax.Base.var))))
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

; QUERY ID: (Pulse.JoinComp.bindings_var_dom, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(declare-fun label_1 () Bool)
; Encoding query formula : forall (g: Pulse.Typing.Env.env).
;   (* - Subtyping check failed\n  - Expected type Prims.eqtype got type Type0 *)
;   Prims.hasEq Pulse.Syntax.Base.var
; Context: While encoding a query
; While typechecking the top-level declaration ‘let var_dom’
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
      (HasType @x0 Pulse.Typing.Env.env)
      ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(97,31-97,34)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(97,37-97,66)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=Pulse.JoinComp.fst(97,37-97,66)
        (Prims.hasEq U_zero Pulse.Syntax.Base.var))))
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

; QUERY ID: (Pulse.JoinComp.var_dom, 1)
; STATUS: unsat
