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

(declare-fun FStar.Range.range (Dummy_sort) Term)
(declare-fun FStar.Reflection.Typing.pp_name_t () Term)
(declare-fun FStar.Sealed.Inhabited.is_sealed (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.seal (Universe Term Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed (Universe Term Term) Term)
(declare-fun FStar.Sealed.Inhabited.sealed_ (Universe Term Term) Term)
(declare-fun FStar.Sealed.seal (Universe Term Term) Term)
(declare-fun FStar.Sealed.sealed (Universe Term) Term)
(declare-fun FStar.Stubs.Reflection.Types.term () Term)
(declare-fun FStar.Stubs.Reflection.Types.universe () Term)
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Negation (Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.string () Term)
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
(declare-fun Pulse.Typing.Env.uu___is_BindingGotoLabel (Term) Term)
(declare-fun Pulse.Typing.Env.uu___is_BindingPost (Term) Term)
(declare-fun Pulse.Typing.Env.uu___is_BindingVar (Term) Term)
; Constructor
(declare-fun Pulse.Typing.Env.var_binding () Term)
(declare-fun Tm_refine_385f59c31213d29cc308b93df5d99dc9 () Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_7e75d739e79b03c778243bc861740e44 (Universe Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
  (= (Term_constr_id __@x0) 151)
  (= __@x0 (Pulse.Typing.Env.BindingGotoLabel (Pulse.Typing.Env.BindingGotoLabel_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.BindingPost ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 156)
  (= __@x0 (Pulse.Typing.Env.BindingPost (Pulse.Typing.Env.BindingPost_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.BindingVar ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 146)
  (= __@x0 (Pulse.Typing.Env.BindingVar (Pulse.Typing.Env.BindingVar_@_0 __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 136)
  (=
   __@x0
   (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload
    (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@n __@x0)
    (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@x __@x0)
    (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload_@post __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.Mkbinding__BindingPost__payload ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 141)
  (=
   __@x0
   (Pulse.Typing.Env.Mkbinding__BindingPost__payload
    (Pulse.Typing.Env.Mkbinding__BindingPost__payload_@post __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Typing.Env.Mkvar_binding ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 110)
  (=
   __@x0
   (Pulse.Typing.Env.Mkvar_binding
    (Pulse.Typing.Env.Mkvar_binding_@n __@x0)
    (Pulse.Typing.Env.Mkvar_binding_@x __@x0)
    (Pulse.Typing.Env.Mkvar_binding_@ty __@x0)))))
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
;;; Fact-ids: Name FStar.Sealed.sealed; Namespace FStar.Sealed
(assert
 (! ;; def=FStar.Sealed.fsti(34,9-34,15); use=FStar.Sealed.fsti(34,9-34,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Sealed.sealed @u0 @x1)))
    :pattern ((FStar.Sealed.sealed @u0 @x1))
    :qid constructor_distinct_FStar.Sealed.sealed))
  :named constructor_distinct_FStar.Sealed.sealed))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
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
   (! (= 151 (Term_constr_id (Pulse.Typing.Env.BindingGotoLabel @x0)))
    :pattern ((Pulse.Typing.Env.BindingGotoLabel @x0))
    :qid constructor_distinct_Pulse.Typing.Env.BindingGotoLabel))
  :named constructor_distinct_Pulse.Typing.Env.BindingGotoLabel))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@x0 Term))
   (! (= 156 (Term_constr_id (Pulse.Typing.Env.BindingPost @x0)))
    :pattern ((Pulse.Typing.Env.BindingPost @x0))
    :qid constructor_distinct_Pulse.Typing.Env.BindingPost))
  :named constructor_distinct_Pulse.Typing.Env.BindingPost))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(33,4-33,14); use=Pulse.Typing.Env.fsti(33,4-33,14)
  (forall ((@x0 Term))
   (! (= 146 (Term_constr_id (Pulse.Typing.Env.BindingVar @x0)))
    :pattern ((Pulse.Typing.Env.BindingVar @x0))
    :qid constructor_distinct_Pulse.Typing.Env.BindingVar))
  :named constructor_distinct_Pulse.Typing.Env.BindingVar))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 136 (Term_constr_id (Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x0 @x1 @x2)))
    :pattern ((Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload))
  :named constructor_distinct_Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@x0 Term))
   (! (= 141 (Term_constr_id (Pulse.Typing.Env.Mkbinding__BindingPost__payload @x0)))
    :pattern ((Pulse.Typing.Env.Mkbinding__BindingPost__payload @x0))
    :qid constructor_distinct_Pulse.Typing.Env.Mkbinding__BindingPost__payload))
  :named constructor_distinct_Pulse.Typing.Env.Mkbinding__BindingPost__payload))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(30,10-30,21); use=Pulse.Typing.Env.fsti(30,10-30,21)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (= 110 (Term_constr_id (Pulse.Typing.Env.Mkvar_binding @x0 @x1 @x2)))
    :pattern ((Pulse.Typing.Env.Mkvar_binding @x0 @x1 @x2))
    :qid constructor_distinct_Pulse.Typing.Env.Mkvar_binding))
  :named constructor_distinct_Pulse.Typing.Env.Mkvar_binding))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! (= 130 (Term_constr_id Pulse.Typing.Env.binding))
  :named constructor_distinct_Pulse.Typing.Env.binding))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! (= 120 (Term_constr_id Pulse.Typing.Env.binding__BindingGotoLabel__payload))
  :named constructor_distinct_Pulse.Typing.Env.binding__BindingGotoLabel__payload))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.binding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingGotoLabel__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkbinding__BindingPost__payload; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingVar; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingGotoLabel; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.BindingPost; Namespace Pulse.Typing.Env
(assert
 (! (= 125 (Term_constr_id Pulse.Typing.Env.binding__BindingPost__payload))
  :named constructor_distinct_Pulse.Typing.Env.binding__BindingPost__payload))
; Constructor distinct
;;; Fact-ids: Name Pulse.Typing.Env.var_binding; Namespace Pulse.Typing.Env; Name Pulse.Typing.Env.Mkvar_binding; Namespace Pulse.Typing.Env
(assert
 (! (= 104 (Term_constr_id Pulse.Typing.Env.var_binding))
  :named constructor_distinct_Pulse.Typing.Env.var_binding))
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
;;; Fact-ids: Name Pulse.Syntax.Base.uu___is_C_Tot; Namespace Pulse.Syntax.Base
(assert
 (! ;; def=Pulse.Syntax.Base.fsti(110,4-110,9); use=Pulse.Syntax.Base.fsti(110,4-110,9)
  (forall ((@x0 Term))
   (! (= (Pulse.Syntax.Base.uu___is_C_Tot @x0) (BoxBool (is-Pulse.Syntax.Base.C_Tot @x0)))
    :pattern ((Pulse.Syntax.Base.uu___is_C_Tot @x0))
    :qid disc_equation_Pulse.Syntax.Base.C_Tot))
  :named disc_equation_Pulse.Syntax.Base.C_Tot))
; Discriminator equation
;;; Fact-ids: Name Pulse.Typing.Env.uu___is_BindingGotoLabel; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@x0 Term))
   (! (=
     (Pulse.Typing.Env.uu___is_BindingGotoLabel @x0)
     (BoxBool (is-Pulse.Typing.Env.BindingGotoLabel @x0)))
    :pattern ((Pulse.Typing.Env.uu___is_BindingGotoLabel @x0))
    :qid disc_equation_Pulse.Typing.Env.BindingGotoLabel))
  :named disc_equation_Pulse.Typing.Env.BindingGotoLabel))
; Discriminator equation
;;; Fact-ids: Name Pulse.Typing.Env.uu___is_BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@x0 Term))
   (! (= (Pulse.Typing.Env.uu___is_BindingPost @x0) (BoxBool (is-Pulse.Typing.Env.BindingPost @x0)))
    :pattern ((Pulse.Typing.Env.uu___is_BindingPost @x0))
    :qid disc_equation_Pulse.Typing.Env.BindingPost))
  :named disc_equation_Pulse.Typing.Env.BindingPost))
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
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.Neutral@tok Pulse.Syntax.Base.Neutral)
  :named equality_tok_Pulse.Syntax.Base.Neutral@tok))
; equality for proxy
;;; Fact-ids: Name Pulse.Syntax.Base.observability; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Neutral; Namespace Pulse.Syntax.Base; Name Pulse.Syntax.Base.Observable; Namespace Pulse.Syntax.Base
(assert
 (! (= Pulse.Syntax.Base.Observable@tok Pulse.Syntax.Base.Observable)
  :named equality_tok_Pulse.Syntax.Base.Observable@tok))
; Equation for FStar.Reflection.Typing.pp_name_t
;;; Fact-ids: Name FStar.Reflection.Typing.pp_name_t; Namespace FStar.Reflection.Typing
(assert
 (! (=
   FStar.Reflection.Typing.pp_name_t
   (FStar.Sealed.Inhabited.sealed U_zero Prims.string (BoxString (FString_const 0))))
  :named equation_FStar.Reflection.Typing.pp_name_t))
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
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
;;; Fact-ids: Name FStar.Reflection.Typing.pp_name_t; Namespace FStar.Reflection.Typing
(assert
 (! (HasType FStar.Reflection.Typing.pp_name_t (Tm_type U_zero))
  :named function_token_typing_FStar.Reflection.Typing.pp_name_t))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.term))
; function token typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named function_token_typing_FStar.Stubs.Reflection.Types.universe))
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
;;; Fact-ids: Name Prims.op_Negation; Namespace Prims
(assert
 (! ;; def=Prims.fst(502,4-502,15); use=Prims.fst(502,4-502,15)
  (forall ((@x0 Term))
   (! (= (Prims.op_Negation @x0) (BoxBool (not (BoxBool_proj_0 @x0))))
    :pattern ((Prims.op_Negation @x0))
    :qid primitive_Prims.op_Negation))
  :named primitive_Prims.op_Negation))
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
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.term; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.term (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.term))
; free var typing
;;; Fact-ids: Name FStar.Stubs.Reflection.Types.universe; Namespace FStar.Stubs.Reflection.Types
(assert
 (! (HasType FStar.Stubs.Reflection.Types.universe (Tm_type U_zero))
  :named typing_FStar.Stubs.Reflection.Types.universe))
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
;;; Fact-ids: Name Pulse.Typing.Env.uu___is_BindingGotoLabel; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(34,4-34,20); use=Pulse.Typing.Env.fsti(34,4-34,20)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Typing.Env.binding)
     (HasType (Pulse.Typing.Env.uu___is_BindingGotoLabel @x0) Prims.bool))
    :pattern ((Pulse.Typing.Env.uu___is_BindingGotoLabel @x0))
    :qid typing_Pulse.Typing.Env.uu___is_BindingGotoLabel))
  :named typing_Pulse.Typing.Env.uu___is_BindingGotoLabel))
; free var typing
;;; Fact-ids: Name Pulse.Typing.Env.uu___is_BindingPost; Namespace Pulse.Typing.Env
(assert
 (! ;; def=Pulse.Typing.Env.fsti(35,4-35,15); use=Pulse.Typing.Env.fsti(35,4-35,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Typing.Env.binding)
     (HasType (Pulse.Typing.Env.uu___is_BindingPost @x0) Prims.bool))
    :pattern ((Pulse.Typing.Env.uu___is_BindingPost @x0))
    :qid typing_Pulse.Typing.Env.uu___is_BindingPost))
  :named typing_Pulse.Typing.Env.uu___is_BindingPost))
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
; Range_const typing
;;; Fact-ids: Name FStar.Range.range; Namespace FStar.Range
(assert
 (! (HasTypeZ (Range_const 1) (FStar.Range.range Dummy_value)) :named typing_range_const))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; _: string -> prop
(declare-fun Tm_arrow_782bb211180e831b6cc986b2ccb0cf60 () Term)
; kinding_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_782bb211180e831b6cc986b2ccb0cf60 (Tm_type U_zero))
  :named kinding_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Typing.Env.fst(250,41-250,47); use=Pulse.Typing.Env.fst(250,50-256,78)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid Pulse.Typing.Env_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named Pulse.Typing.Env_pre_typing_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
; interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Typing.Env.fst(250,41-250,47); use=Pulse.Typing.Env.fst(250,50-256,78)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
     (and
      ;; def=Pulse.Typing.Env.fst(250,41-250,47); use=Pulse.Typing.Env.fst(250,50-256,78)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Prims.string) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Typing.Env_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
    :qid Pulse.Typing.Env_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))
  :named Pulse.Typing.Env_interpretation_Tm_arrow_782bb211180e831b6cc986b2ccb0cf60))

; Encoding query formula : forall (_: Pulse.Typing.Env.binding).
;   (* - Could not prove post-condition *)
;   forall (p: (_: Prims.string -> Prims.prop)).
;     (forall (r: Prims.string). p r) ==>
;     (forall (k: (_: Prims.string -> Prims.prop)).
;         (forall (r: Prims.string). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(BindingVar? _) /\ ~(BindingGotoLabel? _) /\ ~(BindingPost? _) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let binding_to_string’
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
      (HasType @x0 Pulse.Typing.Env.binding)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Typing.Env.fst(250,50-256,78)
          (forall ((@x2 Term))
           (! (implies
             (or label_1 (HasType @x2 Prims.string))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Typing.Env.fst(250,50-256,78)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Typing.Env.fst(250,50-256,78)
              (ApplyTT @x1 @x2)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Typing.Env.fst(250,50-256,78)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Typing.Env.fst(250,50-256,78)
               (ApplyTT @x1 @x2)))
            :qid @query.2)))
         (forall ((@x2 Term))
          (! (implies
            (and
             (HasType @x2 Tm_arrow_782bb211180e831b6cc986b2ccb0cf60)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Typing.Env.fst(250,50-256,78)
             (forall ((@x3 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Typing.Env.fst(250,50-256,78)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Typing.Env.fst(250,50-256,78)
                (ApplyTT @x2 @x3))
               :pattern ((ApplyTT @x2 @x3))
               :qid @query.4))
             ;; def=Pulse.Typing.Env.fst(250,50-256,78); use=Pulse.Typing.Env.fst(250,50-256,78)
             (not
              ;; def=Pulse.Typing.Env.fst(250,50-256,78); use=Pulse.Typing.Env.fst(250,50-256,78)
              (BoxBool_proj_0 (Pulse.Typing.Env.uu___is_BindingVar @x0)))
             ;; def=Pulse.Typing.Env.fst(250,50-256,78); use=Pulse.Typing.Env.fst(250,50-256,78)
             (not
              ;; def=Pulse.Typing.Env.fst(250,50-256,78); use=Pulse.Typing.Env.fst(250,50-256,78)
              (BoxBool_proj_0 (Pulse.Typing.Env.uu___is_BindingGotoLabel @x0)))
             ;; def=Pulse.Typing.Env.fst(250,50-256,78); use=Pulse.Typing.Env.fst(250,50-256,78)
             (not
              ;; def=Pulse.Typing.Env.fst(250,50-256,78); use=Pulse.Typing.Env.fst(250,50-256,78)
              (BoxBool_proj_0 (Pulse.Typing.Env.uu___is_BindingPost @x0))))
            label_2)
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

; QUERY ID: (Pulse.Typing.Env.binding_to_string, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pprint.document () Term)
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
(declare-fun Prims.__proj__Cons__item__tl (Universe Term Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.uu___is_Cons (Universe Term Term) Term)
(declare-fun Prims.uu___is_Nil (Universe Term Term) Term)
(declare-fun Tm_refine_f360832bc8ab26c0c0b0547e2b675640 (Universe Term) Term)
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
; Constructor distinct
;;; Fact-ids: Name FStar.Pprint.document; Namespace FStar.Pprint
(assert
 (! (= 101 (Term_constr_id FStar.Pprint.document)) :named constructor_distinct_FStar.Pprint.document))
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
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! ;; def=Prims.fst(576,5-576,9); use=Prims.fst(576,5-576,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 334 (Term_constr_id (Prims.list @u0 @x1)))
    :pattern ((Prims.list @u0 @x1))
    :qid constructor_distinct_Prims.list))
  :named constructor_distinct_Prims.list))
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
; fresh token
;;; Fact-ids: Name Prims.list; Namespace Prims; Name Prims.Nil; Namespace Prims; Name Prims.Cons; Namespace Prims
(assert
 (! (forall ((@u0 Universe))
   (! (= 335 (Term_constr_id (Prims.list@tok @u0)))
    :pattern ((Prims.list@tok @u0))
    :qid fresh_token_Prims.list@tok))
  :named fresh_token_Prims.list@tok))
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
;;; Fact-ids: Name FStar.Pprint.document; Namespace FStar.Pprint
(assert
 (! (HasType FStar.Pprint.document (Tm_type U_zero))
  :named function_token_typing_FStar.Pprint.document))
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
;;; Fact-ids: Name Prims.__proj__Cons__item__hd; Namespace Prims
(assert
 (! ;; def=Prims.fst(578,4-578,8); use=Prims.fst(578,4-578,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f360832bc8ab26c0c0b0547e2b675640 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
  :named refinement_kinding_Tm_refine_f360832bc8ab26c0c0b0547e2b675640))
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
; free var typing
;;; Fact-ids: Name FStar.Pprint.document; Namespace FStar.Pprint
(assert
 (! (HasType FStar.Pprint.document (Tm_type U_zero)) :named typing_FStar.Pprint.document))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___360 () Universe)
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Typing.Env.separate_map (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Typing.Env.separate_map@tok (Universe) Term)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144 (Term) Term)
; Typing for non-total arrows
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Typing.Env.fst(266,42-266,62); use=Pulse.Typing.Env.fst(266,42-266,62)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Typing.Env.fst(266,42-266,62); use=Pulse.Typing.Env.fst(266,42-266,62)
    (forall ((@x1 Term))
     (! (implies
       (HasType @x1 (Tm_type @u0))
       (HasType (Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144 @x1) (Tm_type U_unknown)))
      :pattern
       ((HasType (Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144 @x1) (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144))
  :named non_total_function_typing_Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144))
; _: Pprint.document -> prop
(declare-fun Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074 () Term)
; kinding_Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074
;;; Fact-ids: 
(assert
 (! (HasType Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074 (Tm_type U_zero))
  :named kinding_Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Typing.Env.fst(266,86-266,94); use=Pulse.Typing.Env.fst(267,2-270,49)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074)
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074))
    :qid Pulse.Typing.Env_pre_typing_Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074))
  :named Pulse.Typing.Env_pre_typing_Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074))
; interpretation_Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Typing.Env.fst(266,86-266,94); use=Pulse.Typing.Env.fst(267,2-270,49)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074)
     (and
      ;; def=Pulse.Typing.Env.fst(266,86-266,94); use=Pulse.Typing.Env.fst(267,2-270,49)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 FStar.Pprint.document) (HasType (ApplyTT @x0 @x1) Prims.prop))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Typing.Env_interpretation_Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074))
    :qid Pulse.Typing.Env_interpretation_Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074))
  :named Pulse.Typing.Env_interpretation_Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074))

; Encoding query formula : forall ('a: Type)
;   (sep: FStar.Pprint.document)
;   (f: (_: 'a -> FStar.Tactics.Effect.Tac FStar.Pprint.document))
;   (l: Prims.list 'a).
;   (* - Could not prove post-condition *)
;   forall (p: (_: FStar.Pprint.document -> Prims.prop)).
;     (forall (r: FStar.Pprint.document). p r) ==>
;     (forall (k: (_: FStar.Pprint.document -> Prims.prop)).
;         (forall (r: FStar.Pprint.document). {:pattern Prims.guard_free (k r)} k r) ==>
;         ~(Nil? l) /\ ~(Cons? l && Nil? l.tl) /\ ~(Cons? l) ==> Prims.l_False)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec separate_map’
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
       (HasType @x0 (Tm_type uu___360))
       (HasType @x1 FStar.Pprint.document)
       (HasType @x2 (Non_total_Tm_arrow_20427838e2c5a4610773fc9e1cddc144 @x0))
       (HasType @x3 (Prims.list uu___360 @x0)))
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074)
          ;; def=FStar.Tactics.Effect.fsti(117,31-117,61); use=Pulse.Typing.Env.fst(267,2-270,49)
          (forall ((@x5 Term))
           (! (implies
             (or label_1 (HasType @x5 FStar.Pprint.document))
             ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Typing.Env.fst(267,2-270,49)
             (Valid
              ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Typing.Env.fst(267,2-270,49)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Typing.Env.fst(267,2-270,49)
              (Valid
               ;; def=FStar.Tactics.Effect.fsti(117,53-117,60); use=Pulse.Typing.Env.fst(267,2-270,49)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Tm_arrow_b7cfde43fbe2c99c01fd0ea02e790074)
             ;; def=FStar.Tactics.Effect.fsti(56,24-56,83); use=Pulse.Typing.Env.fst(267,2-270,49)
             (forall ((@x6 Term))
              (! ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Typing.Env.fst(267,2-270,49)
               (Valid
                ;; def=FStar.Tactics.Effect.fsti(56,79-56,82); use=Pulse.Typing.Env.fst(267,2-270,49)
                (ApplyTT @x5 @x6))
               :pattern ((ApplyTT @x5 @x6))
               :qid @query.4))
             ;; def=Pulse.Typing.Env.fst(266,65-266,66); use=Pulse.Typing.Env.fst(267,8-267,9)
             (not
              ;; def=Pulse.Typing.Env.fst(266,65-266,66); use=Pulse.Typing.Env.fst(267,8-267,9)
              (BoxBool_proj_0 (Prims.uu___is_Nil uu___360 @x0 @x3)))
             ;; def=Pulse.Typing.Env.fst(267,2-270,49); use=Pulse.Typing.Env.fst(267,2-270,49)
             (not
              ;; def=Pulse.Typing.Env.fst(267,2-270,49); use=Pulse.Typing.Env.fst(267,2-270,49)
              (and
               (BoxBool_proj_0 (Prims.uu___is_Cons uu___360 @x0 @x3))
               (BoxBool_proj_0
                (Prims.uu___is_Nil uu___360 @x0 (Prims.__proj__Cons__item__tl uu___360 @x0 @x3)))))
             ;; def=Pulse.Typing.Env.fst(266,65-266,66); use=Pulse.Typing.Env.fst(267,8-267,9)
             (not
              ;; def=Pulse.Typing.Env.fst(266,65-266,66); use=Pulse.Typing.Env.fst(267,8-267,9)
              (BoxBool_proj_0 (Prims.uu___is_Cons uu___360 @x0 @x3))))
            label_2)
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

; QUERY ID: (Pulse.Typing.Env.separate_map, 1)
; STATUS: unsat
