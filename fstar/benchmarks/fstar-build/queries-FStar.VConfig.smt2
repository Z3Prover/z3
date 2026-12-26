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
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
; Constructor
(declare-fun
 FStar.VConfig.Mkvconfig
 (Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term
  Term)
 Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@detail_errors (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@detail_hint_replay (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@initial_fuel (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@initial_ifuel (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@max_fuel (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@max_ifuel (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@no_plugins (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@no_smt (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@no_tactics (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@quake_hi (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@quake_keep (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@quake_lo (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@retry (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@reuse_hint_for (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@smtencoding_elim_box (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@smtencoding_l_arith_repr (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@smtencoding_nl_arith_repr (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@tcnorm (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@trivial_pre_for_unannotated_effectful_fns (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@z3cliopt (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@z3refresh (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@z3rlimit (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@z3rlimit_factor (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@z3seed (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@z3smtopt (Term) Term)
; Projector
(declare-fun FStar.VConfig.Mkvconfig_@z3version (Term) Term)
; Constructor
(declare-fun FStar.VConfig.vconfig () Term)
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
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.int () Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.string () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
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
(define-fun is-FStar.VConfig.Mkvconfig ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 120)
  (=
   __@x0
   (FStar.VConfig.Mkvconfig
    (FStar.VConfig.Mkvconfig_@initial_fuel __@x0)
    (FStar.VConfig.Mkvconfig_@max_fuel __@x0)
    (FStar.VConfig.Mkvconfig_@initial_ifuel __@x0)
    (FStar.VConfig.Mkvconfig_@max_ifuel __@x0)
    (FStar.VConfig.Mkvconfig_@detail_errors __@x0)
    (FStar.VConfig.Mkvconfig_@detail_hint_replay __@x0)
    (FStar.VConfig.Mkvconfig_@no_smt __@x0)
    (FStar.VConfig.Mkvconfig_@quake_lo __@x0)
    (FStar.VConfig.Mkvconfig_@quake_hi __@x0)
    (FStar.VConfig.Mkvconfig_@quake_keep __@x0)
    (FStar.VConfig.Mkvconfig_@retry __@x0)
    (FStar.VConfig.Mkvconfig_@smtencoding_elim_box __@x0)
    (FStar.VConfig.Mkvconfig_@smtencoding_nl_arith_repr __@x0)
    (FStar.VConfig.Mkvconfig_@smtencoding_l_arith_repr __@x0)
    (FStar.VConfig.Mkvconfig_@tcnorm __@x0)
    (FStar.VConfig.Mkvconfig_@no_plugins __@x0)
    (FStar.VConfig.Mkvconfig_@no_tactics __@x0)
    (FStar.VConfig.Mkvconfig_@z3cliopt __@x0)
    (FStar.VConfig.Mkvconfig_@z3smtopt __@x0)
    (FStar.VConfig.Mkvconfig_@z3refresh __@x0)
    (FStar.VConfig.Mkvconfig_@z3rlimit __@x0)
    (FStar.VConfig.Mkvconfig_@z3rlimit_factor __@x0)
    (FStar.VConfig.Mkvconfig_@z3seed __@x0)
    (FStar.VConfig.Mkvconfig_@z3version __@x0)
    (FStar.VConfig.Mkvconfig_@trivial_pre_for_unannotated_effectful_fns __@x0)
    (FStar.VConfig.Mkvconfig_@reuse_hint_for __@x0)))))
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
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     120
     (Term_constr_id
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25)))
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid constructor_distinct_FStar.VConfig.Mkvconfig))
  :named constructor_distinct_FStar.VConfig.Mkvconfig))
; Constructor distinct
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! (= 114 (Term_constr_id FStar.VConfig.vconfig)) :named constructor_distinct_FStar.VConfig.vconfig))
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
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term)
     (@x26 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.VConfig.Mkvconfig
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25
       @x26)
      FStar.VConfig.vconfig)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      (HasTypeFuel @u0 @x2 Prims.int)
      (HasTypeFuel @u0 @x3 Prims.int)
      (HasTypeFuel @u0 @x4 Prims.int)
      (HasTypeFuel @u0 @x5 Prims.bool)
      (HasTypeFuel @u0 @x6 Prims.bool)
      (HasTypeFuel @u0 @x7 Prims.bool)
      (HasTypeFuel @u0 @x8 Prims.int)
      (HasTypeFuel @u0 @x9 Prims.int)
      (HasTypeFuel @u0 @x10 Prims.bool)
      (HasTypeFuel @u0 @x11 Prims.bool)
      (HasTypeFuel @u0 @x12 Prims.bool)
      (HasTypeFuel @u0 @x13 Prims.string)
      (HasTypeFuel @u0 @x14 Prims.string)
      (HasTypeFuel @u0 @x15 Prims.bool)
      (HasTypeFuel @u0 @x16 Prims.bool)
      (HasTypeFuel @u0 @x17 Prims.bool)
      (HasTypeFuel @u0 @x18 (Prims.list U_zero Prims.string))
      (HasTypeFuel @u0 @x19 (Prims.list U_zero Prims.string))
      (HasTypeFuel @u0 @x20 Prims.bool)
      (HasTypeFuel @u0 @x21 Prims.int)
      (HasTypeFuel @u0 @x22 Prims.int)
      (HasTypeFuel @u0 @x23 Prims.int)
      (HasTypeFuel @u0 @x24 Prims.string)
      (HasTypeFuel @u0 @x25 Prims.bool)
      (HasTypeFuel @u0 @x26 (FStar.Pervasives.Native.option U_zero Prims.string))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.VConfig.Mkvconfig
        @x1
        @x2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17
        @x18
        @x19
        @x20
        @x21
        @x22
        @x23
        @x24
        @x25
        @x26)
       FStar.VConfig.vconfig))
    :qid data_elim_FStar.VConfig.Mkvconfig))
  :named data_elim_FStar.VConfig.Mkvconfig))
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
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term)
     (@x26 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      (HasTypeFuel @u0 @x2 Prims.int)
      (HasTypeFuel @u0 @x3 Prims.int)
      (HasTypeFuel @u0 @x4 Prims.int)
      (HasTypeFuel @u0 @x5 Prims.bool)
      (HasTypeFuel @u0 @x6 Prims.bool)
      (HasTypeFuel @u0 @x7 Prims.bool)
      (HasTypeFuel @u0 @x8 Prims.int)
      (HasTypeFuel @u0 @x9 Prims.int)
      (HasTypeFuel @u0 @x10 Prims.bool)
      (HasTypeFuel @u0 @x11 Prims.bool)
      (HasTypeFuel @u0 @x12 Prims.bool)
      (HasTypeFuel @u0 @x13 Prims.string)
      (HasTypeFuel @u0 @x14 Prims.string)
      (HasTypeFuel @u0 @x15 Prims.bool)
      (HasTypeFuel @u0 @x16 Prims.bool)
      (HasTypeFuel @u0 @x17 Prims.bool)
      (HasTypeFuel @u0 @x18 (Prims.list U_zero Prims.string))
      (HasTypeFuel @u0 @x19 (Prims.list U_zero Prims.string))
      (HasTypeFuel @u0 @x20 Prims.bool)
      (HasTypeFuel @u0 @x21 Prims.int)
      (HasTypeFuel @u0 @x22 Prims.int)
      (HasTypeFuel @u0 @x23 Prims.int)
      (HasTypeFuel @u0 @x24 Prims.string)
      (HasTypeFuel @u0 @x25 Prims.bool)
      (HasTypeFuel @u0 @x26 (FStar.Pervasives.Native.option U_zero Prims.string)))
     (HasTypeFuel
      @u0
      (FStar.VConfig.Mkvconfig
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25
       @x26)
      FStar.VConfig.vconfig))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.VConfig.Mkvconfig
        @x1
        @x2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17
        @x18
        @x19
        @x20
        @x21
        @x22
        @x23
        @x24
        @x25
        @x26)
       FStar.VConfig.vconfig))
    :qid data_typing_intro_FStar.VConfig.Mkvconfig@tok))
  :named data_typing_intro_FStar.VConfig.Mkvconfig@tok))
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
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
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.VConfig.vconfig) (is-FStar.VConfig.Mkvconfig @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.VConfig.vconfig))
    :qid fuel_guarded_inversion_FStar.VConfig.vconfig))
  :named fuel_guarded_inversion_FStar.VConfig.vconfig))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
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
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! (HasType FStar.VConfig.vconfig (Tm_type U_zero)) :named kinding_FStar.VConfig.vconfig@tok))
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
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@detail_errors
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x4)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@detail_errors))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@detail_errors))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@detail_hint_replay
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x5)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@detail_hint_replay))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@detail_hint_replay))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@initial_fuel
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x0)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@initial_fuel))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@initial_fuel))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@initial_ifuel
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x2)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@initial_ifuel))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@initial_ifuel))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@max_fuel
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x1)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@max_fuel))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@max_fuel))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@max_ifuel
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x3)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@max_ifuel))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@max_ifuel))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@no_plugins
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x15)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@no_plugins))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@no_plugins))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@no_smt
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x6)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@no_smt))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@no_smt))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@no_tactics
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x16)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@no_tactics))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@no_tactics))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@quake_hi
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x8)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@quake_hi))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@quake_hi))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@quake_keep
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x9)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@quake_keep))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@quake_keep))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@quake_lo
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x7)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@quake_lo))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@quake_lo))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@retry
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x10)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@retry))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@retry))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@reuse_hint_for
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x25)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@reuse_hint_for))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@reuse_hint_for))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@smtencoding_elim_box
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x11)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@smtencoding_elim_box))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@smtencoding_elim_box))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@smtencoding_l_arith_repr
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x13)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@smtencoding_l_arith_repr))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@smtencoding_l_arith_repr))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@smtencoding_nl_arith_repr
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x12)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@smtencoding_nl_arith_repr))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@smtencoding_nl_arith_repr))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@tcnorm
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x14)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@tcnorm))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@tcnorm))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@trivial_pre_for_unannotated_effectful_fns
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x24)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@trivial_pre_for_unannotated_effectful_fns))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@trivial_pre_for_unannotated_effectful_fns))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@z3cliopt
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x17)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@z3cliopt))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@z3cliopt))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@z3refresh
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x19)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@z3refresh))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@z3refresh))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@z3rlimit
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x20)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@z3rlimit))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@z3rlimit))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@z3rlimit_factor
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x21)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@z3rlimit_factor))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@z3rlimit_factor))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@z3seed
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x22)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@z3seed))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@z3seed))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@z3smtopt
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x18)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@z3smtopt))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@z3smtopt))
; Projection inverse
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x9 Term)
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term))
   (! (=
     (FStar.VConfig.Mkvconfig_@z3version
      (FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
     @x23)
    :pattern
     ((FStar.VConfig.Mkvconfig
       @x0
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25))
    :qid projection_inverse_FStar.VConfig.Mkvconfig_@z3version))
  :named projection_inverse_FStar.VConfig.Mkvconfig_@z3version))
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
;;; Fact-ids: Name FStar.VConfig.vconfig; Namespace FStar.VConfig; Name FStar.VConfig.Mkvconfig; Namespace FStar.VConfig
(assert
 (! ;; def=FStar.VConfig.fsti(22,5-22,12); use=FStar.VConfig.fsti(22,5-22,12)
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
     (@x10 Term)
     (@x11 Term)
     (@x12 Term)
     (@x13 Term)
     (@x14 Term)
     (@x15 Term)
     (@x16 Term)
     (@x17 Term)
     (@x18 Term)
     (@x19 Term)
     (@x20 Term)
     (@x21 Term)
     (@x22 Term)
     (@x23 Term)
     (@x24 Term)
     (@x25 Term)
     (@x26 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.VConfig.Mkvconfig
       @x1
       @x2
       @x3
       @x4
       @x5
       @x6
       @x7
       @x8
       @x9
       @x10
       @x11
       @x12
       @x13
       @x14
       @x15
       @x16
       @x17
       @x18
       @x19
       @x20
       @x21
       @x22
       @x23
       @x24
       @x25
       @x26)
      FStar.VConfig.vconfig)
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x1
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x7
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x8
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x9
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x10
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x11
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x12
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x13
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x14
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x15
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x16
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x17
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x18
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x19
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x20
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x21
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x22
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x23
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x24
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x25
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x26
        (FStar.VConfig.Mkvconfig
         @x1
         @x2
         @x3
         @x4
         @x5
         @x6
         @x7
         @x8
         @x9
         @x10
         @x11
         @x12
         @x13
         @x14
         @x15
         @x16
         @x17
         @x18
         @x19
         @x20
         @x21
         @x22
         @x23
         @x24
         @x25
         @x26)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.VConfig.Mkvconfig
        @x1
        @x2
        @x3
        @x4
        @x5
        @x6
        @x7
        @x8
        @x9
        @x10
        @x11
        @x12
        @x13
        @x14
        @x15
        @x16
        @x17
        @x18
        @x19
        @x20
        @x21
        @x22
        @x23
        @x24
        @x25
        @x26)
       FStar.VConfig.vconfig))
    :qid subterm_ordering_FStar.VConfig.Mkvconfig))
  :named subterm_ordering_FStar.VConfig.Mkvconfig))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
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
(push) ;; push{3
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : Prims.hasEq FStar.VConfig.vconfig ==>
; (forall (initial_fuel: Prims.int) (max_fuel: Prims.int) (initial_ifuel: Prims.int)
;     (max_ifuel: Prims.int) (detail_errors: Prims.bool) (detail_hint_replay: Prims.bool)
;     (no_smt: Prims.bool) (quake_lo: Prims.int) (quake_hi: Prims.int) (quake_keep: Prims.bool)
;     (retry: Prims.bool) (smtencoding_elim_box: Prims.bool) (smtencoding_nl_arith_repr: Prims.string)
;     (smtencoding_l_arith_repr: Prims.string) (tcnorm: Prims.bool) (no_plugins: Prims.bool)
;     (no_tactics: Prims.bool) (z3cliopt: Prims.list Prims.string) (z3smtopt: Prims.list Prims.string)
;     (z3refresh: Prims.bool) (z3rlimit: Prims.int) (z3rlimit_factor: Prims.int) (z3seed: Prims.int)
;     (z3version: Prims.string) (trivial_pre_for_unannotated_effectful_fns: Prims.bool)
;     (reuse_hint_for: FStar.Pervasives.Native.option Prims.string).
;     Prims.hasEq (Prims.list Prims.string) /\ Prims.hasEq (Prims.list Prims.string) /\
;     Prims.hasEq (FStar.Pervasives.Native.option Prims.string))
; Context: While encoding a query
; While typechecking the top-level declaration ‘type FStar.VConfig.vconfig’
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
   (implies
    ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(22,0-49,1)
    (Valid
     ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(22,0-49,1)
     (Prims.hasEq U_zero FStar.VConfig.vconfig))
    ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(22,0-49,1)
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
       (@x9 Term)
       (@x10 Term)
       (@x11 Term)
       (@x12 Term)
       (@x13 Term)
       (@x14 Term)
       (@x15 Term)
       (@x16 Term)
       (@x17 Term)
       (@x18 Term)
       (@x19 Term)
       (@x20 Term)
       (@x21 Term)
       (@x22 Term)
       (@x23 Term)
       (@x24 Term)
       (@x25 Term))
     (! (implies
       (and
        (HasType @x0 Prims.int)
        (HasType @x1 Prims.int)
        (HasType @x2 Prims.int)
        (HasType @x3 Prims.int)
        (HasType @x4 Prims.bool)
        (HasType @x5 Prims.bool)
        (HasType @x6 Prims.bool)
        (HasType @x7 Prims.int)
        (HasType @x8 Prims.int)
        (HasType @x9 Prims.bool)
        (HasType @x10 Prims.bool)
        (HasType @x11 Prims.bool)
        (HasType @x12 Prims.string)
        (HasType @x13 Prims.string)
        (HasType @x14 Prims.bool)
        (HasType @x15 Prims.bool)
        (HasType @x16 Prims.bool)
        (HasType @x17 (Prims.list U_zero Prims.string))
        (HasType @x18 (Prims.list U_zero Prims.string))
        (HasType @x19 Prims.bool)
        (HasType @x20 Prims.int)
        (HasType @x21 Prims.int)
        (HasType @x22 Prims.int)
        (HasType @x23 Prims.string)
        (HasType @x24 Prims.bool)
        (HasType @x25 (FStar.Pervasives.Native.option U_zero Prims.string)))
       ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(22,0-49,1)
       (and
        ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(40,46-40,57)
        (or
         label_1
         ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(22,0-49,1)
         (Valid
          ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(22,0-49,1)
          (Prims.hasEq U_zero (Prims.list U_zero Prims.string))))
        ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(41,46-41,57)
        (or
         label_2
         ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(22,0-49,1)
         (Valid
          ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(22,0-49,1)
          (Prims.hasEq U_zero (Prims.list U_zero Prims.string))))
        ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(48,46-48,59)
        (or
         label_3
         ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(22,0-49,1)
         (Valid
          ;; def=FStar.VConfig.fsti(22,0-49,1); use=FStar.VConfig.fsti(22,0-49,1)
          (Prims.hasEq U_zero (FStar.Pervasives.Native.option U_zero Prims.string))))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.VConfig.vconfig, 1)
; STATUS: unsat
