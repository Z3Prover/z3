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
(declare-fun FStar.PCM.lem_assoc_l (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_commutative (Universe Term Term) Term)
(declare-fun FStar.PCM.lem_is_unit (Universe Term Term) Term)
; Constructor
(declare-fun FStar.PCM.pcm (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm@tok (Universe) Term)
; Constructor
(declare-fun FStar.PCM.pcm_ (Universe Term) Term)
; token
(declare-fun FStar.PCM.pcm_@tok (Universe) Term)
(declare-fun FStar.PCM.symrel (Universe Term) Term)
(declare-fun FStar.Range.range (Dummy_sort) Term)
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
(declare-fun Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da (Term Term Term) Term)
(declare-fun Non_total_Tm_arrow_3ea58bbb4f338d65779a343cd70a270f (Term) Term)
(declare-fun Non_total_Tm_arrow_62a2cf1b58e1e423697dd5147ebaf708 (Term) Term)
(declare-fun Non_total_Tm_arrow_c4f8561b166975cfab30c09a71185d2d (Term) Term)
(declare-fun Non_total_Tm_arrow_da9712c41bd4800828fa87c1bc605521 (Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.pure_wp (Universe Term) Term)
(declare-fun Prims.squash (Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Core.Refs.core_ghost_pcm_ref () Term)
(declare-fun Pulse.Lib.Core.Refs.ghost_pcm_pts_to (Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.Refs.ghost_pcm_ref (Term Term) Term)
(declare-fun Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq (Term Term Term Term Term) Term)
(declare-fun Pulse.Lib.Core.emp (Dummy_sort) Term)
(declare-fun Pulse.Lib.Core.on (Term Term) Term)
(declare-fun Pulse.Lib.Core.slprop () Term)
(declare-fun Pulse.Lib.Core.timeless (Term) Term)
(declare-fun Pulse.Lib.Core.timeless_emp () Term)
(declare-fun Pulse.Lib.Loc.loc_id () Term)
(declare-fun Pulse.Lib.Send.anywhere (Term) Term)
(declare-fun Pulse.Lib.Send.anywhere@tok () Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; l: Pulse.Lib.Loc.loc_id -> Prims.unit
(declare-fun Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942 () Term)
; _: a -> slprop
(declare-fun Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 (Term Universe) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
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
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3 (Term Term Term Term Term) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_2de20c066034c13bf76e9c0b94f4806c (Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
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
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_1ddb523a3fc53b0b524b8a43345f14c8))
  :named @kick_partial_app_1ddb523a3fc53b0b524b8a43345f14c8))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_6db904081237a3ccca9cdf3355440115))
  :named @kick_partial_app_6db904081237a3ccca9cdf3355440115))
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
;;; Fact-ids: Name Pulse.Lib.Send.placeless; Namespace Pulse.Lib.Send
(assert
 (! (Valid (ApplyTT __uu__PartialApp Pulse.Lib.Send.anywhere@tok))
  :named @kick_partial_app_8fcaf3638582e9798d7734236e934e0c))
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
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
  :named @kick_partial_app_dcc9b456bd5f232a4b591bc61d6d90f8))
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
; interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,29-32,41); use=Pulse.Lib.Send.fsti(32,29-32,41)
  (forall ((@x0 Term))
   (! (iff
     (HasTypeZ @x0 Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942)
     (and
      ;; def=Pulse.Lib.Send.fsti(32,29-32,41); use=Pulse.Lib.Send.fsti(32,29-32,41)
      (forall ((@x1 Term))
       (! (implies (HasType @x1 Pulse.Lib.Loc.loc_id) (HasType (ApplyTT @x0 @x1) Prims.unit))
        :pattern ((ApplyTT @x0 @x1))
        :qid Pulse.Lib.Send_interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
    :qid Pulse.Lib.Send_interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
  :named Pulse.Lib.Send_interpretation_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; Equation for FStar.PCM.symrel
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.PCM.symrel @u0 @x1) (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid equation_FStar.PCM.symrel))
  :named equation_FStar.PCM.symrel))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; Equation for Prims.squash
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,5-134,11); use=Prims.fst(134,5-134,11)
  (forall ((@x0 Term))
   (! (= (Prims.squash @x0) (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0))
    :pattern ((Prims.squash @x0))
    :qid equation_Prims.squash))
  :named equation_Prims.squash))
; Equation for Pulse.Lib.Core.Refs.ghost_pcm_ref
;;; Fact-ids: Name Pulse.Lib.Core.Refs.ghost_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(142,4-142,17); use=Pulse.Lib.Core.Refs.fsti(142,4-142,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1) Pulse.Lib.Core.Refs.core_ghost_pcm_ref)
    :pattern ((Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
    :qid equation_Pulse.Lib.Core.Refs.ghost_pcm_ref))
  :named equation_Pulse.Lib.Core.Refs.ghost_pcm_ref))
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
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.core_ghost_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! (HasType Pulse.Lib.Core.Refs.core_ghost_pcm_ref (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Core.Refs.core_ghost_pcm_ref))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named function_token_typing_Pulse.Lib.Core.slprop))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named function_token_typing_Pulse.Lib.Core.timeless_emp))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.Loc.loc_id))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
  (forall ((@x0 Term))
   (! (and
     (NoHoist @x0 (HasType Pulse.Lib.Send.anywhere@tok Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
     ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
     (forall ((@x1 Term))
      (! (= (ApplyTT Pulse.Lib.Send.anywhere@tok @x1) (Pulse.Lib.Send.anywhere @x1))
       :pattern ((Pulse.Lib.Send.anywhere @x1))
       :qid function_token_typing_Pulse.Lib.Send.anywhere.1)))
    :pattern ((ApplyTT @x0 Pulse.Lib.Send.anywhere@tok))
    :qid function_token_typing_Pulse.Lib.Send.anywhere))
  :named function_token_typing_Pulse.Lib.Send.anywhere))
; haseq for Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3
;;; Fact-ids: Name Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(163,48-163,107); use=Pulse.Lib.Core.Refs.fsti(163,48-163,107)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3 @x0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3 @x0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_001e51b29f89d0ae7b4373e5536fbbf3))
  :named haseqTm_refine_001e51b29f89d0ae7b4373e5536fbbf3))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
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
; kinding_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! (HasType Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942 (Tm_type U_zero))
  :named kinding_Tm_arrow_6f1f8d50516ec0a1af9328beee4b4942))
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
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; Lemma: Pulse.Lib.Core.Refs.timeless_ghost_pcm_pts_to
;;; Fact-ids: Name Pulse.Lib.Core.Refs.timeless_ghost_pcm_pts_to; Namespace Pulse.Lib.Core.Refs
(assert
 (! (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
      (HasType @x2 (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
      (HasType @x3 @x0))
     ;; def=Pulse.Lib.Core.Refs.fsti(160,8-160,41); use=Pulse.Lib.Core.Refs.fsti(160,8-160,41)
     (Valid
      ;; def=Pulse.Lib.Core.Refs.fsti(160,8-160,41); use=Pulse.Lib.Core.Refs.fsti(160,8-160,41)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3)))
    :qid lemma_Pulse.Lib.Core.Refs.timeless_ghost_pcm_pts_to))
  :named lemma_Pulse.Lib.Core.Refs.timeless_ghost_pcm_pts_to))
; Lemma: Pulse.Lib.Core.timeless_on
;;; Fact-ids: Name Pulse.Lib.Core.timeless_on; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fsti(536,14-536,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(536,14-536,24); use=Pulse.Lib.Core.fsti(536,14-536,24)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fsti(537,13-537,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(537,13-537,30); use=Pulse.Lib.Core.fsti(537,13-537,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.on @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_on))
  :named lemma_Pulse.Lib.Core.timeless_on))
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
;;; Fact-ids: Name Pulse.Lib.Core.hide_div; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Core.fsti(320,30-320,61); use=Pulse.Lib.Core.fsti(320,30-320,61)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (implies
       (and
        (HasType @x1 (Tm_type @u0))
        (HasType @x2 Pulse.Lib.Core.slprop)
        (HasType @x3 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
       (HasType
        (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
        (Tm_type U_unknown)))
      :pattern
       ((HasType
         (Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da @x1 @x2 @x3)
         (Tm_type U_unknown)))
      :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da.1))
    :qid non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
  :named non_total_function_typing_Non_total_Tm_arrow_2585991ec2260dfdccc59fd50514b3da))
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
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(163,48-163,107); use=Pulse.Lib.Core.Refs.fsti(163,48-163,107)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3 @x2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.Refs.fsti(163,48-163,107); use=Pulse.Lib.Core.Refs.fsti(163,48-163,107)
      (=
       (Pulse.Lib.Core.on @x2 (Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x3 @x4 @x5 @x6))
       (Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x3 @x4 @x5 @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3 @x2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3))
  :named refinement_interpretation_Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3))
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
;;; Fact-ids: Name Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(163,48-163,107); use=Pulse.Lib.Core.Refs.fsti(163,48-163,107)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3 @x0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3))
  :named refinement_kinding_Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3))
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
;;; Fact-ids: Name Prims.squash; Namespace Prims
(assert
 (! ;; def=Prims.fst(134,32-134,42); use=Prims.fst(134,32-134,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2de20c066034c13bf76e9c0b94f4806c @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
  :named refinement_kinding_Tm_refine_2de20c066034c13bf76e9c0b94f4806c))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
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
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,27-24,80); use=FStar.PCM.fst(24,27-24,80)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
  :named refinement_kinding_Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db))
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
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
  (forall ((@x0 Term))
   (! (= (ApplyTT Pulse.Lib.Send.anywhere@tok @x0) (Pulse.Lib.Send.anywhere @x0))
    :pattern ((ApplyTT Pulse.Lib.Send.anywhere@tok @x0))
    :qid token_correspondence_Pulse.Lib.Send.anywhere))
  :named token_correspondence_Pulse.Lib.Send.anywhere))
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
;;; Fact-ids: Name FStar.PCM.symrel; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(24,4-24,10); use=FStar.PCM.fst(24,4-24,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.PCM.symrel @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.PCM.symrel @u0 @x1))
    :qid typing_FStar.PCM.symrel))
  :named typing_FStar.PCM.symrel))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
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
;;; Fact-ids: Name Pulse.Lib.Core.Refs.core_ghost_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! (HasType Pulse.Lib.Core.Refs.core_ghost_pcm_ref (Tm_type U_zero))
  :named typing_Pulse.Lib.Core.Refs.core_ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.ghost_pcm_pts_to; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(148,4-148,20); use=Pulse.Lib.Core.Refs.fsti(148,4-148,20)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
      (HasType @x2 (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
      (HasType @x3 @x0))
     (HasType (Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Core.Refs.ghost_pcm_pts_to))
  :named typing_Pulse.Lib.Core.Refs.ghost_pcm_pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.ghost_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(142,4-142,17); use=Pulse.Lib.Core.Refs.fsti(142,4-142,17)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0)))
     (HasType (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
    :qid typing_Pulse.Lib.Core.Refs.ghost_pcm_ref))
  :named typing_Pulse.Lib.Core.Refs.ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(163,4-163,26); use=Pulse.Lib.Core.Refs.fsti(163,4-163,26)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Loc.loc_id)
      (HasType @x1 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
      (HasType @x2 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x1))
      (HasType @x3 (Pulse.Lib.Core.Refs.ghost_pcm_ref @x1 @x2))
      (HasType @x4 @x1))
     (HasType
      (Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq @x0 @x1 @x2 @x3 @x4)
      (Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3 @x0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq @x0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq))
  :named typing_Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.emp; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(77,4-77,7); use=Pulse.Lib.Core.fsti(77,4-77,7)
  (forall ((@u0 Dummy_sort))
   (! (HasType (Pulse.Lib.Core.emp @u0) Pulse.Lib.Core.slprop)
    :pattern ((Pulse.Lib.Core.emp @u0))
    :qid typing_Pulse.Lib.Core.emp))
  :named typing_Pulse.Lib.Core.emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.on; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(530,4-530,6); use=Pulse.Lib.Core.fsti(530,4-530,6)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.on @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.on @x0 @x1))
    :qid typing_Pulse.Lib.Core.on))
  :named typing_Pulse.Lib.Core.on))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.slprop; Namespace Pulse.Lib.Core
(assert
 (! (HasType Pulse.Lib.Core.slprop (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
  :named typing_Pulse.Lib.Core.slprop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(73,4-73,12); use=Pulse.Lib.Core.fsti(73,4-73,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Pulse.Lib.Core.slprop)
     (HasType (Pulse.Lib.Core.timeless @x0) Prims.prop))
    :pattern ((Pulse.Lib.Core.timeless @x0))
    :qid typing_Pulse.Lib.Core.timeless))
  :named typing_Pulse.Lib.Core.timeless))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.timeless_emp; Namespace Pulse.Lib.Core
(assert
 (! (HasType
   Pulse.Lib.Core.timeless_emp
   (Prims.squash (Pulse.Lib.Core.timeless (Pulse.Lib.Core.emp Dummy_value))))
  :named typing_Pulse.Lib.Core.timeless_emp))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Loc.loc_id; Namespace Pulse.Lib.Loc
(assert
 (! (HasType Pulse.Lib.Loc.loc_id (Tm_type U_zero)) :named typing_Pulse.Lib.Loc.loc_id))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Send.anywhere; Namespace Pulse.Lib.Send
(assert
 (! ;; def=Pulse.Lib.Send.fsti(32,16-32,24); use=Pulse.Lib.Send.fsti(32,16-32,24)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Pulse.Lib.Loc.loc_id) (HasType (Pulse.Lib.Send.anywhere @x0) Prims.unit))
    :pattern ((Pulse.Lib.Send.anywhere @x0))
    :qid typing_Pulse.Lib.Send.anywhere))
  :named typing_Pulse.Lib.Send.anywhere))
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
(push) ;; push{1
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_be63c804c7197f7f5d6eeccba5da83fc (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_kinding_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2))
     (and
      (HasTypeFuel @u0 @x1 Pulse.Lib.Loc.loc_id)
      ;; def=Pulse.Lib.Send.fsti(30,30-30,32); use=Pulse.Lib.Send.fsti(30,30-30,32)
      (= (Pulse.Lib.Send.anywhere @x2) (Pulse.Lib.Send.anywhere @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x2)))
    :qid refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named refinement_interpretation_Tm_refine_be63c804c7197f7f5d6eeccba5da83fc))
; haseq for Tm_refine_be63c804c7197f7f5d6eeccba5da83fc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Send.fsti(30,14-30,39); use=Pulse.Lib.Send.fsti(30,14-30,39)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0)))
     (Valid (Prims.hasEq U_zero Pulse.Lib.Loc.loc_id)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x0))))
    :qid haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))
  :named haseqTm_refine_be63c804c7197f7f5d6eeccba5da83fc))

(declare-fun Tm_refine_0afd44d072e8717542b1009ec9200e3a (Term Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(34,80-35,33); use=Pulse.Lib.GhostPCMReference.fst(34,80-35,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_0afd44d072e8717542b1009ec9200e3a @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0afd44d072e8717542b1009ec9200e3a @x0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0afd44d072e8717542b1009ec9200e3a))
  :named refinement_kinding_Tm_refine_0afd44d072e8717542b1009ec9200e3a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(34,80-35,33); use=Pulse.Lib.GhostPCMReference.fst(34,80-35,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0afd44d072e8717542b1009ec9200e3a @x2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostPCMReference.fst(34,80-35,33); use=Pulse.Lib.GhostPCMReference.fst(34,80-35,33)
      (= @x2 (Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq @x3 @x4 @x5 @x6 @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_0afd44d072e8717542b1009ec9200e3a @x2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_0afd44d072e8717542b1009ec9200e3a))
  :named refinement_interpretation_Tm_refine_0afd44d072e8717542b1009ec9200e3a))
; haseq for Tm_refine_0afd44d072e8717542b1009ec9200e3a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(34,80-35,33); use=Pulse.Lib.GhostPCMReference.fst(34,80-35,33)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_0afd44d072e8717542b1009ec9200e3a @x0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_0afd44d072e8717542b1009ec9200e3a @x0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_0afd44d072e8717542b1009ec9200e3a))
  :named haseqTm_refine_0afd44d072e8717542b1009ec9200e3a))


; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (r: Pulse.Lib.Core.Refs.ghost_pcm_ref p) (v: a)
;   (l1: Pulse.Lib.Loc.loc_id)
;   (l2: l': Pulse.Lib.Loc.loc_id{Pulse.Lib.Send.anywhere l1 == Pulse.Lib.Send.anywhere l'})
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l1 (Pulse.Lib.Core.Refs.ghost_pcm_pts_to r v) ==
;       Pulse.Lib.Core.Refs.ghost_pcm_pts_to r v))
;   (__: Prims.squash (__ == Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq l1 r v))
;   (__:
;   Prims.squash (Pulse.Lib.Core.on l2 (Pulse.Lib.Core.Refs.ghost_pcm_pts_to r v) ==
;       Pulse.Lib.Core.Refs.ghost_pcm_pts_to r v))
;   (__: Prims.squash (__ == Pulse.Lib.Core.Refs.on_ghost_pcm_pts_to_eq l2 r v)).
;   Pulse.Lib.Core.on l1 (Pulse.Lib.Core.Refs.ghost_pcm_pts_to r v) ==
;   Pulse.Lib.Core.on l2 (Pulse.Lib.Core.Refs.ghost_pcm_pts_to r v)
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.placeless_ghost_pcm_pts_to'] (...)’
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
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type (U_succ (U_succ (U_succ U_zero)))))
       (HasType @x1 (FStar.PCM.pcm (U_succ (U_succ (U_succ U_zero))) @x0))
       (HasType @x2 (Pulse.Lib.Core.Refs.ghost_pcm_ref @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 Pulse.Lib.Loc.loc_id)
       (HasType @x5 (Tm_refine_be63c804c7197f7f5d6eeccba5da83fc @x4))
       (HasType @x6 (Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3 @x4 @x0 @x1 @x2 @x3))
       (HasType @x7 (Tm_refine_0afd44d072e8717542b1009ec9200e3a @x6 @x4 @x0 @x1 @x2 @x3))
       (HasType @x8 (Tm_refine_001e51b29f89d0ae7b4373e5536fbbf3 @x5 @x0 @x1 @x2 @x3))
       (HasType @x9 (Tm_refine_0afd44d072e8717542b1009ec9200e3a @x8 @x5 @x0 @x1 @x2 @x3)))
      ;; def=Pulse.Lib.GhostPCMReference.fst(37,10-37,46); use=Pulse.Lib.GhostPCMReference.fst(37,10-37,46)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fst(37,10-37,46); use=Pulse.Lib.GhostPCMReference.fst(37,10-37,46)
       (=
        (Pulse.Lib.Core.on @x4 (Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3))
        (Pulse.Lib.Core.on @x5 (Pulse.Lib.Core.Refs.ghost_pcm_pts_to @x0 @x1 @x2 @x3)))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.placeless_ghost_pcm_pts_to', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Nonempty.nonempty (Universe Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__assoc (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__assoc@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__assoc_r (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__assoc_r@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__comm (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__comm@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__is_unit (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__is_unit@tok (Universe) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__p (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.Core.op_Star_Star (Term Term) Term)
(declare-fun Pulse.Lib.Core.op_exists_Star (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref () Term)
(declare-fun Pulse.Lib.GhostPCMReference.ghost_pcm_ref (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.gref (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.pts_to (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.small_token (Universe Term) Term)
(declare-fun Pulse.Lib.PCM.Raise.raise (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Raise.downgrade_val (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Raise.raisable (Universe Universe) Term)
(declare-fun Pulse.Lib.Raise.raise_t (Universe Universe Term Term) Term)
(declare-fun Pulse.Lib.Raise.raise_val (Universe Universe Term Term Term) Term)
(declare-fun Pulse.Lib.SmallType.of_small_type (Universe Term) Term)
(declare-fun Pulse.Lib.SmallType.small_type (Universe) Term)
(declare-fun Tm_abs_2c3076a48dae13d275b20121ad42f27a (Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_354a819522f872db8c68944308e6cf00 (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_3647518645724760eff52c0c3fb5e874 (Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_44784ce4651b3270882dd2041f45977b (Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_458637adb5e458fc61786dced9345dc5 (Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0 (Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_604cb9e545095d4b4978114e0e41888f (Universe Universe Term Term Term) Term)
(declare-fun Tm_abs_acb2545779cf4f0b0f51a4145d8a6f38 (Universe Universe Term Term Term) Term)
; projectee: pcm a -> lem_assoc_r projectee.p
(declare-fun Tm_arrow_06d2907cbb5863ab73048851a76ab80b (Universe) Term)
; x: Pulse.Lib.Raise.raise_t a -> y: Pulse.Lib.Raise.raise_t a -> Prims.prop
(declare-fun Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc (Universe Universe Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; x: Pulse.Lib.Raise.raise_t a -> Prims.prop
(declare-fun Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83 (Universe Universe Term Term) Term)
; projectee: pcm a -> lem_commutative projectee.p
(declare-fun Tm_arrow_62d86040895b3df6489c87f48a2a09f7 (Universe) Term)
; x: Pulse.Lib.Raise.raise_t a ->     y:       Pulse.Lib.Raise.raise_t a         {FStar.PCM.composable p (Pulse.Lib.Raise.downgrade_val x) (Pulse.Lib.Raise.downgrade_val y)}   -> Pulse.Lib.Raise.raise_t a
(declare-fun Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0 (Universe Universe Term Term Term) Term)
; projectee: pcm a -> lem_is_unit projectee.p
(declare-fun Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 (Universe) Term)
; projectee: pcm a -> lem_assoc_l projectee.p
(declare-fun Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd (Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; inst: small_type -> slprop
(declare-fun Tm_arrow_f7d39627dba906c20227057e9f090db5 (Universe) Term)
(declare-fun Tm_refine_1644f3f6678397262104aff4e87dd7c4 (Universe) Term)
(declare-fun Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 (Universe Universe) Term)
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_upd; Namespace Pulse.Lib.PCM.Raise
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_0bfb231a76188bca6a03821404aca4a7))
  :named @kick_partial_app_0bfb231a76188bca6a03821404aca4a7))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
    :qid @kick_partial_app_12c11d44e2f16efa6a13d45bd6380a89))
  :named @kick_partial_app_12c11d44e2f16efa6a13d45bd6380a89))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
    :qid @kick_partial_app_46ad40ee714b697b3c96bdb2a31deb23))
  :named @kick_partial_app_46ad40ee714b697b3c96bdb2a31deb23))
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
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__comm@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
    :qid @kick_partial_app_bbebc769c5760a47fe7f242a5ef74776))
  :named @kick_partial_app_bbebc769c5760a47fe7f242a5ef74776))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2))
    :qid @kick_partial_app_be43d224cdd1de6dc9c8286f82b3260a))
  :named @kick_partial_app_be43d224cdd1de6dc9c8286f82b3260a))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Core.Refs.alloc; Namespace Pulse.Lib.Core.Refs
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_d097489f0f849a80a71bc5d83f9445e5))
  :named @kick_partial_app_d097489f0f849a80a71bc5d83f9445e5))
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
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_ed6ff0b83ec835f72e58aee74d4c33a2))
  :named @kick_partial_app_ed6ff0b83ec835f72e58aee74d4c33a2))
; interpretation_Tm_arrow_06d2907cbb5863ab73048851a76ab80b
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-73,24); use=FStar.PCM.fst(69,5-73,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_06d2907cbb5863ab73048851a76ab80b @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-73,24); use=FStar.PCM.fst(69,5-73,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.lem_assoc_r @u1 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_06d2907cbb5863ab73048851a76ab80b.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-73,24); use=FStar.PCM.fst(69,5-73,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_06d2907cbb5863ab73048851a76ab80b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_06d2907cbb5863ab73048851a76ab80b @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_06d2907cbb5863ab73048851a76ab80b))
  :named FStar.PCM_interpretation_Tm_arrow_06d2907cbb5863ab73048851a76ab80b))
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
; interpretation_Tm_arrow_62d86040895b3df6489c87f48a2a09f7
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-71,24); use=FStar.PCM.fst(69,5-71,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_62d86040895b3df6489c87f48a2a09f7 @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-71,24); use=FStar.PCM.fst(69,5-71,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.lem_commutative @u1 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_62d86040895b3df6489c87f48a2a09f7.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-71,24); use=FStar.PCM.fst(69,5-71,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_62d86040895b3df6489c87f48a2a09f7.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_62d86040895b3df6489c87f48a2a09f7 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_62d86040895b3df6489c87f48a2a09f7))
  :named FStar.PCM_interpretation_Tm_arrow_62d86040895b3df6489c87f48a2a09f7))
; interpretation_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-74,24); use=FStar.PCM.fst(69,5-74,24)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-74,24); use=FStar.PCM.fst(69,5-74,24)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.lem_is_unit @u1 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-74,24); use=FStar.PCM.fst(69,5-74,24)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530))
  :named FStar.PCM_interpretation_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530))
; interpretation_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-72,22); use=FStar.PCM.fst(69,5-72,22)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd @u1))
     (and
      ;; def=FStar.PCM.fst(69,5-72,22); use=FStar.PCM.fst(69,5-72,22)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x2) @x3)
          (FStar.PCM.lem_assoc_l @u1 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u1 @x2 @x3))))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid FStar.PCM_interpretation_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(69,5-72,22); use=FStar.PCM.fst(69,5-72,22)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.PCM_interpretation_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd @u1)))
    :qid FStar.PCM_interpretation_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd))
  :named FStar.PCM_interpretation_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd))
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
; interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2))
     (and
      ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u2)))
    :qid Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
  :named Pulse.Lib.Core_interpretation_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
; interpretation_Tm_arrow_f7d39627dba906c20227057e9f090db5
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.small_token; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(28,23-28,37); use=Pulse.Lib.GhostPCMReference.fst(28,23-28,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f7d39627dba906c20227057e9f090db5 @u1))
     (and
      ;; def=Pulse.Lib.GhostPCMReference.fst(28,23-28,37); use=Pulse.Lib.GhostPCMReference.fst(28,23-28,44)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (Pulse.Lib.SmallType.small_type @u1))
         (HasType (ApplyTT @x0 @x2) Pulse.Lib.Core.slprop))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.GhostPCMReference_interpretation_Tm_arrow_f7d39627dba906c20227057e9f090db5.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f7d39627dba906c20227057e9f090db5 @u1)))
    :qid Pulse.Lib.GhostPCMReference_interpretation_Tm_arrow_f7d39627dba906c20227057e9f090db5))
  :named Pulse.Lib.GhostPCMReference_interpretation_Tm_arrow_f7d39627dba906c20227057e9f090db5))
; interpretation_Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(43,63-43,80); use=Pulse.Lib.PCM.Raise.fst(9,45-9,58)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc @u1 @u2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.Raise.fsti(43,63-43,80); use=Pulse.Lib.PCM.Raise.fst(9,45-9,58)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (Pulse.Lib.Raise.raise_t @u1 @u2 @x3 @x4))
          (HasType @x6 (Pulse.Lib.Raise.raise_t @u1 @u2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT @x0 @x5) @x6) Prims.prop))
        :pattern ((ApplyTT (ApplyTT @x0 @x5) @x6))
        :qid Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Raise.fsti(43,63-43,80); use=Pulse.Lib.PCM.Raise.fst(9,45-9,58)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Pulse.Lib.Raise.raise_t @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x5)))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc @u1 @u2 @x3 @x4)))
    :qid Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc))
  :named Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc))
; interpretation_Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(8,18-8,39); use=Pulse.Lib.PCM.Raise.fst(14,4-19,53)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83 @u1 @u2 @x3 @x4))
     (and
      ;; def=Pulse.Lib.PCM.Raise.fst(8,18-8,39); use=Pulse.Lib.PCM.Raise.fst(14,4-19,53)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Pulse.Lib.Raise.raise_t @u1 @u2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) Prims.prop))
        :pattern ((ApplyTT @x0 @x5))
        :qid Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83 @u1 @u2 @x3 @x4)))
    :qid Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83))
  :named Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83))
; interpretation_Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=Pulse.Lib.PCM.Raise.fst(9,4-11,30)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0 @u1 @u2 @x3 @x4 @x5))
     (and
      ;; def=FStar.PCM.fst(30,13-30,32); use=Pulse.Lib.PCM.Raise.fst(9,4-11,30)
      (forall ((@x6 Term) (@x7 Term))
       (! (implies
         (and
          (HasType @x6 (Pulse.Lib.Raise.raise_t @u1 @u2 @x3 @x4))
          (HasType @x7 (Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b @u1 @u2 @x4 @x5 @x3 @x6)))
         (HasType (ApplyTT (ApplyTT @x0 @x6) @x7) (Pulse.Lib.Raise.raise_t @u1 @u2 @x3 @x4)))
        :pattern ((ApplyTT (ApplyTT @x0 @x6) @x7))
        :qid Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0.1))
      (IsTotFun @x0)
      ;; def=FStar.PCM.fst(30,13-30,32); use=Pulse.Lib.PCM.Raise.fst(9,4-11,30)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Pulse.Lib.Raise.raise_t @u1 @u2 @x3 @x4))
         (IsTotFun (ApplyTT @x0 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0 @u1 @u2 @x3 @x4 @x5)))
    :qid Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0))
  :named Pulse.Lib.PCM.Raise_interpretation_Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0))
; Equation for Pulse.Lib.GhostPCMReference.pts_to
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.pts_to; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(31,4-31,10); use=Pulse.Lib.GhostPCMReference.fst(31,4-31,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4)
     (Pulse.Lib.Core.op_exists_Star
      U_zero
      (Pulse.Lib.SmallType.small_type @u0)
      (Tm_abs_354a819522f872db8c68944308e6cf00 @u0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid defn_equation_Pulse.Lib.GhostPCMReference.pts_to))
  :named defn_equation_Pulse.Lib.GhostPCMReference.pts_to))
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
; Equation for Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! (= Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref Pulse.Lib.Core.Refs.core_ghost_pcm_ref)
  :named equation_Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref))
; Equation for Pulse.Lib.GhostPCMReference.ghost_pcm_ref
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17); use=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2)
     Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref)
    :pattern ((Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
  :named equation_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
; Equation for Pulse.Lib.GhostPCMReference.gref
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.gref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8); use=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2)
     (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2))
    :pattern ((Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostPCMReference.gref))
  :named equation_Pulse.Lib.GhostPCMReference.gref))
; Equation for Pulse.Lib.GhostPCMReference.pts_to
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.pts_to; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(31,4-31,10); use=Pulse.Lib.GhostPCMReference.fst(31,4-31,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Valid (Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.GhostPCMReference.fst(32,2-32,104); use=Pulse.Lib.GhostPCMReference.fst(32,2-32,104)
     (Valid
      ;; def=Pulse.Lib.GhostPCMReference.fst(32,2-32,104); use=Pulse.Lib.GhostPCMReference.fst(32,2-32,104)
      (Pulse.Lib.Core.op_exists_Star
       U_zero
       (Pulse.Lib.SmallType.small_type @u0)
       (Tm_abs_354a819522f872db8c68944308e6cf00 @u0 @x1 @x2 @x3 @x4))))
    :pattern ((Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.GhostPCMReference.pts_to))
  :named equation_Pulse.Lib.GhostPCMReference.pts_to))
; Equation for Pulse.Lib.GhostPCMReference.small_token
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.small_token; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(28,4-28,15); use=Pulse.Lib.GhostPCMReference.fst(28,4-28,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.GhostPCMReference.small_token @u0 @x1) (Pulse.Lib.Core.emp Dummy_value))
    :pattern ((Pulse.Lib.GhostPCMReference.small_token @u0 @x1))
    :qid equation_Pulse.Lib.GhostPCMReference.small_token))
  :named equation_Pulse.Lib.GhostPCMReference.small_token))
; Equation for Pulse.Lib.PCM.Raise.raise
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(6,4-6,9); use=Pulse.Lib.PCM.Raise.fst(6,4-6,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.PCM.Raise.raise @u0 @u1 @x2 @x3 @x4)
     (FStar.PCM.Mkpcm
      @u1
      (Pulse.Lib.Raise.raise_t @u0 @u1 @x3 @x2)
      (FStar.PCM.Mkpcm_
       @u1
       (Pulse.Lib.Raise.raise_t @u0 @u1 @x3 @x2)
       (Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0 @u0 @u1 @x3 @x2 @x4)
       (Tm_abs_604cb9e545095d4b4978114e0e41888f @u0 @u1 @x3 @x2 @x4)
       (Pulse.Lib.Raise.raise_val
        @u0
        @u1
        @x2
        @x3
        (FStar.PCM.__proj__Mkpcm___item__one @u0 @x2 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x2 @x4))))
      (Tm_abs_3647518645724760eff52c0c3fb5e874 @u0 @u1 @x3 @x2 @x4)
      (Tm_abs_458637adb5e458fc61786dced9345dc5 @u0 @u1 @x3 @x2 @x4)
      (Tm_abs_44784ce4651b3270882dd2041f45977b @u0 @u1 @x3 @x2 @x4)
      (Tm_abs_acb2545779cf4f0b0f51a4145d8a6f38 @u0 @u1 @x3 @x2 @x4)
      (Tm_abs_2c3076a48dae13d275b20121ad42f27a @u0 @u1 @x3 @x2 @x4)))
    :pattern ((Pulse.Lib.PCM.Raise.raise @u0 @u1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.PCM.Raise.raise))
  :named equation_Pulse.Lib.PCM.Raise.raise))
; Equation for Pulse.Lib.SmallType.of_small_type
;;; Fact-ids: Name Pulse.Lib.SmallType.of_small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.SmallType.fst(32,9-32,22); use=Pulse.Lib.SmallType.fst(32,9-32,22)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.SmallType.of_small_type @u0 @x1) @x1)
    :pattern ((Pulse.Lib.SmallType.of_small_type @u0 @x1))
    :qid equation_Pulse.Lib.SmallType.of_small_type))
  :named equation_Pulse.Lib.SmallType.of_small_type))
; Equation for Pulse.Lib.SmallType.small_type
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.SmallType.fst(21,4-21,14); use=Pulse.Lib.SmallType.fst(21,4-21,14)
  (forall ((@u0 Universe))
   (! (=
     (Pulse.Lib.SmallType.small_type @u0)
     (Pulse.Lib.Raise.raisable @u0 (U_succ (U_succ (U_succ U_zero)))))
    :pattern ((Pulse.Lib.SmallType.small_type @u0))
    :qid equation_Pulse.Lib.SmallType.small_type))
  :named equation_Pulse.Lib.SmallType.small_type))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.PCM.fst(72,2-72,7)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0)
     (Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__assoc))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__assoc))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.PCM.fst(73,2-73,9)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0)
     (Tm_arrow_06d2907cbb5863ab73048851a76ab80b @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__assoc_r))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__assoc_r))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.PCM.fst(71,2-71,6)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__comm@tok @u0)
     (Tm_arrow_62d86040895b3df6489c87f48a2a09f7 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__comm))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__comm))
; function token typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(74,2-74,9); use=FStar.PCM.fst(74,2-74,9)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0)
     (Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 @u0))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0))
    :qid function_token_typing_FStar.PCM.__proj__Mkpcm__item__is_unit))
  :named function_token_typing_FStar.PCM.__proj__Mkpcm__item__is_unit))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! (HasType Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref (Tm_type U_zero))
  :named function_token_typing_Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,4-22,12); use=Pulse.Lib.Raise.fsti(22,4-22,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.Raise.raisable @u0 @u1)
     (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1))
    :pattern ((Pulse.Lib.Raise.raisable @u0 @u1))
    :qid function_token_typing_Pulse.Lib.Raise.raisable))
  :named function_token_typing_Pulse.Lib.Raise.raisable))
; function token typing
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.SmallType.fst(21,4-21,14); use=Pulse.Lib.SmallType.fst(21,4-21,14)
  (forall ((@u0 Universe))
   (! (HasType (Pulse.Lib.SmallType.small_type @u0) (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0))
    :pattern ((Pulse.Lib.SmallType.small_type @u0))
    :qid function_token_typing_Pulse.Lib.SmallType.small_type))
  :named function_token_typing_Pulse.Lib.SmallType.small_type))
; haseq for Tm_refine_1644f3f6678397262104aff4e87dd7c4
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.SmallType.fst(21,19-21,27)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0)))
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0))))
    :qid haseqTm_refine_1644f3f6678397262104aff4e87dd7c4))
  :named haseqTm_refine_1644f3f6678397262104aff4e87dd7c4))
; haseq for Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=Pulse.Lib.PCM.Raise.fst(9,4-11,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u1 (Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u1 (Pulse.Lib.Raise.raise_t @u0 @u1 @x4 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u1 (Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_c4febb71ebd222047a3fac6cb8c5e87b))
  :named haseqTm_refine_c4febb71ebd222047a3fac6cb8c5e87b))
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
; haseq for Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fsti(22,15-22,54)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1)))
     (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
    :pattern
     ((Valid (Prims.hasEq (U_succ U_zero) (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1))))
    :qid haseqTm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named haseqTm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
; interpretation_Tm_abs_2c3076a48dae13d275b20121ad42f27a
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(19,23-19,51); use=Pulse.Lib.PCM.Raise.fst(19,23-19,51)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_2c3076a48dae13d275b20121ad42f27a @u1 @u2 @x3 @x4 @x5) @x0)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u1) @x4) @x5)
      (Pulse.Lib.Raise.downgrade_val @u1 @u2 @x4 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_2c3076a48dae13d275b20121ad42f27a @u1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_2c3076a48dae13d275b20121ad42f27a))
  :named interpretation_Tm_abs_2c3076a48dae13d275b20121ad42f27a))
; interpretation_Tm_abs_354a819522f872db8c68944308e6cf00
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.pts_to; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(32,34-32,104); use=Pulse.Lib.GhostPCMReference.fst(32,34-32,104)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_354a819522f872db8c68944308e6cf00 @u1 @x2 @x3 @x4 @x5) @x0)
     (Pulse.Lib.Core.op_Star_Star
      (Pulse.Lib.Core.Refs.ghost_pcm_pts_to
       (Pulse.Lib.Raise.raise_t
        @u1
        (U_succ (U_succ (U_succ U_zero)))
        (Pulse.Lib.SmallType.of_small_type @u1 @x0)
        @x2)
       (Pulse.Lib.PCM.Raise.raise
        @u1
        (U_succ (U_succ (U_succ U_zero)))
        @x2
        (Pulse.Lib.SmallType.of_small_type @u1 @x0)
        @x3)
       @x4
       (Pulse.Lib.Raise.raise_val
        @u1
        (U_succ (U_succ (U_succ U_zero)))
        @x2
        (Pulse.Lib.SmallType.of_small_type @u1 @x0)
        @x5))
      (Pulse.Lib.GhostPCMReference.small_token @u1 @x0)))
    :pattern ((ApplyTT (Tm_abs_354a819522f872db8c68944308e6cf00 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_354a819522f872db8c68944308e6cf00))
  :named interpretation_Tm_abs_354a819522f872db8c68944308e6cf00))
; interpretation_Tm_abs_3647518645724760eff52c0c3fb5e874
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(15,23-15,69); use=Pulse.Lib.PCM.Raise.fst(15,23-15,69)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_3647518645724760eff52c0c3fb5e874 @u2 @u3 @x4 @x5 @x6) @x0) @x1)
     (ApplyTT
      (ApplyTT
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__comm@tok @u2) @x5) @x6)
       (Pulse.Lib.Raise.downgrade_val @u2 @u3 @x5 @x4 @x0))
      (Pulse.Lib.Raise.downgrade_val @u2 @u3 @x5 @x4 @x1)))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_3647518645724760eff52c0c3fb5e874 @u2 @u3 @x4 @x5 @x6) @x0) @x1))
    :qid interpretation_Tm_abs_3647518645724760eff52c0c3fb5e874))
  :named interpretation_Tm_abs_3647518645724760eff52c0c3fb5e874))
; interpretation_Tm_abs_44784ce4651b3270882dd2041f45977b
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(17,28-17,97); use=Pulse.Lib.PCM.Raise.fst(17,28-17,97)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_44784ce4651b3270882dd2041f45977b @u3 @u4 @x5 @x6 @x7) @x0) @x1)
      @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u3) @x6) @x7)
        (Pulse.Lib.Raise.downgrade_val @u3 @u4 @x6 @x5 @x0))
       (Pulse.Lib.Raise.downgrade_val @u3 @u4 @x6 @x5 @x1))
      (Pulse.Lib.Raise.downgrade_val @u3 @u4 @x6 @x5 @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_44784ce4651b3270882dd2041f45977b @u3 @u4 @x5 @x6 @x7) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_44784ce4651b3270882dd2041f45977b))
  :named interpretation_Tm_abs_44784ce4651b3270882dd2041f45977b))
; interpretation_Tm_abs_458637adb5e458fc61786dced9345dc5
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(16,26-16,93); use=Pulse.Lib.PCM.Raise.fst(16,26-16,93)
  (forall
    ((@x0 Term) (@x1 Term) (@x2 Term) (@u3 Universe) (@u4 Universe) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (ApplyTT
      (ApplyTT (ApplyTT (Tm_abs_458637adb5e458fc61786dced9345dc5 @u3 @u4 @x5 @x6 @x7) @x0) @x1)
      @x2)
     (ApplyTT
      (ApplyTT
       (ApplyTT
        (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u3) @x6) @x7)
        (Pulse.Lib.Raise.downgrade_val @u3 @u4 @x6 @x5 @x0))
       (Pulse.Lib.Raise.downgrade_val @u3 @u4 @x6 @x5 @x1))
      (Pulse.Lib.Raise.downgrade_val @u3 @u4 @x6 @x5 @x2)))
    :pattern
     ((ApplyTT
       (ApplyTT (ApplyTT (Tm_abs_458637adb5e458fc61786dced9345dc5 @u3 @u4 @x5 @x6 @x7) @x0) @x1)
       @x2))
    :qid interpretation_Tm_abs_458637adb5e458fc61786dced9345dc5))
  :named interpretation_Tm_abs_458637adb5e458fc61786dced9345dc5))
; interpretation_Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(9,29-9,81); use=Pulse.Lib.PCM.Raise.fst(9,29-9,81)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0 @u2 @u3 @x4 @x5 @x6) @x0) @x1)
     (FStar.PCM.composable
      @u2
      @x5
      @x6
      (Pulse.Lib.Raise.downgrade_val @u2 @u3 @x5 @x4 @x0)
      (Pulse.Lib.Raise.downgrade_val @u2 @u3 @x5 @x4 @x1)))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0 @u2 @u3 @x4 @x5 @x6) @x0) @x1))
    :qid interpretation_Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0))
  :named interpretation_Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0))
; interpretation_Tm_abs_604cb9e545095d4b4978114e0e41888f
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(10,21-10,79); use=Pulse.Lib.PCM.Raise.fst(10,21-10,79)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (ApplyTT (Tm_abs_604cb9e545095d4b4978114e0e41888f @u2 @u3 @x4 @x5 @x6) @x0) @x1)
     (Pulse.Lib.Raise.raise_val
      @u2
      @u3
      @x5
      @x4
      (FStar.PCM.op
       @u2
       @x5
       @x6
       (Pulse.Lib.Raise.downgrade_val @u2 @u3 @x5 @x4 @x0)
       (Pulse.Lib.Raise.downgrade_val @u2 @u3 @x5 @x4 @x1))))
    :pattern
     ((ApplyTT (ApplyTT (Tm_abs_604cb9e545095d4b4978114e0e41888f @u2 @u3 @x4 @x5 @x6) @x0) @x1))
    :qid interpretation_Tm_abs_604cb9e545095d4b4978114e0e41888f))
  :named interpretation_Tm_abs_604cb9e545095d4b4978114e0e41888f))
; interpretation_Tm_abs_acb2545779cf4f0b0f51a4145d8a6f38
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(18,24-18,53); use=Pulse.Lib.PCM.Raise.fst(18,24-18,53)
  (forall ((@x0 Term) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_acb2545779cf4f0b0f51a4145d8a6f38 @u1 @u2 @x3 @x4 @x5) @x0)
     (ApplyTT
      (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u1) @x4) @x5)
      (Pulse.Lib.Raise.downgrade_val @u1 @u2 @x4 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_acb2545779cf4f0b0f51a4145d8a6f38 @u1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_acb2545779cf4f0b0f51a4145d8a6f38))
  :named interpretation_Tm_abs_acb2545779cf4f0b0f51a4145d8a6f38))
; kinding_Tm_arrow_06d2907cbb5863ab73048851a76ab80b
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-73,24); use=FStar.PCM.fst(69,5-73,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_06d2907cbb5863ab73048851a76ab80b @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_06d2907cbb5863ab73048851a76ab80b @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_06d2907cbb5863ab73048851a76ab80b))
  :named kinding_Tm_arrow_06d2907cbb5863ab73048851a76ab80b))
; kinding_Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(43,63-43,80); use=Pulse.Lib.PCM.Raise.fst(9,45-9,58)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc @u0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc @u0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc))
  :named kinding_Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc))
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; kinding_Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(8,18-8,39); use=Pulse.Lib.PCM.Raise.fst(14,4-19,53)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83 @u0 @u1 @x2 @x3) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83 @u0 @u1 @x2 @x3) (Tm_type @u1)))
    :qid kinding_Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83))
  :named kinding_Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83))
; kinding_Tm_arrow_62d86040895b3df6489c87f48a2a09f7
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-71,24); use=FStar.PCM.fst(69,5-71,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_62d86040895b3df6489c87f48a2a09f7 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_62d86040895b3df6489c87f48a2a09f7 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_62d86040895b3df6489c87f48a2a09f7))
  :named kinding_Tm_arrow_62d86040895b3df6489c87f48a2a09f7))
; kinding_Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=Pulse.Lib.PCM.Raise.fst(9,4-11,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1))
    :pattern
     ((HasType (Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0 @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :qid kinding_Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0))
  :named kinding_Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0))
; kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,18-95,40); use=Pulse.Lib.Core.fsti(95,29-95,40)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType
     (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1)
     (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1)))
    :pattern
     ((HasType
       (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x0 @u1)
       (Tm_type (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) @u1))))
    :qid kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
  :named kinding_Tm_arrow_8f4d0c93d793badb913a85a0bb821c13))
; kinding_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-74,24); use=FStar.PCM.fst(69,5-74,24)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530))
  :named kinding_Tm_arrow_cc61fa537fe8d1ac6c802e1542c77530))
; kinding_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-72,22); use=FStar.PCM.fst(69,5-72,22)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd))
  :named kinding_Tm_arrow_d42b350e41c46b7180ae69b639b5e1bd))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; kinding_Tm_arrow_f7d39627dba906c20227057e9f090db5
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.small_token; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(28,23-28,37); use=Pulse.Lib.GhostPCMReference.fst(28,23-28,44)
  (forall ((@u0 Universe))
   (! (HasType
     (Tm_arrow_f7d39627dba906c20227057e9f090db5 @u0)
     (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero))))))
    :pattern
     ((HasType
       (Tm_arrow_f7d39627dba906c20227057e9f090db5 @u0)
       (Tm_type (U_succ (U_succ (U_succ (U_succ U_zero)))))))
    :qid kinding_Tm_arrow_f7d39627dba906c20227057e9f090db5))
  :named kinding_Tm_arrow_f7d39627dba906c20227057e9f090db5))
; Lemma: Pulse.Lib.Core.timeless_exists
;;; Fact-ids: Name Pulse.Lib.Core.timeless_exists; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0))
      ;; def=Pulse.Lib.Core.fsti(99,14-99,38); use=Pulse.Lib.Core.fsti(99,14-99,38)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x1)
         ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fsti(99,24-99,38)
         (Valid
          ;; def=Pulse.Lib.Core.fsti(99,24-99,38); use=Pulse.Lib.Core.fsti(99,24-99,38)
          (Pulse.Lib.Core.timeless (ApplyTT @x2 @x3))))
        :qid lemma_Pulse.Lib.Core.timeless_exists.1)))
     ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fsti(100,13-100,40)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(100,13-100,40); use=Pulse.Lib.Core.fsti(100,13-100,40)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2)))
    :qid lemma_Pulse.Lib.Core.timeless_exists))
  :named lemma_Pulse.Lib.Core.timeless_exists))
; Lemma: Pulse.Lib.Core.timeless_star
;;; Fact-ids: Name Pulse.Lib.Core.timeless_star; Namespace Pulse.Lib.Core
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 Pulse.Lib.Core.slprop)
      (HasType @x1 Pulse.Lib.Core.slprop)
      ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,14-91,24); use=Pulse.Lib.Core.fsti(91,14-91,24)
       (Pulse.Lib.Core.timeless @x0))
      ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
      (Valid
       ;; def=Pulse.Lib.Core.fsti(91,28-91,38); use=Pulse.Lib.Core.fsti(91,28-91,38)
       (Pulse.Lib.Core.timeless @x1)))
     ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
     (Valid
      ;; def=Pulse.Lib.Core.fsti(92,13-92,30); use=Pulse.Lib.Core.fsti(92,13-92,30)
      (Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1))))
    :pattern ((Pulse.Lib.Core.timeless (Pulse.Lib.Core.op_Star_Star @x0 @x1)))
    :qid lemma_Pulse.Lib.Core.timeless_star))
  :named lemma_Pulse.Lib.Core.timeless_star))
; Lemma: Pulse.Lib.Raise.downgrade_val_raise_val
;;; Fact-ids: Name Pulse.Lib.Raise.downgrade_val_raise_val; Namespace Pulse.Lib.Raise
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Pulse.Lib.Raise.raisable @u0 @u1))
      (HasType @x4 @x2))
     ;; def=Pulse.Lib.Raise.fsti(46,8-46,42); use=Pulse.Lib.Raise.fsti(46,8-46,42)
     (=
      (Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 (Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 @x4))
      @x4))
    :pattern ((Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 @x4))
    :qid lemma_Pulse.Lib.Raise.downgrade_val_raise_val))
  :named lemma_Pulse.Lib.Raise.downgrade_val_raise_val))
; Lemma: Pulse.Lib.Raise.raise_val_downgrade_val
;;; Fact-ids: Name Pulse.Lib.Raise.raise_val_downgrade_val; Namespace Pulse.Lib.Raise
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Pulse.Lib.Raise.raisable @u0 @u1))
      (HasType @x4 (Pulse.Lib.Raise.raise_t @u0 @u1 @x3 @x2)))
     ;; def=Pulse.Lib.Raise.fsti(49,8-49,42); use=Pulse.Lib.Raise.fsti(49,8-49,42)
     (=
      (Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 (Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 @x4))
      @x4))
    :pattern ((Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 @x4))
    :qid lemma_Pulse.Lib.Raise.raise_val_downgrade_val))
  :named lemma_Pulse.Lib.Raise.raise_val_downgrade_val))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.PCM.fst(72,2-72,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2) (FStar.PCM.Mkpcm_@assoc @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@assoc))
  :named proj_equation_FStar.PCM.Mkpcm_@assoc))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.PCM.fst(73,2-73,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2) (FStar.PCM.Mkpcm_@assoc_r @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@assoc_r))
  :named proj_equation_FStar.PCM.Mkpcm_@assoc_r))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.PCM.fst(71,2-71,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2) (FStar.PCM.Mkpcm_@comm @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@comm))
  :named proj_equation_FStar.PCM.Mkpcm_@comm))
; Projector equation
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(74,2-74,9); use=FStar.PCM.fst(74,2-74,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2) (FStar.PCM.Mkpcm_@is_unit @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@is_unit))
  :named proj_equation_FStar.PCM.Mkpcm_@is_unit))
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
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.SmallType.fst(21,19-21,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u2))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.SmallType.fst(21,19-21,27)
      (Valid
       ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.SmallType.fst(21,19-21,27)
       (FStar.Nonempty.nonempty
        (U_max (U_succ (U_succ (U_succ (U_succ U_zero)))) (U_succ @u2))
        (Tm_type (U_max (U_succ (U_succ (U_succ U_zero))) @u2))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u2)))
    :qid refinement_interpretation_Tm_refine_1644f3f6678397262104aff4e87dd7c4))
  :named refinement_interpretation_Tm_refine_1644f3f6678397262104aff4e87dd7c4))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=Pulse.Lib.PCM.Raise.fst(9,4-11,30)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Raise.raise_t @u2 @u3 @x6 @x4))
      ;; def=Pulse.Lib.PCM.Raise.fst(9,29-9,81); use=Pulse.Lib.PCM.Raise.fst(9,29-9,81)
      (Valid
       ;; def=Pulse.Lib.PCM.Raise.fst(9,29-9,81); use=Pulse.Lib.PCM.Raise.fst(9,29-9,81)
       (FStar.PCM.composable
        @u2
        @x4
        @x5
        (Pulse.Lib.Raise.downgrade_val @u2 @u3 @x4 @x6 @x7)
        (Pulse.Lib.Raise.downgrade_val @u2 @u3 @x4 @x6 @x1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b))
  :named refinement_interpretation_Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b))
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
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fsti(22,15-22,54)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u2 @u3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.Raise.fsti(22,25-22,52)
      (Valid
       ;; def=Pulse.Lib.Raise.fsti(22,25-22,52); use=Pulse.Lib.Raise.fsti(22,25-22,52)
       (FStar.Nonempty.nonempty (U_max (U_succ @u2) (U_succ @u3)) (Tm_type (U_max @u2 @u3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u2 @u3)))
    :qid refinement_interpretation_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named refinement_interpretation_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.SmallType.fst(21,19-21,27)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0) (Tm_type (U_succ U_zero)))
    :pattern ((HasType (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_1644f3f6678397262104aff4e87dd7c4))
  :named refinement_kinding_Tm_refine_1644f3f6678397262104aff4e87dd7c4))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=Pulse.Lib.PCM.Raise.fst(9,4-11,30)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u1))
    :pattern
     ((HasType (Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b))
  :named refinement_kinding_Tm_refine_c4febb71ebd222047a3fac6cb8c5e87b))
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
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,15-22,54); use=Pulse.Lib.Raise.fsti(22,15-22,54)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1) (Tm_type (U_succ U_zero)))
    :pattern
     ((HasType (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1) (Tm_type (U_succ U_zero))))
    :qid refinement_kinding_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
  :named refinement_kinding_Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.PCM.fst(72,2-72,7)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.PCM.fst(72,2-72,7)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.PCM.fst(73,2-73,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.PCM.fst(73,2-73,9)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc_r.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc_r))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__assoc_r))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.PCM.fst(71,2-71,6)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.PCM.fst(71,2-71,6)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__comm@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__comm@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__comm.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__comm))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__comm))
; Name-token correspondence
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(74,2-74,9); use=FStar.PCM.fst(74,2-74,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.PCM.fst(74,2-74,9); use=FStar.PCM.fst(74,2-74,9)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0) @x1) @x2)
       (FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0) @x1) @x2))
      :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2))
      :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__is_unit.1))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit@tok @u0))
    :qid token_correspondence_FStar.PCM.__proj__Mkpcm__item__is_unit))
  :named token_correspondence_FStar.PCM.__proj__Mkpcm__item__is_unit))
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
; tot_fun_Tm_abs_3647518645724760eff52c0c3fb5e874
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(15,23-15,69); use=Pulse.Lib.PCM.Raise.fst(15,23-15,69)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (IsTotFun (Tm_abs_3647518645724760eff52c0c3fb5e874 @u0 @u1 @x2 @x3 @x4))
    :pattern ((Tm_abs_3647518645724760eff52c0c3fb5e874 @u0 @u1 @x2 @x3 @x4))
    :qid tot_fun_Tm_abs_3647518645724760eff52c0c3fb5e874))
  :named tot_fun_Tm_abs_3647518645724760eff52c0c3fb5e874))
; tot_fun_Tm_abs_44784ce4651b3270882dd2041f45977b
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(17,28-17,97); use=Pulse.Lib.PCM.Raise.fst(17,28-17,97)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (and
     (IsTotFun (Tm_abs_44784ce4651b3270882dd2041f45977b @u0 @u1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.PCM.Raise.fst(17,28-17,97); use=Pulse.Lib.PCM.Raise.fst(17,28-17,97)
     (forall ((@x5 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_44784ce4651b3270882dd2041f45977b @u0 @u1 @x2 @x3 @x4) @x5))
       :pattern ((ApplyTT (Tm_abs_44784ce4651b3270882dd2041f45977b @u0 @u1 @x2 @x3 @x4) @x5))
       :qid tot_fun_Tm_abs_44784ce4651b3270882dd2041f45977b.1)))
    :pattern ((Tm_abs_44784ce4651b3270882dd2041f45977b @u0 @u1 @x2 @x3 @x4))
    :qid tot_fun_Tm_abs_44784ce4651b3270882dd2041f45977b))
  :named tot_fun_Tm_abs_44784ce4651b3270882dd2041f45977b))
; tot_fun_Tm_abs_458637adb5e458fc61786dced9345dc5
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(16,26-16,93); use=Pulse.Lib.PCM.Raise.fst(16,26-16,93)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (and
     (IsTotFun (Tm_abs_458637adb5e458fc61786dced9345dc5 @u0 @u1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.PCM.Raise.fst(16,26-16,93); use=Pulse.Lib.PCM.Raise.fst(16,26-16,93)
     (forall ((@x5 Term))
      (! (IsTotFun (ApplyTT (Tm_abs_458637adb5e458fc61786dced9345dc5 @u0 @u1 @x2 @x3 @x4) @x5))
       :pattern ((ApplyTT (Tm_abs_458637adb5e458fc61786dced9345dc5 @u0 @u1 @x2 @x3 @x4) @x5))
       :qid tot_fun_Tm_abs_458637adb5e458fc61786dced9345dc5.1)))
    :pattern ((Tm_abs_458637adb5e458fc61786dced9345dc5 @u0 @u1 @x2 @x3 @x4))
    :qid tot_fun_Tm_abs_458637adb5e458fc61786dced9345dc5))
  :named tot_fun_Tm_abs_458637adb5e458fc61786dced9345dc5))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.Nonempty.nonempty; Namespace FStar.Nonempty
(assert
 (! ;; def=FStar.Nonempty.fsti(18,4-18,12); use=FStar.Nonempty.fsti(18,4-18,12)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies (HasType @x1 (Tm_type @u0)) (HasType (FStar.Nonempty.nonempty @u0 @x1) Prims.prop))
    :pattern ((FStar.Nonempty.nonempty @u0 @x1))
    :qid typing_FStar.Nonempty.nonempty))
  :named typing_FStar.Nonempty.nonempty))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(72,2-72,7); use=FStar.PCM.fst(72,2-72,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2)
      (FStar.PCM.lem_assoc_l @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__assoc))
  :named typing_FStar.PCM.__proj__Mkpcm__item__assoc))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__assoc_r; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(73,2-73,9); use=FStar.PCM.fst(73,2-73,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2)
      (FStar.PCM.lem_assoc_r @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__assoc_r @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__assoc_r))
  :named typing_FStar.PCM.__proj__Mkpcm__item__assoc_r))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__comm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(71,2-71,6); use=FStar.PCM.fst(71,2-71,6)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2)
      (FStar.PCM.lem_commutative @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__comm @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__comm))
  :named typing_FStar.PCM.__proj__Mkpcm__item__comm))
; free var typing
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__is_unit; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(74,2-74,9); use=FStar.PCM.fst(74,2-74,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2)
      (FStar.PCM.lem_is_unit @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__is_unit @u0 @x1 @x2))
    :qid typing_FStar.PCM.__proj__Mkpcm__item__is_unit))
  :named typing_FStar.PCM.__proj__Mkpcm__item__is_unit))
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
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named typing_Prims.l_True))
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
;;; Fact-ids: Name Pulse.Lib.Core.op_Star_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(87,6-87,8); use=Pulse.Lib.Core.fsti(87,6-87,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Pulse.Lib.Core.slprop) (HasType @x1 Pulse.Lib.Core.slprop))
     (HasType (Pulse.Lib.Core.op_Star_Star @x0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_Star_Star @x0 @x1))
    :qid typing_Pulse.Lib.Core.op_Star_Star))
  :named typing_Pulse.Lib.Core.op_Star_Star))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.op_exists_Star; Namespace Pulse.Lib.Core
(assert
 (! ;; def=Pulse.Lib.Core.fsti(95,6-95,13); use=Pulse.Lib.Core.fsti(95,6-95,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_8f4d0c93d793badb913a85a0bb821c13 @x1 @u0)))
     (HasType (Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.Core.op_exists_Star @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Core.op_exists_Star))
  :named typing_Pulse.Lib.Core.op_exists_Star))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! (HasType Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref (Tm_type U_zero))
  :named typing_Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17); use=Pulse.Lib.GhostPCMReference.fsti(30,4-30,17)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
  :named typing_Pulse.Lib.GhostPCMReference.ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.gref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8); use=Pulse.Lib.GhostPCMReference.fsti(40,4-40,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2) (Tm_type U_zero)))
    :pattern ((Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostPCMReference.gref))
  :named typing_Pulse.Lib.GhostPCMReference.gref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.pts_to; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(31,4-31,10); use=Pulse.Lib.GhostPCMReference.fst(31,4-31,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (Pulse.Lib.GhostPCMReference.gref @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.GhostPCMReference.pts_to @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.GhostPCMReference.pts_to))
  :named typing_Pulse.Lib.GhostPCMReference.pts_to))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.small_token; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(28,4-28,15); use=Pulse.Lib.GhostPCMReference.fst(28,4-28,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Pulse.Lib.SmallType.small_type @u0))
     (HasType (Pulse.Lib.GhostPCMReference.small_token @u0 @x1) Pulse.Lib.Core.slprop))
    :pattern ((Pulse.Lib.GhostPCMReference.small_token @u0 @x1))
    :qid typing_Pulse.Lib.GhostPCMReference.small_token))
  :named typing_Pulse.Lib.GhostPCMReference.small_token))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(6,4-6,9); use=Pulse.Lib.PCM.Raise.fst(6,4-6,9)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Pulse.Lib.Raise.raisable @u0 @u1))
      (HasType @x4 (FStar.PCM.pcm @u0 @x2)))
     (HasType
      (Pulse.Lib.PCM.Raise.raise @u0 @u1 @x2 @x3 @x4)
      (FStar.PCM.pcm @u1 (Pulse.Lib.Raise.raise_t @u0 @u1 @x3 @x2))))
    :pattern ((Pulse.Lib.PCM.Raise.raise @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.PCM.Raise.raise))
  :named typing_Pulse.Lib.PCM.Raise.raise))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.downgrade_val; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(43,4-43,17); use=Pulse.Lib.Raise.fsti(43,4-43,17)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Pulse.Lib.Raise.raisable @u0 @u1))
      (HasType @x4 (Pulse.Lib.Raise.raise_t @u0 @u1 @x3 @x2)))
     (HasType (Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 @x4) @x2))
    :pattern ((Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Raise.downgrade_val))
  :named typing_Pulse.Lib.Raise.downgrade_val))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.raisable; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(22,4-22,12); use=Pulse.Lib.Raise.fsti(22,4-22,12)
  (forall ((@u0 Universe) (@u1 Universe))
   (! (HasType
     (Pulse.Lib.Raise.raisable @u0 @u1)
     (Tm_refine_f5f4f81b6e053a3c0cb73337f37d0b66 @u0 @u1))
    :pattern ((Pulse.Lib.Raise.raisable @u0 @u1))
    :qid typing_Pulse.Lib.Raise.raisable))
  :named typing_Pulse.Lib.Raise.raisable))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.raise_t; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(35,4-35,11); use=Pulse.Lib.Raise.fsti(35,4-35,11)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Pulse.Lib.Raise.raisable @u0 @u1)) (HasType @x3 (Tm_type @u0)))
     (HasType (Pulse.Lib.Raise.raise_t @u0 @u1 @x2 @x3) (Tm_type @u1)))
    :pattern ((Pulse.Lib.Raise.raise_t @u0 @u1 @x2 @x3))
    :qid typing_Pulse.Lib.Raise.raise_t))
  :named typing_Pulse.Lib.Raise.raise_t))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.raise_val; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(39,4-39,13); use=Pulse.Lib.Raise.fsti(39,4-39,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Pulse.Lib.Raise.raisable @u0 @u1))
      (HasType @x4 @x2))
     (HasType
      (Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 @x4)
      (Pulse.Lib.Raise.raise_t @u0 @u1 @x3 @x2)))
    :pattern ((Pulse.Lib.Raise.raise_val @u0 @u1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Raise.raise_val))
  :named typing_Pulse.Lib.Raise.raise_val))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SmallType.of_small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.SmallType.fst(32,9-32,22); use=Pulse.Lib.SmallType.fst(32,9-32,22)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Pulse.Lib.SmallType.small_type @u0))
     (HasType
      (Pulse.Lib.SmallType.of_small_type @u0 @x1)
      (Pulse.Lib.Raise.raisable @u0 (U_succ (U_succ (U_succ U_zero))))))
    :pattern ((Pulse.Lib.SmallType.of_small_type @u0 @x1))
    :qid typing_Pulse.Lib.SmallType.of_small_type))
  :named typing_Pulse.Lib.SmallType.of_small_type))
; free var typing
;;; Fact-ids: Name Pulse.Lib.SmallType.small_type; Namespace Pulse.Lib.SmallType
(assert
 (! ;; def=Pulse.Lib.SmallType.fst(21,4-21,14); use=Pulse.Lib.SmallType.fst(21,4-21,14)
  (forall ((@u0 Universe))
   (! (HasType (Pulse.Lib.SmallType.small_type @u0) (Tm_refine_1644f3f6678397262104aff4e87dd7c4 @u0))
    :pattern ((Pulse.Lib.SmallType.small_type @u0))
    :qid typing_Pulse.Lib.SmallType.small_type))
  :named typing_Pulse.Lib.SmallType.small_type))
; typing_Tm_abs_2c3076a48dae13d275b20121ad42f27a
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(19,23-19,51); use=Pulse.Lib.PCM.Raise.fst(19,23-19,51)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_2c3076a48dae13d275b20121ad42f27a @u0 @u1 @x2 @x3 @x4)
     (Tm_arrow_58ab6a97169a080568dbe8ffe4dfea83 @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_2c3076a48dae13d275b20121ad42f27a @u0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_2c3076a48dae13d275b20121ad42f27a))
  :named typing_Tm_abs_2c3076a48dae13d275b20121ad42f27a))
; typing_Tm_abs_354a819522f872db8c68944308e6cf00
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.pts_to; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(32,34-32,104); use=Pulse.Lib.GhostPCMReference.fst(32,34-32,104)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_354a819522f872db8c68944308e6cf00 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_f7d39627dba906c20227057e9f090db5 @u0))
    :pattern ((Tm_abs_354a819522f872db8c68944308e6cf00 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_354a819522f872db8c68944308e6cf00))
  :named typing_Tm_abs_354a819522f872db8c68944308e6cf00))
; typing_Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(9,29-9,81); use=Pulse.Lib.PCM.Raise.fst(9,29-9,81)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0 @u0 @u1 @x2 @x3 @x4)
     (Tm_arrow_1a9d150c1c7bfc8d906bc8c4295220dc @u0 @u1 @x2 @x3))
    :pattern ((Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0 @u0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0))
  :named typing_Tm_abs_4b0db3cbbdeb0e1983509ce6a92ad7a0))
; typing_Tm_abs_604cb9e545095d4b4978114e0e41888f
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(10,21-10,79); use=Pulse.Lib.PCM.Raise.fst(10,21-10,79)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_604cb9e545095d4b4978114e0e41888f @u0 @u1 @x2 @x3 @x4)
     (Tm_arrow_89d04a0c143b1b460060e60c6aed2fe0 @u0 @u1 @x2 @x3 @x4))
    :pattern ((Tm_abs_604cb9e545095d4b4978114e0e41888f @u0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_604cb9e545095d4b4978114e0e41888f))
  :named typing_Tm_abs_604cb9e545095d4b4978114e0e41888f))
(push) ;; push{1
; universe local constant
(declare-fun uu___137 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (r: Pulse.Lib.GhostPCMReference.gref p) (v: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.Core.timeless (Pulse.Lib.GhostPCMReference.pts_to r v) ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         Pulse.Lib.GhostPCMReference.pts_to r v ==
;         (exists* (inst: Pulse.Lib.SmallType.small_type).
;             Pulse.Lib.Core.Refs.ghost_pcm_pts_to r (Pulse.Lib.Raise.raise_val v) **
;             Pulse.Lib.GhostPCMReference.small_token inst) ==>
;         p pure_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let pts_to_is_timeless’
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
       (HasType @x0 (Tm_type uu___137))
       (HasType @x1 (FStar.PCM.pcm uu___137 @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref uu___137 @x0 @x1))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
              (or
               label_2
               ;; def=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
               (Valid
                ;; def=Pulse.Lib.GhostPCMReference.fsti(63,8-63,31); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
                (Pulse.Lib.Core.timeless
                 (Pulse.Lib.GhostPCMReference.pts_to uu___137 @x0 @x1 @x2 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
         (forall ((@x5 Term))
          (! (implies
            (and
             (HasType @x5 Prims.unit)
             ;; def=Pulse.Lib.GhostPCMReference.fst(44,14-46,77); use=Pulse.Lib.GhostPCMReference.fst(44,2-44,13)
             (=
              (Pulse.Lib.GhostPCMReference.pts_to uu___137 @x0 @x1 @x2 @x3)
              (Pulse.Lib.Core.op_exists_Star
               U_zero
               (Pulse.Lib.SmallType.small_type uu___137)
               (Tm_abs_354a819522f872db8c68944308e6cf00 uu___137 @x0 @x1 @x2 @x3))))
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
            (Valid
             ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.GhostPCMReference.fst(44,2-46,77)
             (ApplyTT @x4 @x5)))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.pts_to_is_timeless, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_c44a36d521193702c821e83da6412907 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(52,4-52,23); use=Pulse.Lib.GhostPCMReference.fst(52,4-52,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_c44a36d521193702c821e83da6412907 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c44a36d521193702c821e83da6412907 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c44a36d521193702c821e83da6412907))
  :named refinement_kinding_Tm_refine_c44a36d521193702c821e83da6412907))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(52,4-52,23); use=Pulse.Lib.GhostPCMReference.fst(52,4-52,23)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c44a36d521193702c821e83da6412907 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(52,13-52,19); use=Pulse.Lib.GhostPCMReference.fst(52,13-52,19)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(52,13-52,19); use=Pulse.Lib.GhostPCMReference.fst(52,13-52,19)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c44a36d521193702c821e83da6412907 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_c44a36d521193702c821e83da6412907))
  :named refinement_interpretation_Tm_refine_c44a36d521193702c821e83da6412907))
; haseq for Tm_refine_c44a36d521193702c821e83da6412907
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(52,4-52,23); use=Pulse.Lib.GhostPCMReference.fst(52,4-52,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c44a36d521193702c821e83da6412907 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_c44a36d521193702c821e83da6412907 @u0 @x1 @x2))))
    :qid haseqTm_refine_c44a36d521193702c821e83da6412907))
  :named haseqTm_refine_c44a36d521193702c821e83da6412907))

; Encoding query formula : forall (a: Type) (pcm: FStar.PCM.pcm a) (inst: Pulse.Lib.SmallType.small_type) (x: a{pcm.refine x}).
;   (Pulse.Lib.PCM.Raise.raise pcm).refine (Pulse.Lib.Raise.raise_val x)
; Context: While encoding a query
; @Pulse.Lib.GhostPCMReference.fst(57,2-57,15): core_check_term_at_type
; @Pulse.Lib.GhostPCMReference.fst(57,2-57,59): st
; @Pulse.Lib.GhostPCMReference.fst(57,2-57,59): Tm_ST
; @Pulse.Lib.GhostPCMReference.fst(57,2-57,59): Tm_Return
; @Pulse.Lib.GhostPCMReference.fst(56,2-56,27): check_assert
; @Pulse.Lib.GhostPCMReference.fst(56,2-56,27): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostPCMReference.fst(56,2-57,60): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.alloc] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.SmallType.small_type a))
       (HasType @x3 (Tm_refine_c44a36d521193702c821e83da6412907 a @x0 @x1)))
      ;; def=Pulse.Lib.Core.Refs.fsti(178,16-178,28); use=Pulse.Lib.GhostPCMReference.fst(57,4-57,15)
      (or
       label_1
       ;; def=Pulse.Lib.Core.Refs.fsti(178,16-178,28); use=Pulse.Lib.GhostPCMReference.fst(57,4-57,15)
       (Valid
        ;; def=Pulse.Lib.Core.Refs.fsti(178,16-178,28); use=Pulse.Lib.GhostPCMReference.fst(57,4-57,15)
        (ApplyTT
         (ApplyTT
          (ApplyTT
           (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero))))
           (Pulse.Lib.Raise.raise_t
            a
            (U_succ (U_succ (U_succ U_zero)))
            (Pulse.Lib.SmallType.of_small_type a @x2)
            @x0))
          (Pulse.Lib.PCM.Raise.raise
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (Pulse.Lib.SmallType.of_small_type a @x2)
           @x1))
         (Pulse.Lib.Raise.raise_val
          a
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          (Pulse.Lib.SmallType.of_small_type a @x2)
          @x3)))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.alloc, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.frame_compatible (Universe Term Term Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_5e34088d98854349f5dae273d3b32bf5 (Term Universe Term Term Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
; Equation for FStar.PCM.frame_compatible
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5)
     (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid defn_equation_FStar.PCM.frame_compatible))
  :named defn_equation_FStar.PCM.frame_compatible))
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
; Equation for FStar.PCM.frame_compatible
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Valid (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
     ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 @x1)
         ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
         (Valid
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
         ;; def=FStar.PCM.fst(143,12-143,29); use=FStar.PCM.fst(143,12-143,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6)))
        ;; def=FStar.PCM.fst(144,12-145,29); use=FStar.PCM.fst(144,12-145,29)
        (and
         ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
         (Valid
          ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x6))
         ;; def=FStar.PCM.fst(145,12-145,29); use=FStar.PCM.fst(145,12-145,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 @x5 @x6))))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
       :qid equation_FStar.PCM.frame_compatible.1)))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.PCM.frame_compatible))
  :named equation_FStar.PCM.frame_compatible))
; interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u2 @x3 @x4 @x5 @x6) @x0)
     (Prims.l_imp
      (Prims.l_and
       (FStar.PCM.composable @u2 @x1 @x3 (FStar.Ghost.reveal @u2 @x1 @x4) @x0)
       (Prims.eq2 @u2 @x1 @x5 (FStar.PCM.op @u2 @x1 @x3 (FStar.Ghost.reveal @u2 @x1 @x4) @x0)))
      (Prims.l_and
       (FStar.PCM.composable @u2 @x1 @x3 @x6 @x0)
       (Prims.eq2 @u2 @x1 @x5 (FStar.PCM.op @u2 @x1 @x3 @x6 @x0)))))
    :pattern ((ApplyTT (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
  :named interpretation_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5)))
     ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
     (forall ((@x6 Term))
      (! (implies
        (and
         (HasType @x6 @x1)
         ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
         (Valid
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
         ;; def=FStar.PCM.fst(143,12-143,29); use=FStar.PCM.fst(143,12-143,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6)))
        ;; def=FStar.PCM.fst(144,12-145,29); use=FStar.PCM.fst(144,12-145,29)
        (and
         ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
         (Valid
          ;; def=FStar.PCM.fst(144,12-144,32); use=FStar.PCM.fst(144,12-144,32)
          (FStar.PCM.composable @u0 @x1 @x2 @x5 @x6))
         ;; def=FStar.PCM.fst(145,12-145,29); use=FStar.PCM.fst(145,12-145,29)
         (= @x4 (FStar.PCM.op @u0 @x1 @x2 @x5 @x6))))
       :pattern ((FStar.PCM.composable @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x6))
       :qid l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7.1)))
    :pattern
     ((Valid
       (Prims.l_Forall @u0 @x1 (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x1 @u0 @x2 @x3 @x4 @x5))))
    :qid l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7))
  :named l_quant_interp_2c4088d37790534d9d0b3a3ee5ead7f7))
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
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(140,4-140,20); use=FStar.PCM.fst(140,4-140,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (FStar.Ghost.erased @u0 @x1))
      (HasType @x4 @x1)
      (HasType @x5 @x1))
     (HasType (FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5) Prims.prop))
    :pattern ((FStar.PCM.frame_compatible @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.PCM.frame_compatible))
  :named typing_FStar.PCM.frame_compatible))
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
; typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5
;;; Fact-ids: Name FStar.PCM.frame_compatible; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x0 @u1 @x2 @x3 @x4 @x5)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_5e34088d98854349f5dae273d3b32bf5 @x0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
  :named typing_Tm_abs_5e34088d98854349f5dae273d3b32bf5))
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
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_055853029e29f369efb06fc63f449a0f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29); use=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29); use=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
; haseq for Tm_refine_055853029e29f369efb06fc63f449a0f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29); use=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_055853029e29f369efb06fc63f449a0f))
  :named haseqTm_refine_055853029e29f369efb06fc63f449a0f))
(declare-fun Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57); use=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57); use=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31); use=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31); use=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31)
       (FStar.PCM.compatible @u2 @x3 @x4 @x1 @x5))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47); use=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47); use=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47)
       (FStar.PCM.frame_compatible @u2 @x3 @x4 (FStar.Ghost.hide @u2 @x3 @x6) @x5 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; haseq for Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57); use=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; v: a{compatible p x v} -> Prims.GTot (y: a{compatible p y v /\ frame_compatible p x v y})
(declare-fun Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd (Universe Term Term Term) Term)
; kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57); use=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern
     ((HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57); use=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5)))
    :qid Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57); use=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57); use=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_055853029e29f369efb06fc63f449a0f @u1 @x2 @x3 @x4))
        (HasType (ApplyTT @x0 @x5) (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u1 @x2 @x3 @x5 @x4)))
       :pattern ((ApplyTT @x0 @x5))
       :qid
        Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4)))
    :qid Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_60f2658f5f7b7c465d67bda3807d69ba (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named refinement_kinding_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named refinement_interpretation_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
; haseq for Tm_refine_60f2658f5f7b7c465d67bda3807d69ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named haseqTm_refine_60f2658f5f7b7c465d67bda3807d69ba))

; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref p)
;   (x: a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})))
;   (__: v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;   FStar.PCM.compatible p x __ /\ p.refine __ ==> FStar.PCM.compatible p x __
; Context: While encoding a query
; @Pulse.Lib.GhostPCMReference.fsti(86,11-86,17): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostPCMReference.fsti(74,0-86,25): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd a @x0 @x1 @x3))
       (HasType @x5 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba a @x0 @x1 @x3))
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30)
        (FStar.PCM.compatible a @x0 @x1 @x3 @x5))
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48)
        (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1) @x5)))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22)
        (FStar.PCM.compatible a @x0 @x1 @x3 @x5))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.0, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_055853029e29f369efb06fc63f449a0f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29); use=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29); use=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
; haseq for Tm_refine_055853029e29f369efb06fc63f449a0f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29); use=Pulse.Lib.GhostPCMReference.fsti(80,8-80,29)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_055853029e29f369efb06fc63f449a0f))
  :named haseqTm_refine_055853029e29f369efb06fc63f449a0f))
(declare-fun Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57); use=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57); use=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31); use=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31); use=Pulse.Lib.GhostPCMReference.fsti(81,21-81,31)
       (FStar.PCM.compatible @u2 @x3 @x4 @x1 @x5))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47); use=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47); use=Pulse.Lib.GhostPCMReference.fsti(82,21-82,47)
       (FStar.PCM.frame_compatible @u2 @x3 @x4 (FStar.Ghost.hide @u2 @x3 @x6) @x5 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; haseq for Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57); use=Pulse.Lib.GhostPCMReference.fsti(81,16-82,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; v: a{compatible p x v} -> Prims.GTot (y: a{compatible p y v /\ frame_compatible p x v y})
(declare-fun Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd (Universe Term Term Term) Term)
; kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57); use=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern
     ((HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57); use=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5)))
    :qid Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57); use=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57); use=Pulse.Lib.GhostPCMReference.fsti(80,8-82,57)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_055853029e29f369efb06fc63f449a0f @u1 @x2 @x3 @x4))
        (HasType (ApplyTT @x0 @x5) (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u1 @x2 @x3 @x5 @x4)))
       :pattern ((ApplyTT @x0 @x5))
       :qid
        Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4)))
    :qid Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_60f2658f5f7b7c465d67bda3807d69ba (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named refinement_kinding_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named refinement_interpretation_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
; haseq for Tm_refine_60f2658f5f7b7c465d67bda3807d69ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52); use=Pulse.Lib.GhostPCMReference.fsti(85,15-85,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named haseqTm_refine_60f2658f5f7b7c465d67bda3807d69ba))

; Encoding query formula : forall (a: Type).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (p: FStar.PCM.pcm a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (r: Pulse.Lib.GhostPCMReference.gref p).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (x: a).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (f:
;           (v: a{FStar.PCM.compatible p x v}
;               -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})
;           ))
;           (x: v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;           (* - Could not prove post-condition *)
;           FStar.PCM.compatible p x x /\ p.refine x ==> FStar.PCM.compatible p x x
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.GhostPCMReference.read’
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
   ;; def=Pulse.Lib.GhostPCMReference.fsti(74,0-86,25); use=Pulse.Lib.GhostPCMReference.fsti(74,0-86,25)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type a))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(76,8-86,17); use=Pulse.Lib.GhostPCMReference.fsti(76,8-86,17)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.PCM.pcm a @x0))
         ;; def=Pulse.Lib.GhostPCMReference.fsti(77,8-86,17); use=Pulse.Lib.GhostPCMReference.fsti(77,8-86,17)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
            ;; def=Pulse.Lib.GhostPCMReference.fsti(78,7-86,17); use=Pulse.Lib.GhostPCMReference.fsti(78,7-86,17)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 @x0)
               ;; def=Pulse.Lib.GhostPCMReference.fsti(79,7-86,17); use=Pulse.Lib.GhostPCMReference.fsti(79,7-86,17)
               (forall ((@x4 Term) (@x5 Term))
                (! (implies
                  (and
                   (HasType @x4 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd a @x0 @x1 @x3))
                   (HasType @x5 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba a @x0 @x1 @x3))
                   ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostPCMReference.fsti(86,11-86,17)
                   (Valid
                    ;; def=Pulse.Lib.GhostPCMReference.fsti(85,20-85,30); use=Pulse.Lib.GhostPCMReference.fsti(86,11-86,17)
                    (FStar.PCM.compatible a @x0 @x1 @x3 @x5))
                   ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostPCMReference.fsti(86,11-86,17)
                   (Valid
                    ;; def=Pulse.Lib.GhostPCMReference.fsti(85,42-85,48); use=Pulse.Lib.GhostPCMReference.fsti(86,11-86,17)
                    (ApplyTT
                     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
                     @x5)))
                  ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostPCMReference.fsti(86,23-86,24)
                  (or
                   label_1
                   ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostPCMReference.fsti(86,11-86,17)
                   (Valid
                    ;; def=Pulse.Lib.GhostPCMReference.fsti(80,12-80,22); use=Pulse.Lib.GhostPCMReference.fsti(86,11-86,17)
                    (FStar.PCM.compatible a @x0 @x1 @x3 @x5))))
                 :qid @query.4)))
              :qid @query.3)))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.read, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_055853029e29f369efb06fc63f449a0f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
; haseq for Tm_refine_055853029e29f369efb06fc63f449a0f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_055853029e29f369efb06fc63f449a0f))
  :named haseqTm_refine_055853029e29f369efb06fc63f449a0f))
(declare-fun Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(67,23-67,33); use=Pulse.Lib.GhostPCMReference.fst(67,23-67,33)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(67,23-67,33); use=Pulse.Lib.GhostPCMReference.fst(67,23-67,33)
       (FStar.PCM.compatible @u2 @x3 @x4 @x1 @x5))
      ;; def=Pulse.Lib.GhostPCMReference.fst(68,24-68,50); use=Pulse.Lib.GhostPCMReference.fst(68,24-68,50)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(68,24-68,50); use=Pulse.Lib.GhostPCMReference.fst(68,24-68,50)
       (FStar.PCM.frame_compatible @u2 @x3 @x4 (FStar.Ghost.hide @u2 @x3 @x6) @x5 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; haseq for Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; v: a{compatible p x v} -> Prims.GTot (y: a{compatible p y v /\ frame_compatible p x v y})
(declare-fun Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd (Universe Term Term Term) Term)
; kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern
     ((HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5)))
    :qid Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_055853029e29f369efb06fc63f449a0f @u1 @x2 @x3 @x4))
        (HasType (ApplyTT @x0 @x5) (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u1 @x2 @x3 @x5 @x4)))
       :pattern ((ApplyTT @x0 @x5))
       :qid
        Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4)))
    :qid Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_60f2658f5f7b7c465d67bda3807d69ba (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(70,12-70,52); use=Pulse.Lib.GhostPCMReference.fst(70,12-70,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named refinement_kinding_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(70,12-70,52); use=Pulse.Lib.GhostPCMReference.fst(70,12-70,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))
      ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named refinement_interpretation_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
; haseq for Tm_refine_60f2658f5f7b7c465d67bda3807d69ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(70,12-70,52); use=Pulse.Lib.GhostPCMReference.fst(70,12-70,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named haseqTm_refine_60f2658f5f7b7c465d67bda3807d69ba))

; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref p)
;   (x: a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})))
;   (__: v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;   FStar.PCM.compatible p x __ /\ p.refine __ ==> FStar.PCM.compatible p x __
; Context: While encoding a query
; @Pulse.Lib.GhostPCMReference.fst(71,10-71,16): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostPCMReference.fst(73,2-74,102): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.read] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd a @x0 @x1 @x3))
       (HasType @x5 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba a @x0 @x1 @x3))
       ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
        (FStar.PCM.compatible a @x0 @x1 @x3 @x5))
       ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
        (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1) @x5)))
      ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
        (FStar.PCM.compatible a @x0 @x1 @x3 @x5))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.read, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.PCM.Raise.raise_refine (Universe Universe Term Term Term Term Term Term) Term)
; va: a{FStar.PCM.compatible p xa va}   -> Prims.GTot (ya: a{FStar.PCM.compatible p ya va /\ FStar.PCM.frame_compatible p xa va ya})
(declare-fun Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f (Universe Term Term Term) Term)
(declare-fun Tm_refine_af94090188ae45274a2dc85a993475be (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b84ebd7bfa4ffaca21a470153923632e (Universe Universe Term Term Term Term) Term)
(declare-fun
 Tm_refine_e3b09abff7713eb903f930f1aa578597
 (Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_f04b7c1c28eb298893e10afc34f533f2 (Universe Term Term Term) Term)
; interpretation_Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(40,8-42,50); use=Pulse.Lib.PCM.Raise.fst(40,8-42,50)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f @u1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.PCM.Raise.fst(40,8-42,50); use=Pulse.Lib.PCM.Raise.fst(40,8-42,50)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_f04b7c1c28eb298893e10afc34f533f2 @u1 @x2 @x3 @x4))
        (HasType (ApplyTT @x0 @x5) (Tm_refine_af94090188ae45274a2dc85a993475be @u1 @x2 @x3 @x5 @x4)))
       :pattern ((ApplyTT @x0 @x5))
       :qid Pulse.Lib.PCM.Raise_interpretation_Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f @u1 @x2 @x3 @x4)))
    :qid Pulse.Lib.PCM.Raise_interpretation_Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f))
  :named Pulse.Lib.PCM.Raise_interpretation_Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f))
; Equation for Pulse.Lib.PCM.Raise.raise_refine
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(37,4-37,16); use=Pulse.Lib.PCM.Raise.fst(37,4-37,16)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (=
     (Pulse.Lib.PCM.Raise.raise_refine @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Pulse.Lib.Raise.raise_val
      @u0
      @u1
      @x2
      @x3
      (ApplyTT @x6 (Pulse.Lib.Raise.downgrade_val @u0 @u1 @x2 @x3 @x7))))
    :pattern ((Pulse.Lib.PCM.Raise.raise_refine @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid equation_Pulse.Lib.PCM.Raise.raise_refine))
  :named equation_Pulse.Lib.PCM.Raise.raise_refine))
; haseq for Tm_refine_af94090188ae45274a2dc85a993475be
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(41,16-42,50); use=Pulse.Lib.PCM.Raise.fst(41,16-42,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_af94090188ae45274a2dc85a993475be @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_af94090188ae45274a2dc85a993475be @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_af94090188ae45274a2dc85a993475be))
  :named haseqTm_refine_af94090188ae45274a2dc85a993475be))
; haseq for Tm_refine_b84ebd7bfa4ffaca21a470153923632e
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(43,4-43,62); use=Pulse.Lib.PCM.Raise.fst(43,4-43,62)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u1 (Tm_refine_b84ebd7bfa4ffaca21a470153923632e @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u1 (Pulse.Lib.Raise.raise_t @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid (Prims.hasEq @u1 (Tm_refine_b84ebd7bfa4ffaca21a470153923632e @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_b84ebd7bfa4ffaca21a470153923632e))
  :named haseqTm_refine_b84ebd7bfa4ffaca21a470153923632e))
; haseq for Tm_refine_e3b09abff7713eb903f930f1aa578597
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(44,7-46,56); use=Pulse.Lib.PCM.Raise.fst(44,7-46,56)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u1 (Tm_refine_e3b09abff7713eb903f930f1aa578597 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)))
     (Valid (Prims.hasEq @u1 (Pulse.Lib.Raise.raise_t @u0 @u1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq @u1 (Tm_refine_e3b09abff7713eb903f930f1aa578597 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))))
    :qid haseqTm_refine_e3b09abff7713eb903f930f1aa578597))
  :named haseqTm_refine_e3b09abff7713eb903f930f1aa578597))
; haseq for Tm_refine_f04b7c1c28eb298893e10afc34f533f2
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(40,8-40,32); use=Pulse.Lib.PCM.Raise.fst(40,8-40,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f04b7c1c28eb298893e10afc34f533f2 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_f04b7c1c28eb298893e10afc34f533f2 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f04b7c1c28eb298893e10afc34f533f2))
  :named haseqTm_refine_f04b7c1c28eb298893e10afc34f533f2))
; kinding_Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(40,8-42,50); use=Pulse.Lib.PCM.Raise.fst(40,8-42,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern
     ((HasType (Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f))
  :named kinding_Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(41,16-42,50); use=Pulse.Lib.PCM.Raise.fst(41,16-42,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_af94090188ae45274a2dc85a993475be @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.PCM.Raise.fst(41,22-41,40); use=Pulse.Lib.PCM.Raise.fst(41,22-41,40)
      (Valid
       ;; def=Pulse.Lib.PCM.Raise.fst(41,22-41,40); use=Pulse.Lib.PCM.Raise.fst(41,22-41,40)
       (FStar.PCM.compatible @u2 @x3 @x4 @x1 @x5))
      ;; def=Pulse.Lib.PCM.Raise.fst(42,21-42,48); use=Pulse.Lib.PCM.Raise.fst(42,21-42,48)
      (Valid
       ;; def=Pulse.Lib.PCM.Raise.fst(42,21-42,48); use=Pulse.Lib.PCM.Raise.fst(42,21-42,48)
       (FStar.PCM.frame_compatible @u2 @x3 @x4 @x6 @x5 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_af94090188ae45274a2dc85a993475be @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_af94090188ae45274a2dc85a993475be))
  :named refinement_interpretation_Tm_refine_af94090188ae45274a2dc85a993475be))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(43,4-43,62); use=Pulse.Lib.PCM.Raise.fst(43,4-43,62)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b84ebd7bfa4ffaca21a470153923632e @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Raise.raise_t @u2 @u3 @x4 @x5))
      ;; def=Pulse.Lib.PCM.Raise.fst(43,10-43,60); use=Pulse.Lib.PCM.Raise.fst(43,10-43,60)
      (Valid
       ;; def=Pulse.Lib.PCM.Raise.fst(43,10-43,60); use=Pulse.Lib.PCM.Raise.fst(43,10-43,60)
       (FStar.PCM.compatible
        @u3
        (Pulse.Lib.Raise.raise_t @u2 @u3 @x4 @x5)
        (Pulse.Lib.PCM.Raise.raise @u2 @u3 @x5 @x4 @x6)
        (Pulse.Lib.Raise.raise_val @u2 @u3 @x5 @x4 (FStar.Ghost.reveal @u2 @x5 @x7))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b84ebd7bfa4ffaca21a470153923632e @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_b84ebd7bfa4ffaca21a470153923632e))
  :named refinement_interpretation_Tm_refine_b84ebd7bfa4ffaca21a470153923632e))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(44,7-46,56); use=Pulse.Lib.PCM.Raise.fst(44,7-46,56)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_e3b09abff7713eb903f930f1aa578597 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Raise.raise_t @u2 @u3 @x4 @x5))
      ;; def=Pulse.Lib.PCM.Raise.fst(44,14-44,46); use=Pulse.Lib.PCM.Raise.fst(44,14-44,46)
      (Valid
       ;; def=Pulse.Lib.PCM.Raise.fst(44,14-44,46); use=Pulse.Lib.PCM.Raise.fst(44,14-44,46)
       (FStar.PCM.compatible
        @u3
        (Pulse.Lib.Raise.raise_t @u2 @u3 @x4 @x5)
        (Pulse.Lib.PCM.Raise.raise @u2 @u3 @x5 @x4 @x6)
        @x1
        @x7))
      ;; def=Pulse.Lib.PCM.Raise.fst(45,14-45,64); use=Pulse.Lib.PCM.Raise.fst(45,14-45,64)
      (Valid
       ;; def=Pulse.Lib.PCM.Raise.fst(45,14-45,64); use=Pulse.Lib.PCM.Raise.fst(45,14-45,64)
       (FStar.PCM.frame_compatible
        @u3
        (Pulse.Lib.Raise.raise_t @u2 @u3 @x4 @x5)
        (Pulse.Lib.PCM.Raise.raise @u2 @u3 @x5 @x4 @x6)
        (FStar.Ghost.hide
         @u3
         (Pulse.Lib.Raise.raise_t @u2 @u3 @x4 @x5)
         (Pulse.Lib.Raise.raise_val @u2 @u3 @x5 @x4 (FStar.Ghost.reveal @u2 @x5 @x8)))
        @x7
        @x1))
      ;; def=Pulse.Lib.PCM.Raise.fst(46,14-46,54); use=Pulse.Lib.PCM.Raise.fst(46,14-46,54)
      (=
       @x1
       (Pulse.Lib.Raise.raise_val
        @u2
        @u3
        @x5
        @x4
        (ApplyTT @x9 (Pulse.Lib.Raise.downgrade_val @u2 @u3 @x5 @x4 @x7))))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_e3b09abff7713eb903f930f1aa578597 @u2 @u3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid refinement_interpretation_Tm_refine_e3b09abff7713eb903f930f1aa578597))
  :named refinement_interpretation_Tm_refine_e3b09abff7713eb903f930f1aa578597))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(40,8-40,32); use=Pulse.Lib.PCM.Raise.fst(40,8-40,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f04b7c1c28eb298893e10afc34f533f2 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.PCM.Raise.fst(40,13-40,31); use=Pulse.Lib.PCM.Raise.fst(40,13-40,31)
      (Valid
       ;; def=Pulse.Lib.PCM.Raise.fst(40,13-40,31); use=Pulse.Lib.PCM.Raise.fst(40,13-40,31)
       (FStar.PCM.compatible @u2 @x3 @x4 (FStar.Ghost.reveal @u2 @x3 @x5) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f04b7c1c28eb298893e10afc34f533f2 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f04b7c1c28eb298893e10afc34f533f2))
  :named refinement_interpretation_Tm_refine_f04b7c1c28eb298893e10afc34f533f2))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(41,16-42,50); use=Pulse.Lib.PCM.Raise.fst(41,16-42,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_af94090188ae45274a2dc85a993475be @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_af94090188ae45274a2dc85a993475be @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_af94090188ae45274a2dc85a993475be))
  :named refinement_kinding_Tm_refine_af94090188ae45274a2dc85a993475be))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(43,4-43,62); use=Pulse.Lib.PCM.Raise.fst(43,4-43,62)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_b84ebd7bfa4ffaca21a470153923632e @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u1))
    :pattern
     ((HasType (Tm_refine_b84ebd7bfa4ffaca21a470153923632e @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_b84ebd7bfa4ffaca21a470153923632e))
  :named refinement_kinding_Tm_refine_b84ebd7bfa4ffaca21a470153923632e))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(44,7-46,56); use=Pulse.Lib.PCM.Raise.fst(44,7-46,56)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_refine_e3b09abff7713eb903f930f1aa578597 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u1))
    :pattern
     ((HasType
       (Tm_refine_e3b09abff7713eb903f930f1aa578597 @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_e3b09abff7713eb903f930f1aa578597))
  :named refinement_kinding_Tm_refine_e3b09abff7713eb903f930f1aa578597))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(40,8-40,32); use=Pulse.Lib.PCM.Raise.fst(40,8-40,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f04b7c1c28eb298893e10afc34f533f2 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f04b7c1c28eb298893e10afc34f533f2 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f04b7c1c28eb298893e10afc34f533f2))
  :named refinement_kinding_Tm_refine_f04b7c1c28eb298893e10afc34f533f2))
; free var typing
;;; Fact-ids: Name Pulse.Lib.PCM.Raise.raise_refine; Namespace Pulse.Lib.PCM.Raise
(assert
 (! ;; def=Pulse.Lib.PCM.Raise.fst(37,4-37,16); use=Pulse.Lib.PCM.Raise.fst(37,4-37,16)
  (forall
    ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u0))
      (HasType @x3 (Pulse.Lib.Raise.raisable @u0 @u1))
      (HasType @x4 (FStar.PCM.pcm @u0 @x2))
      (HasType @x5 (FStar.Ghost.erased @u0 @x2))
      (HasType @x6 (Tm_ghost_arrow_2b1958a7e7e685eb9db583d644bc6d0f @u0 @x2 @x4 @x5))
      (HasType @x7 (Tm_refine_b84ebd7bfa4ffaca21a470153923632e @u0 @u1 @x3 @x2 @x4 @x5)))
     (HasType
      (Pulse.Lib.PCM.Raise.raise_refine @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7)
      (Tm_refine_e3b09abff7713eb903f930f1aa578597 @u0 @u1 @x3 @x2 @x4 @x7 @x5 @x6)))
    :pattern ((Pulse.Lib.PCM.Raise.raise_refine @u0 @u1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid typing_Pulse.Lib.PCM.Raise.raise_refine))
  :named typing_Pulse.Lib.PCM.Raise.raise_refine))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_055853029e29f369efb06fc63f449a0f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
; haseq for Tm_refine_055853029e29f369efb06fc63f449a0f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_055853029e29f369efb06fc63f449a0f))
  :named haseqTm_refine_055853029e29f369efb06fc63f449a0f))
(declare-fun Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(67,23-67,33); use=Pulse.Lib.GhostPCMReference.fst(67,23-67,33)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(67,23-67,33); use=Pulse.Lib.GhostPCMReference.fst(67,23-67,33)
       (FStar.PCM.compatible @u2 @x3 @x4 @x1 @x5))
      ;; def=Pulse.Lib.GhostPCMReference.fst(68,24-68,50); use=Pulse.Lib.GhostPCMReference.fst(68,24-68,50)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(68,24-68,50); use=Pulse.Lib.GhostPCMReference.fst(68,24-68,50)
       (FStar.PCM.frame_compatible @u2 @x3 @x4 (FStar.Ghost.hide @u2 @x3 @x6) @x5 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; haseq for Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; v: a{compatible p x v} -> Prims.GTot (y: a{compatible p y v /\ frame_compatible p x v y})
(declare-fun Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd (Universe Term Term Term) Term)
; kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern
     ((HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5)))
    :qid Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_055853029e29f369efb06fc63f449a0f @u1 @x2 @x3 @x4))
        (HasType (ApplyTT @x0 @x5) (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u1 @x2 @x3 @x5 @x4)))
       :pattern ((ApplyTT @x0 @x5))
       :qid
        Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4)))
    :qid Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
(declare-fun Tm_refine_62688cc9d279df2f1b9668feabe8a28a (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(189,8-189,29); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_62688cc9d279df2f1b9668feabe8a28a @u0 @x1 @x2 @x3 @x4)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_62688cc9d279df2f1b9668feabe8a28a @u0 @x1 @x2 @x3 @x4)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_62688cc9d279df2f1b9668feabe8a28a))
  :named refinement_kinding_Tm_refine_62688cc9d279df2f1b9668feabe8a28a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(189,8-189,29); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_62688cc9d279df2f1b9668feabe8a28a @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.Raise.raise_t
        @u2
        (U_succ (U_succ (U_succ U_zero)))
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
        @x4))
      ;; def=Pulse.Lib.Core.Refs.fsti(189,12-189,28); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
      (Valid
       ;; def=Pulse.Lib.Core.Refs.fsti(189,12-189,28); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ U_zero)))
        (Pulse.Lib.Raise.raise_t
         @u2
         (U_succ (U_succ (U_succ U_zero)))
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
         @x4)
        (Pulse.Lib.PCM.Raise.raise
         @u2
         (U_succ (U_succ (U_succ U_zero)))
         @x4
         (Pulse.Lib.SmallType.of_small_type
          @u2
          (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3))
         @x5)
        (Pulse.Lib.Raise.raise_val
         @u2
         (U_succ (U_succ (U_succ U_zero)))
         @x4
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
         @x6)
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_62688cc9d279df2f1b9668feabe8a28a @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_62688cc9d279df2f1b9668feabe8a28a))
  :named refinement_interpretation_Tm_refine_62688cc9d279df2f1b9668feabe8a28a))
; haseq for Tm_refine_62688cc9d279df2f1b9668feabe8a28a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(189,8-189,29); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_62688cc9d279df2f1b9668feabe8a28a @u0 @x1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Pulse.Lib.Raise.raise_t
        @u0
        (U_succ (U_succ (U_succ U_zero)))
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u0) @x1)
        @x2))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_62688cc9d279df2f1b9668feabe8a28a @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_62688cc9d279df2f1b9668feabe8a28a))
  :named haseqTm_refine_62688cc9d279df2f1b9668feabe8a28a))
; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref p)
;   (x: a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})))
;   (_inst5: FStar.Ghost.erased Pulse.Lib.SmallType.small_type)
;   (v:
;   Pulse.Lib.Raise.raise_t a
;     {FStar.PCM.compatible (Pulse.Lib.PCM.Raise.raise p) (Pulse.Lib.Raise.raise_val x) v}).
;   (FStar.PCM.compatible (Pulse.Lib.PCM.Raise.raise p) (Pulse.Lib.Raise.raise_val x) v ==>
;     FStar.PCM.compatible (Pulse.Lib.PCM.Raise.raise p) (Pulse.Lib.Raise.raise_val x) v) /\
;   (FStar.PCM.compatible (Pulse.Lib.PCM.Raise.raise p) (Pulse.Lib.PCM.Raise.raise_refine p x f v) v /\
;     FStar.PCM.frame_compatible (Pulse.Lib.PCM.Raise.raise p)
;       (Pulse.Lib.Raise.raise_val x)
;       v
;       (Pulse.Lib.PCM.Raise.raise_refine p x f v) /\
;     Pulse.Lib.PCM.Raise.raise_refine p x f v ==
;     Pulse.Lib.Raise.raise_val (f (Pulse.Lib.Raise.downgrade_val v)) ==>
;     FStar.PCM.compatible (Pulse.Lib.PCM.Raise.raise p) (Pulse.Lib.PCM.Raise.raise_refine p x f v) v /\
;     FStar.PCM.frame_compatible (Pulse.Lib.PCM.Raise.raise p)
;       (Pulse.Lib.Raise.raise_val x)
;       v
;       (Pulse.Lib.PCM.Raise.raise_refine p x f v))
; Context: While encoding a query
; @Pulse.Lib.GhostPCMReference.fst(74,19-74,31): core_check_term_at_type
; @Pulse.Lib.GhostPCMReference.fst(74,18-74,101): st
; @Pulse.Lib.GhostPCMReference.fst(74,18-74,101): Tm_ST
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): check_bind
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): Tm_Bind
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): Tm_Return
; @Pulse.Lib.GhostPCMReference.fst(73,2-73,36): check_assert
; @Pulse.Lib.GhostPCMReference.fst(73,2-73,36): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostPCMReference.fst(73,2-74,102): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.read] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd a @x0 @x1 @x3))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType @x6 (Tm_refine_62688cc9d279df2f1b9668feabe8a28a a @x5 @x0 @x1 @x3)))
      ;; def=Pulse.Lib.Core.Refs.fsti(190,21-191,55); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,93)
      (and
       (implies
        ;; def=Pulse.Lib.Core.Refs.fsti(189,12-189,28); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
        (Valid
         ;; def=Pulse.Lib.Core.Refs.fsti(189,12-189,28); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
         (FStar.PCM.compatible
          (U_succ (U_succ (U_succ U_zero)))
          (Pulse.Lib.Raise.raise_t
           a
           (U_succ (U_succ (U_succ U_zero)))
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
           @x0)
          (Pulse.Lib.PCM.Raise.raise
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           @x1)
          (Pulse.Lib.Raise.raise_val
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
           @x3)
          @x6))
        ;; def=Pulse.Lib.PCM.Raise.fst(43,10-43,60); use=Pulse.Lib.GhostPCMReference.fst(74,81-74,93)
        (or
         label_1
         ;; def=Pulse.Lib.PCM.Raise.fst(43,10-43,60); use=Pulse.Lib.GhostPCMReference.fst(74,81-74,93)
         (Valid
          ;; def=Pulse.Lib.PCM.Raise.fst(43,10-43,60); use=Pulse.Lib.GhostPCMReference.fst(74,81-74,93)
          (FStar.PCM.compatible
           (U_succ (U_succ (U_succ U_zero)))
           (Pulse.Lib.Raise.raise_t
            a
            (U_succ (U_succ (U_succ U_zero)))
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
            @x0)
           (Pulse.Lib.PCM.Raise.raise
            a
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
            @x1)
           (Pulse.Lib.Raise.raise_val
            a
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
            @x3)
           @x6))))
       (implies
        ;; def=Pulse.Lib.PCM.Raise.fst(44,14-46,54); use=Pulse.Lib.GhostPCMReference.fst(74,81-74,93)
        (and
         ;; def=Pulse.Lib.PCM.Raise.fst(44,14-44,46); use=Pulse.Lib.GhostPCMReference.fst(74,81-74,93)
         (Valid
          ;; def=Pulse.Lib.PCM.Raise.fst(44,14-44,46); use=Pulse.Lib.GhostPCMReference.fst(74,81-74,93)
          (FStar.PCM.compatible
           (U_succ (U_succ (U_succ U_zero)))
           (Pulse.Lib.Raise.raise_t
            a
            (U_succ (U_succ (U_succ U_zero)))
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
            @x0)
           (Pulse.Lib.PCM.Raise.raise
            a
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
            @x1)
           (Pulse.Lib.PCM.Raise.raise_refine
            a
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
            @x1
            (FStar.Ghost.hide a @x0 @x3)
            @x4
            @x6)
           @x6))
         ;; def=Pulse.Lib.PCM.Raise.fst(45,14-45,64); use=Pulse.Lib.GhostPCMReference.fst(74,81-74,93)
         (Valid
          ;; def=Pulse.Lib.PCM.Raise.fst(45,14-45,64); use=Pulse.Lib.GhostPCMReference.fst(74,81-74,93)
          (FStar.PCM.frame_compatible
           (U_succ (U_succ (U_succ U_zero)))
           (Pulse.Lib.Raise.raise_t
            a
            (U_succ (U_succ (U_succ U_zero)))
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
            @x0)
           (Pulse.Lib.PCM.Raise.raise
            a
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
            @x1)
           (FStar.Ghost.hide
            (U_succ (U_succ (U_succ U_zero)))
            (Pulse.Lib.Raise.raise_t
             a
             (U_succ (U_succ (U_succ U_zero)))
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
             @x0)
            (Pulse.Lib.Raise.raise_val
             a
             (U_succ (U_succ (U_succ U_zero)))
             @x0
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
             @x3))
           @x6
           (Pulse.Lib.PCM.Raise.raise_refine
            a
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
            @x1
            (FStar.Ghost.hide a @x0 @x3)
            @x4
            @x6)))
         ;; def=Pulse.Lib.PCM.Raise.fst(46,14-46,54); use=Pulse.Lib.GhostPCMReference.fst(74,81-74,93)
         (=
          (Pulse.Lib.PCM.Raise.raise_refine
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
           @x1
           (FStar.Ghost.hide a @x0 @x3)
           @x4
           @x6)
          (Pulse.Lib.Raise.raise_val
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
           (ApplyTT
            @x4
            (Pulse.Lib.Raise.downgrade_val
             a
             (U_succ (U_succ (U_succ U_zero)))
             @x0
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
             @x6)))))
        ;; def=Pulse.Lib.Core.Refs.fsti(190,21-191,55); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
        (and
         ;; def=Pulse.Lib.Core.Refs.fsti(190,21-190,37); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
         (or
          label_2
          ;; def=Pulse.Lib.Core.Refs.fsti(190,21-190,37); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
          (Valid
           ;; def=Pulse.Lib.Core.Refs.fsti(190,21-190,37); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
           (FStar.PCM.compatible
            (U_succ (U_succ (U_succ U_zero)))
            (Pulse.Lib.Raise.raise_t
             a
             (U_succ (U_succ (U_succ U_zero)))
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
             @x0)
            (Pulse.Lib.PCM.Raise.raise
             a
             (U_succ (U_succ (U_succ U_zero)))
             @x0
             (Pulse.Lib.SmallType.of_small_type
              a
              (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
             @x1)
            (Pulse.Lib.PCM.Raise.raise_refine
             a
             (U_succ (U_succ (U_succ U_zero)))
             @x0
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
             @x1
             (FStar.Ghost.hide a @x0 @x3)
             @x4
             @x6)
            @x6)))
         ;; def=Pulse.Lib.Core.Refs.fsti(191,21-191,55); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
         (or
          label_3
          ;; def=Pulse.Lib.Core.Refs.fsti(191,21-191,55); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
          (Valid
           ;; def=Pulse.Lib.Core.Refs.fsti(191,21-191,55); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
           (FStar.PCM.frame_compatible
            (U_succ (U_succ (U_succ U_zero)))
            (Pulse.Lib.Raise.raise_t
             a
             (U_succ (U_succ (U_succ U_zero)))
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
             @x0)
            (Pulse.Lib.PCM.Raise.raise
             a
             (U_succ (U_succ (U_succ U_zero)))
             @x0
             (Pulse.Lib.SmallType.of_small_type
              a
              (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
             @x1)
            (FStar.Ghost.hide
             (U_succ (U_succ (U_succ U_zero)))
             (Pulse.Lib.Raise.raise_t
              a
              (U_succ (U_succ (U_succ U_zero)))
              (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
              @x0)
             (Pulse.Lib.Raise.raise_val
              a
              (U_succ (U_succ (U_succ U_zero)))
              @x0
              (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
              @x3))
            @x6
            (Pulse.Lib.PCM.Raise.raise_refine
             a
             (U_succ (U_succ (U_succ U_zero)))
             @x0
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
             @x1
             (FStar.Ghost.hide a @x0 @x3)
             @x4
             @x6))))))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.read, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_055853029e29f369efb06fc63f449a0f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
; haseq for Tm_refine_055853029e29f369efb06fc63f449a0f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_055853029e29f369efb06fc63f449a0f))
  :named haseqTm_refine_055853029e29f369efb06fc63f449a0f))
(declare-fun Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(67,23-67,33); use=Pulse.Lib.GhostPCMReference.fst(67,23-67,33)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(67,23-67,33); use=Pulse.Lib.GhostPCMReference.fst(67,23-67,33)
       (FStar.PCM.compatible @u2 @x3 @x4 @x1 @x5))
      ;; def=Pulse.Lib.GhostPCMReference.fst(68,24-68,50); use=Pulse.Lib.GhostPCMReference.fst(68,24-68,50)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(68,24-68,50); use=Pulse.Lib.GhostPCMReference.fst(68,24-68,50)
       (FStar.PCM.frame_compatible @u2 @x3 @x4 (FStar.Ghost.hide @u2 @x3 @x6) @x5 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; haseq for Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; v: a{compatible p x v} -> Prims.GTot (y: a{compatible p y v /\ frame_compatible p x v y})
(declare-fun Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd (Universe Term Term Term) Term)
; kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern
     ((HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5)))
    :qid Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_055853029e29f369efb06fc63f449a0f @u1 @x2 @x3 @x4))
        (HasType (ApplyTT @x0 @x5) (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u1 @x2 @x3 @x5 @x4)))
       :pattern ((ApplyTT @x0 @x5))
       :qid
        Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4)))
    :qid Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))

(declare-fun Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(192,20-192,57); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u0 @x1 @x2 @x3 @x4)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u0 @x1 @x2 @x3 @x4)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
  :named refinement_kinding_Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(192,20-192,57); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.Raise.raise_t
        @u2
        (U_succ (U_succ (U_succ U_zero)))
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
        @x4))
      ;; def=Pulse.Lib.Core.Refs.fsti(192,25-192,41); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
      (Valid
       ;; def=Pulse.Lib.Core.Refs.fsti(192,25-192,41); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ U_zero)))
        (Pulse.Lib.Raise.raise_t
         @u2
         (U_succ (U_succ (U_succ U_zero)))
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
         @x4)
        (Pulse.Lib.PCM.Raise.raise
         @u2
         (U_succ (U_succ (U_succ U_zero)))
         @x4
         (Pulse.Lib.SmallType.of_small_type
          @u2
          (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3))
         @x5)
        (Pulse.Lib.Raise.raise_val
         @u2
         (U_succ (U_succ (U_succ U_zero)))
         @x4
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
         @x6)
        @x1))
      ;; def=Pulse.Lib.Core.Refs.fsti(192,45-192,55); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
      (Valid
       ;; def=Pulse.Lib.Core.Refs.fsti(192,45-192,55); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero))))
          (Pulse.Lib.Raise.raise_t
           @u2
           (U_succ (U_succ (U_succ U_zero)))
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
           @x4))
         (Pulse.Lib.PCM.Raise.raise
          @u2
          (U_succ (U_succ (U_succ U_zero)))
          @x4
          (Pulse.Lib.SmallType.of_small_type
           @u2
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3))
          @x5))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
  :named refinement_interpretation_Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
; haseq for Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(192,20-192,57); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u0 @x1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Pulse.Lib.Raise.raise_t
        @u0
        (U_succ (U_succ (U_succ U_zero)))
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u0) @x1)
        @x2))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
  :named haseqTm_refine_1c93ac2256ff3bf68734f3363d1db0f6))




; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref p)
;   (x: a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})))
;   (_inst5: FStar.Ghost.erased Pulse.Lib.SmallType.small_type)
;   (__anf0:
;   FStar.Ghost.erased (v:
;       Pulse.Lib.Raise.raise_t a
;         { FStar.PCM.compatible (Pulse.Lib.PCM.Raise.raise p) (Pulse.Lib.Raise.raise_val x) v /\
;           (Pulse.Lib.PCM.Raise.raise p).refine v })).
;   FStar.PCM.compatible p x (Pulse.Lib.Raise.downgrade_val __anf0) /\
;   p.refine (Pulse.Lib.Raise.downgrade_val __anf0)
; Context: While encoding a query
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): check_term_with_expected_type
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): check_return
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): Tm_Return
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): check_bind
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): Tm_Bind
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): Tm_Return
; @Pulse.Lib.GhostPCMReference.fst(73,2-73,36): check_assert
; @Pulse.Lib.GhostPCMReference.fst(73,2-73,36): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostPCMReference.fst(73,2-74,102): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.read] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd a @x0 @x1 @x3))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType
        @x6
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ U_zero)))
         (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 a @x5 @x0 @x1 @x3))))
      ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,49); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,49)
      (and
       ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
       (or
        label_1
        ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
        (Valid
         ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
         (FStar.PCM.compatible
          a
          @x0
          @x1
          @x3
          (Pulse.Lib.Raise.downgrade_val
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
           (FStar.Ghost.reveal
            (U_succ (U_succ (U_succ U_zero)))
            (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 a @x5 @x0 @x1 @x3)
            @x6)))))
       ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
       (or
        label_2
        ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
        (Valid
         ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
         (ApplyTT
          (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
          (Pulse.Lib.Raise.downgrade_val
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
           (FStar.Ghost.reveal
            (U_succ (U_succ (U_succ U_zero)))
            (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 a @x5 @x0 @x1 @x3)
            @x6)))))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.read, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_055853029e29f369efb06fc63f449a0f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(66,13-66,33)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
; haseq for Tm_refine_055853029e29f369efb06fc63f449a0f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-66,43); use=Pulse.Lib.GhostPCMReference.fst(66,9-66,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_055853029e29f369efb06fc63f449a0f))
  :named haseqTm_refine_055853029e29f369efb06fc63f449a0f))
(declare-fun Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_kinding_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(67,23-67,33); use=Pulse.Lib.GhostPCMReference.fst(67,23-67,33)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(67,23-67,33); use=Pulse.Lib.GhostPCMReference.fst(67,23-67,33)
       (FStar.PCM.compatible @u2 @x3 @x4 @x1 @x5))
      ;; def=Pulse.Lib.GhostPCMReference.fst(68,24-68,50); use=Pulse.Lib.GhostPCMReference.fst(68,24-68,50)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(68,24-68,50); use=Pulse.Lib.GhostPCMReference.fst(68,24-68,50)
       (FStar.PCM.frame_compatible @u2 @x3 @x4 (FStar.Ghost.hide @u2 @x3 @x6) @x5 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named refinement_interpretation_Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; haseq for Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(67,18-68,60); use=Pulse.Lib.GhostPCMReference.fst(67,18-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
  :named haseqTm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753))
; v: a{compatible p x v} -> Prims.GTot (y: a{compatible p y v /\ frame_compatible p x v y})
(declare-fun Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd (Universe Term Term Term) Term)
; kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern
     ((HasType (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named kinding_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u2 @x3 @x4 @x5)))
    :qid Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_pre_typing_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
; interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4))
     ;; def=Pulse.Lib.GhostPCMReference.fst(66,9-68,60); use=Pulse.Lib.GhostPCMReference.fst(66,9-68,60)
     (forall ((@x5 Term))
      (! (implies
        (HasType @x5 (Tm_refine_055853029e29f369efb06fc63f449a0f @u1 @x2 @x3 @x4))
        (HasType (ApplyTT @x0 @x5) (Tm_refine_21f4ee1fec1f73a1ad02f87d8ef6a753 @u1 @x2 @x3 @x5 @x4)))
       :pattern ((ApplyTT @x0 @x5))
       :qid
        Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd.1)))
    :pattern ((HasTypeZ @x0 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd @u1 @x2 @x3 @x4)))
    :qid Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))
  :named Pulse.Lib.GhostPCMReference_interpretation_Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd))

(declare-fun Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(192,20-192,57); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u0 @x1 @x2 @x3 @x4)
     (Tm_type (U_succ (U_succ (U_succ U_zero)))))
    :pattern
     ((HasType
       (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u0 @x1 @x2 @x3 @x4)
       (Tm_type (U_succ (U_succ (U_succ U_zero))))))
    :qid refinement_kinding_Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
  :named refinement_kinding_Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(192,20-192,57); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel
       @u0
       @x1
       (Pulse.Lib.Raise.raise_t
        @u2
        (U_succ (U_succ (U_succ U_zero)))
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
        @x4))
      ;; def=Pulse.Lib.Core.Refs.fsti(192,25-192,41); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
      (Valid
       ;; def=Pulse.Lib.Core.Refs.fsti(192,25-192,41); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
       (FStar.PCM.compatible
        (U_succ (U_succ (U_succ U_zero)))
        (Pulse.Lib.Raise.raise_t
         @u2
         (U_succ (U_succ (U_succ U_zero)))
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
         @x4)
        (Pulse.Lib.PCM.Raise.raise
         @u2
         (U_succ (U_succ (U_succ U_zero)))
         @x4
         (Pulse.Lib.SmallType.of_small_type
          @u2
          (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3))
         @x5)
        (Pulse.Lib.Raise.raise_val
         @u2
         (U_succ (U_succ (U_succ U_zero)))
         @x4
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
         @x6)
        @x1))
      ;; def=Pulse.Lib.Core.Refs.fsti(192,45-192,55); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
      (Valid
       ;; def=Pulse.Lib.Core.Refs.fsti(192,45-192,55); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.PCM.__proj__Mkpcm__item__refine@tok (U_succ (U_succ (U_succ U_zero))))
          (Pulse.Lib.Raise.raise_t
           @u2
           (U_succ (U_succ (U_succ U_zero)))
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3)
           @x4))
         (Pulse.Lib.PCM.Raise.raise
          @u2
          (U_succ (U_succ (U_succ U_zero)))
          @x4
          (Pulse.Lib.SmallType.of_small_type
           @u2
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3))
          @x5))
        @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
  :named refinement_interpretation_Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
; haseq for Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(192,20-192,57); use=Pulse.Lib.GhostPCMReference.fst(74,21-74,31)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u0 @x1 @x2 @x3 @x4)))
     (Valid
      (Prims.hasEq
       (U_succ (U_succ (U_succ U_zero)))
       (Pulse.Lib.Raise.raise_t
        @u0
        (U_succ (U_succ (U_succ U_zero)))
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u0) @x1)
        @x2))))
    :pattern
     ((Valid
       (Prims.hasEq
        (U_succ (U_succ (U_succ U_zero)))
        (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
  :named haseqTm_refine_1c93ac2256ff3bf68734f3363d1db0f6))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_60f2658f5f7b7c465d67bda3807d69ba (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(70,12-70,52); use=Pulse.Lib.GhostPCMReference.fst(70,12-70,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named refinement_kinding_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(70,12-70,52); use=Pulse.Lib.GhostPCMReference.fst(70,12-70,52)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))
      ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named refinement_interpretation_Tm_refine_60f2658f5f7b7c465d67bda3807d69ba))
; haseq for Tm_refine_60f2658f5f7b7c465d67bda3807d69ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(70,12-70,52); use=Pulse.Lib.GhostPCMReference.fst(70,12-70,52)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_60f2658f5f7b7c465d67bda3807d69ba))
  :named haseqTm_refine_60f2658f5f7b7c465d67bda3807d69ba))

; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref p)
;   (x: a)
;   (f:
;   (v: a{FStar.PCM.compatible p x v}
;       -> Prims.GTot (y: a{FStar.PCM.compatible p y v /\ FStar.PCM.frame_compatible p x v y})))
;   (_inst5: FStar.Ghost.erased Pulse.Lib.SmallType.small_type)
;   (__anf0:
;   FStar.Ghost.erased (v:
;       Pulse.Lib.Raise.raise_t a
;         { FStar.PCM.compatible (Pulse.Lib.PCM.Raise.raise p) (Pulse.Lib.Raise.raise_val x) v /\
;           (Pulse.Lib.PCM.Raise.raise p).refine v }))
;   (__: v: a{FStar.PCM.compatible p x v /\ p.refine v}).
;   FStar.PCM.compatible p x __ /\ p.refine __ ==> FStar.PCM.compatible p x __
; Context: While encoding a query
; @dummy(0,0-0,0): core_check_term
; check_slprop_with_core
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): check_return
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): Tm_Return
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): check_bind
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): Tm_Bind
; @Pulse.Lib.GhostPCMReference.fst(74,2-74,101): Tm_Return
; @Pulse.Lib.GhostPCMReference.fst(73,2-73,36): check_assert
; @Pulse.Lib.GhostPCMReference.fst(73,2-73,36): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostPCMReference.fst(73,2-74,102): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.read] (...)’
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
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_ghost_arrow_c19430f04337818055bfd18cbd7359dd a @x0 @x1 @x3))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType
        @x6
        (FStar.Ghost.erased
         (U_succ (U_succ (U_succ U_zero)))
         (Tm_refine_1c93ac2256ff3bf68734f3363d1db0f6 a @x5 @x0 @x1 @x3)))
       (HasType @x7 (Tm_refine_60f2658f5f7b7c465d67bda3807d69ba a @x0 @x1 @x3))
       ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fst(70,19-70,29); use=Pulse.Lib.GhostPCMReference.fst(70,19-70,29)
        (FStar.PCM.compatible a @x0 @x1 @x3 @x7))
       ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fst(70,41-70,47); use=Pulse.Lib.GhostPCMReference.fst(70,41-70,47)
        (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1) @x7)))
      ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(71,20-71,21)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(71,20-71,21)
       (Valid
        ;; def=Pulse.Lib.GhostPCMReference.fst(66,13-66,33); use=Pulse.Lib.GhostPCMReference.fst(71,20-71,21)
        (FStar.PCM.compatible a @x0 @x1 @x3 @x7))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.read, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___105 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_055853029e29f369efb06fc63f449a0f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(81,6-81,39); use=Pulse.Lib.GhostPCMReference.fst(81,6-81,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_kinding_Tm_refine_055853029e29f369efb06fc63f449a0f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(81,6-81,39); use=Pulse.Lib.GhostPCMReference.fst(81,6-81,39)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.GhostPCMReference.fst(81,11-81,37); use=Pulse.Lib.GhostPCMReference.fst(81,11-81,37)
      (Valid
       ;; def=Pulse.Lib.GhostPCMReference.fst(81,11-81,37); use=Pulse.Lib.GhostPCMReference.fst(81,11-81,37)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_055853029e29f369efb06fc63f449a0f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
  :named refinement_interpretation_Tm_refine_055853029e29f369efb06fc63f449a0f))
; haseq for Tm_refine_055853029e29f369efb06fc63f449a0f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(81,6-81,39); use=Pulse.Lib.GhostPCMReference.fst(81,6-81,39)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_055853029e29f369efb06fc63f449a0f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_055853029e29f369efb06fc63f449a0f))
  :named haseqTm_refine_055853029e29f369efb06fc63f449a0f))
; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (x: a) (v: a{FStar.PCM.compatible p x v}).
;   (* - Could not prove post-condition *)
;   FStar.PCM.compatible p x v /\ FStar.PCM.frame_compatible p x v x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let identity_frame_compatible’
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
       (HasType @x0 (Tm_type uu___105))
       (HasType @x1 (FStar.PCM.pcm uu___105 @x0))
       (HasType @x2 @x0)
       (HasType @x3 (Tm_refine_055853029e29f369efb06fc63f449a0f uu___105 @x0 @x1 @x2)))
      ;; def=Pulse.Lib.GhostPCMReference.fst(82,8-82,72); use=Pulse.Lib.GhostPCMReference.fst(83,2-83,3)
      (and
       ;; def=Pulse.Lib.GhostPCMReference.fst(82,8-82,34); use=Pulse.Lib.GhostPCMReference.fst(83,2-83,3)
       (or
        label_1
        ;; def=Pulse.Lib.GhostPCMReference.fst(82,8-82,34); use=Pulse.Lib.GhostPCMReference.fst(83,2-83,3)
        (Valid
         ;; def=Pulse.Lib.GhostPCMReference.fst(82,8-82,34); use=Pulse.Lib.GhostPCMReference.fst(83,2-83,3)
         (FStar.PCM.compatible uu___105 @x0 @x1 @x2 @x3)))
       ;; def=Pulse.Lib.GhostPCMReference.fst(82,38-82,72); use=Pulse.Lib.GhostPCMReference.fst(83,2-83,3)
       (or
        label_2
        ;; def=Pulse.Lib.GhostPCMReference.fst(82,38-82,72); use=Pulse.Lib.GhostPCMReference.fst(83,2-83,3)
        (Valid
         ;; def=Pulse.Lib.GhostPCMReference.fst(82,38-82,72); use=Pulse.Lib.GhostPCMReference.fst(83,2-83,3)
         (FStar.PCM.frame_compatible uu___105 @x0 @x1 (FStar.Ghost.hide uu___105 @x0 @x2) @x3 @x2)))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.identity_frame_compatible, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref pcm)
;   (v0: a)
;   (v1: a{FStar.PCM.composable pcm v0 v1})
;   (_inst5: FStar.Ghost.erased Pulse.Lib.SmallType.small_type).
;   FStar.PCM.composable (Pulse.Lib.PCM.Raise.raise pcm)
;     (Pulse.Lib.Raise.raise_val v0)
;     (Pulse.Lib.Raise.raise_val v1)
; Context: While encoding a query
; @Pulse.Lib.GhostPCMReference.fst(120,2-120,15): core_check_term_at_type
; @Pulse.Lib.GhostPCMReference.fst(120,2-120,72): st
; @Pulse.Lib.GhostPCMReference.fst(120,2-120,72): Tm_ST
; @Pulse.Lib.GhostPCMReference.fst(120,2-120,72): Tm_Return
; @Pulse.Lib.GhostPCMReference.fst(119,2-119,23): check_assert
; @Pulse.Lib.GhostPCMReference.fst(119,2-119,23): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostPCMReference.fst(118,2-118,36): check_assert
; @Pulse.Lib.GhostPCMReference.fst(118,2-118,36): Tm_ProofHintWithBinders
; @Pulse.Lib.GhostPCMReference.fst(118,2-120,72): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.share] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 a @x0 @x1 @x3))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a))))
      ;; def=Pulse.Lib.Core.Refs.fsti(213,29-213,49); use=Pulse.Lib.GhostPCMReference.fst(120,4-120,15)
      (or
       label_1
       ;; def=Pulse.Lib.Core.Refs.fsti(213,29-213,49); use=Pulse.Lib.GhostPCMReference.fst(120,4-120,15)
       (Valid
        ;; def=Pulse.Lib.Core.Refs.fsti(213,29-213,49); use=Pulse.Lib.GhostPCMReference.fst(120,4-120,15)
        (FStar.PCM.composable
         (U_succ (U_succ (U_succ U_zero)))
         (Pulse.Lib.Raise.raise_t
          a
          (U_succ (U_succ (U_succ U_zero)))
          (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
          @x0)
         (Pulse.Lib.PCM.Raise.raise
          a
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          (Pulse.Lib.SmallType.of_small_type
           a
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
          @x1)
         (Pulse.Lib.Raise.raise_val
          a
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
          @x3)
         (Pulse.Lib.Raise.raise_val
          a
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
          @x4)))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.share, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref pcm)
;   (v0: a)
;   (v1: a{FStar.PCM.composable pcm v0 v1})
;   (_inst5: FStar.Ghost.erased Pulse.Lib.SmallType.small_type).
;   Pulse.Lib.Core.Refs.ghost_pcm_pts_to r (Pulse.Lib.Raise.raise_val (FStar.PCM.op pcm v0 v1)) ==
;   Pulse.Lib.Core.Refs.ghost_pcm_pts_to r
;     (FStar.PCM.op (Pulse.Lib.PCM.Raise.raise pcm)
;         (Pulse.Lib.Raise.raise_val v0)
;         (Pulse.Lib.Raise.raise_val v1))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.share] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 a @x0 @x1 @x3))
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a))))
      ;; def=Pulse.Lib.GhostPCMReference.fst(32,34-120,71); use=Pulse.Lib.GhostPCMReference.fst(32,17-120,71)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fst(32,34-120,71); use=Pulse.Lib.GhostPCMReference.fst(32,17-120,71)
       (=
        (Pulse.Lib.Core.Refs.ghost_pcm_pts_to
         (Pulse.Lib.Raise.raise_t
          a
          (U_succ (U_succ (U_succ U_zero)))
          (Pulse.Lib.SmallType.of_small_type
           a
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
          @x0)
         (Pulse.Lib.PCM.Raise.raise
          a
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          (Pulse.Lib.SmallType.of_small_type
           a
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
          @x1)
         @x2
         (Pulse.Lib.Raise.raise_val
          a
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          (Pulse.Lib.SmallType.of_small_type
           a
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
          (FStar.PCM.op a @x0 @x1 @x3 @x4)))
        (Pulse.Lib.Core.Refs.ghost_pcm_pts_to
         (Pulse.Lib.Raise.raise_t
          a
          (U_succ (U_succ (U_succ U_zero)))
          (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
          @x0)
         (Pulse.Lib.PCM.Raise.raise
          a
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          (Pulse.Lib.SmallType.of_small_type
           a
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
          @x1)
         @x2
         (FStar.PCM.op
          (U_succ (U_succ (U_succ U_zero)))
          (Pulse.Lib.Raise.raise_t
           a
           (U_succ (U_succ (U_succ U_zero)))
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
           @x0)
          (Pulse.Lib.PCM.Raise.raise
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           @x1)
          (Pulse.Lib.Raise.raise_val
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
           @x3)
          (Pulse.Lib.Raise.raise_val
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)
           @x4))))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.share, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref pcm)
;   (v0: a)
;   (v1: a)
;   (__: Prims.squash (FStar.PCM.composable pcm v0 v1)).
;   FStar.PCM.composable pcm v0 v1
; Context: While encoding a query
; @Pulse.Lib.GhostPCMReference.fsti(129,11-129,17): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostPCMReference.fsti(119,0-129,34): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Prims.squash (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
      ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,21-129,23)
      (or
       label_1
       ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,21-129,23)
       (Valid
        ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,21-129,23)
        (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.0, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (pcm: FStar.PCM.pcm a).
;     (* - Subtyping check failed\n  - Expected type Type got type Type *)
;     forall (r: Pulse.Lib.GhostPCMReference.gref pcm).
;       (* - Subtyping check failed\n  - Expected type Type got type Type *)
;       forall (v0: a).
;         (* - Subtyping check failed\n  - Expected type Type got type Type *)
;         forall (v1: a) (x: Prims.squash (FStar.PCM.composable pcm v0 v1)).
;           (* - Could not prove post-condition *) FStar.PCM.composable pcm v0 v1
; Context: While encoding a query
; While typechecking the (spliced) top-level declaration ‘val Pulse.Lib.GhostPCMReference.gather’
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
   ;; def=Pulse.Lib.GhostPCMReference.fsti(119,0-129,34); use=Pulse.Lib.GhostPCMReference.fsti(119,0-129,34)
   (forall ((@x0 Term))
    (! (implies
      (HasType @x0 (Tm_type a))
      ;; def=Pulse.Lib.GhostPCMReference.fsti(121,8-129,17); use=Pulse.Lib.GhostPCMReference.fsti(121,8-129,17)
      (forall ((@x1 Term))
       (! (implies
         (HasType @x1 (FStar.PCM.pcm a @x0))
         ;; def=Pulse.Lib.GhostPCMReference.fsti(122,10-129,17); use=Pulse.Lib.GhostPCMReference.fsti(122,10-129,17)
         (forall ((@x2 Term))
          (! (implies
            (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
            ;; def=Pulse.Lib.GhostPCMReference.fsti(123,7-129,17); use=Pulse.Lib.GhostPCMReference.fsti(123,7-129,17)
            (forall ((@x3 Term))
             (! (implies
               (HasType @x3 @x0)
               ;; def=Pulse.Lib.GhostPCMReference.fsti(124,8-129,17); use=Pulse.Lib.GhostPCMReference.fsti(124,8-129,17)
               (forall ((@x4 Term) (@x5 Term))
                (! (implies
                  (and
                   (HasType @x4 @x0)
                   (HasType @x5 (Prims.squash (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
                  ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,31-129,33)
                  (or
                   label_1
                   ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,11-129,17)
                   (Valid
                    ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fsti(129,11-129,17)
                    (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
                 :qid @query.4)))
              :qid @query.3)))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.gather, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type)
;   (pcm: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref pcm)
;   (v0: a)
;   (v1: a)
;   (__: Prims.squash (FStar.PCM.composable pcm v0 v1)).
;   FStar.PCM.composable pcm v0 v1
; Context: While encoding a query
; @Pulse.Lib.GhostPCMReference.fst(134,11-134,17): check_term_with_expected_type_and_effect
; check_slprop
; @Pulse.Lib.GhostPCMReference.fst(136,2-141,74): post_hint_typing
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.gather] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (Prims.squash (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
      ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fst(134,21-134,23)
      (or
       label_1
       ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fst(134,21-134,23)
       (Valid
        ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.GhostPCMReference.fst(134,21-134,23)
        (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.gather, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Raise.raisable_subsingleton (Universe Universe Term Term) Term)
(declare-fun Tm_refine_4c7cb397ca5023c3d2a577b85a263348 (Universe Universe Term Term) Term)
; haseq for Tm_refine_4c7cb397ca5023c3d2a577b85a263348
;;; Fact-ids: Name Pulse.Lib.Raise.raisable_subsingleton; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.Raise.fsti(24,52-24,58)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3))))
    :qid haseqTm_refine_4c7cb397ca5023c3d2a577b85a263348))
  :named haseqTm_refine_4c7cb397ca5023c3d2a577b85a263348))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Raise.raisable_subsingleton; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.Raise.fsti(24,52-24,58)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u2 @u3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.Raise.fsti(24,52-24,58)
      (= @x4 @x5)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u2 @u3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
  :named refinement_interpretation_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Raise.raisable_subsingleton; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.Raise.fsti(24,52-24,58)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
  :named refinement_kinding_Tm_refine_4c7cb397ca5023c3d2a577b85a263348))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Raise.raisable_subsingleton; Namespace Pulse.Lib.Raise
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,4-24,25); use=Pulse.Lib.Raise.fsti(24,4-24,25)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x2 (Pulse.Lib.Raise.raisable @u0 @u1))
      (HasType @x3 (Pulse.Lib.Raise.raisable @u0 @u1)))
     (HasType
      (Pulse.Lib.Raise.raisable_subsingleton @u0 @u1 @x2 @x3)
      (Tm_refine_4c7cb397ca5023c3d2a577b85a263348 @u0 @u1 @x2 @x3)))
    :pattern ((Pulse.Lib.Raise.raisable_subsingleton @u0 @u1 @x2 @x3))
    :qid typing_Pulse.Lib.Raise.raisable_subsingleton))
  :named typing_Pulse.Lib.Raise.raisable_subsingleton))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7b920907116bede730a5d25590d2f9ba (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7b920907116bede730a5d25590d2f9ba))
  :named refinement_kinding_Tm_refine_7b920907116bede730a5d25590d2f9ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b920907116bede730a5d25590d2f9ba @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
      (=
       (Pulse.Lib.SmallType.of_small_type
        @u2
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3))
       (Pulse.Lib.SmallType.of_small_type
        @u2
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7b920907116bede730a5d25590d2f9ba @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7b920907116bede730a5d25590d2f9ba))
  :named refinement_interpretation_Tm_refine_7b920907116bede730a5d25590d2f9ba))
; haseq for Tm_refine_7b920907116bede730a5d25590d2f9ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2))))
    :qid haseqTm_refine_7b920907116bede730a5d25590d2f9ba))
  :named haseqTm_refine_7b920907116bede730a5d25590d2f9ba))
(declare-fun Tm_refine_3ea1136feaa8a5e604e00d929cf90eec (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
  :named refinement_kinding_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (=
       @x3
       (Pulse.Lib.Raise.raisable_subsingleton
        @u2
        (U_succ (U_succ (U_succ U_zero)))
        (Pulse.Lib.SmallType.of_small_type
         @u2
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x4))
        (Pulse.Lib.SmallType.of_small_type
         @u2
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
  :named refinement_interpretation_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
; haseq for Tm_refine_3ea1136feaa8a5e604e00d929cf90eec
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3ea1136feaa8a5e604e00d929cf90eec))
  :named haseqTm_refine_3ea1136feaa8a5e604e00d929cf90eec))
; Encoding query formula : forall (a: Type) (pcm: FStar.PCM.pcm a) (r: Pulse.Lib.GhostPCMReference.gref pcm) (v0: a) (v1: a)
;   (_inst5: FStar.Ghost.erased Pulse.Lib.SmallType.small_type)
;   (_inst6: FStar.Ghost.erased Pulse.Lib.SmallType.small_type) (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.SmallType.of_small_type == Pulse.Lib.SmallType.of_small_type))
;   (__:
;   Prims.squash (__ ==
;       Pulse.Lib.Raise.raisable_subsingleton Pulse.Lib.SmallType.of_small_type
;         Pulse.Lib.SmallType.of_small_type)).
;   Pulse.Lib.SmallType.of_small_type == Pulse.Lib.SmallType.of_small_type
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.gather] (...)’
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
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType @x6 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType @x7 Prims.unit)
       (HasType @x8 (Tm_refine_7b920907116bede730a5d25590d2f9ba a @x5 @x6))
       (HasType @x9 (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec a @x8 @x5 @x6)))
      (or
       label_1
       (=
        (Pulse.Lib.SmallType.of_small_type
         a
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x6))
        (Pulse.Lib.SmallType.of_small_type
         a
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5)))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.gather, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7b920907116bede730a5d25590d2f9ba (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7b920907116bede730a5d25590d2f9ba))
  :named refinement_kinding_Tm_refine_7b920907116bede730a5d25590d2f9ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b920907116bede730a5d25590d2f9ba @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
      (=
       (Pulse.Lib.SmallType.of_small_type
        @u2
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3))
       (Pulse.Lib.SmallType.of_small_type
        @u2
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7b920907116bede730a5d25590d2f9ba @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7b920907116bede730a5d25590d2f9ba))
  :named refinement_interpretation_Tm_refine_7b920907116bede730a5d25590d2f9ba))
; haseq for Tm_refine_7b920907116bede730a5d25590d2f9ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2))))
    :qid haseqTm_refine_7b920907116bede730a5d25590d2f9ba))
  :named haseqTm_refine_7b920907116bede730a5d25590d2f9ba))
(declare-fun Tm_refine_3ea1136feaa8a5e604e00d929cf90eec (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
  :named refinement_kinding_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (=
       @x3
       (Pulse.Lib.Raise.raisable_subsingleton
        @u2
        (U_succ (U_succ (U_succ U_zero)))
        (Pulse.Lib.SmallType.of_small_type
         @u2
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x4))
        (Pulse.Lib.SmallType.of_small_type
         @u2
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
  :named refinement_interpretation_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
; haseq for Tm_refine_3ea1136feaa8a5e604e00d929cf90eec
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3ea1136feaa8a5e604e00d929cf90eec))
  :named haseqTm_refine_3ea1136feaa8a5e604e00d929cf90eec))
; Encoding query formula : forall (a: Type) (pcm: FStar.PCM.pcm a) (r: Pulse.Lib.GhostPCMReference.gref pcm) (v0: a) (v1: a)
;   (_inst5: FStar.Ghost.erased Pulse.Lib.SmallType.small_type)
;   (_inst6: FStar.Ghost.erased Pulse.Lib.SmallType.small_type) (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.SmallType.of_small_type == Pulse.Lib.SmallType.of_small_type))
;   (__:
;   Prims.squash (__ ==
;       Pulse.Lib.Raise.raisable_subsingleton Pulse.Lib.SmallType.of_small_type
;         Pulse.Lib.SmallType.of_small_type)).
;   FStar.PCM.composable (Pulse.Lib.PCM.Raise.raise pcm)
;     (Pulse.Lib.Raise.raise_val v0)
;     (Pulse.Lib.Raise.raise_val v1) ==
;   FStar.PCM.composable pcm v0 v1
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.gather] (...)’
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
      (@x8 Term)
      (@x9 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType @x6 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType @x7 Prims.unit)
       (HasType @x8 (Tm_refine_7b920907116bede730a5d25590d2f9ba a @x5 @x6))
       (HasType @x9 (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec a @x8 @x5 @x6)))
      ;; def=Pulse.Lib.GhostPCMReference.fst(133,19-133,29); use=Pulse.Lib.GhostPCMReference.fst(133,19-141,16)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fst(133,19-133,29); use=Pulse.Lib.GhostPCMReference.fst(133,19-141,16)
       (=
        (FStar.PCM.composable
         (U_succ (U_succ (U_succ U_zero)))
         (Pulse.Lib.Raise.raise_t
          a
          (U_succ (U_succ (U_succ U_zero)))
          (Pulse.Lib.SmallType.of_small_type
           a
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
          @x0)
         (Pulse.Lib.PCM.Raise.raise
          a
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          (Pulse.Lib.SmallType.of_small_type
           a
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
          @x1)
         (Pulse.Lib.Raise.raise_val
          a
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          (Pulse.Lib.SmallType.of_small_type
           a
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
          @x3)
         (Pulse.Lib.Raise.raise_val
          a
          (U_succ (U_succ (U_succ U_zero)))
          @x0
          (Pulse.Lib.SmallType.of_small_type
           a
           (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
          @x4))
        (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.gather, 4)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_7b920907116bede730a5d25590d2f9ba (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7b920907116bede730a5d25590d2f9ba))
  :named refinement_kinding_Tm_refine_7b920907116bede730a5d25590d2f9ba))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7b920907116bede730a5d25590d2f9ba @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
      (=
       (Pulse.Lib.SmallType.of_small_type
        @u2
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x3))
       (Pulse.Lib.SmallType.of_small_type
        @u2
        (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7b920907116bede730a5d25590d2f9ba @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7b920907116bede730a5d25590d2f9ba))
  :named refinement_interpretation_Tm_refine_7b920907116bede730a5d25590d2f9ba))
; haseq for Tm_refine_7b920907116bede730a5d25590d2f9ba
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Raise.fsti(24,52-24,58); use=Pulse.Lib.GhostPCMReference.fst(139,4-139,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_7b920907116bede730a5d25590d2f9ba @u0 @x1 @x2))))
    :qid haseqTm_refine_7b920907116bede730a5d25590d2f9ba))
  :named haseqTm_refine_7b920907116bede730a5d25590d2f9ba))
(declare-fun Tm_refine_3ea1136feaa8a5e604e00d929cf90eec (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
  :named refinement_kinding_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      (=
       @x3
       (Pulse.Lib.Raise.raisable_subsingleton
        @u2
        (U_succ (U_succ (U_succ U_zero)))
        (Pulse.Lib.SmallType.of_small_type
         @u2
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x4))
        (Pulse.Lib.SmallType.of_small_type
         @u2
         (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type @u2) @x5))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
  :named refinement_interpretation_Tm_refine_3ea1136feaa8a5e604e00d929cf90eec))
; haseq for Tm_refine_3ea1136feaa8a5e604e00d929cf90eec
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3ea1136feaa8a5e604e00d929cf90eec))
  :named haseqTm_refine_3ea1136feaa8a5e604e00d929cf90eec))
; Encoding query formula : forall (a: Type) (pcm: FStar.PCM.pcm a) (r: Pulse.Lib.GhostPCMReference.gref pcm) (v0: a) (v1: a)
;   (_inst5: FStar.Ghost.erased Pulse.Lib.SmallType.small_type)
;   (_inst6: FStar.Ghost.erased Pulse.Lib.SmallType.small_type) (__: Prims.unit)
;   (__: Prims.squash (Pulse.Lib.SmallType.of_small_type == Pulse.Lib.SmallType.of_small_type))
;   (__:
;   Prims.squash (__ ==
;       Pulse.Lib.Raise.raisable_subsingleton Pulse.Lib.SmallType.of_small_type
;         Pulse.Lib.SmallType.of_small_type)) (__: Prims.squash (FStar.PCM.composable pcm v0 v1)).
;   FStar.PCM.composable (Pulse.Lib.PCM.Raise.raise pcm)
;     (Pulse.Lib.Raise.raise_val v0)
;     (Pulse.Lib.Raise.raise_val v1) /\
;   Pulse.Lib.Core.Refs.ghost_pcm_pts_to r
;     (FStar.PCM.op (Pulse.Lib.PCM.Raise.raise pcm)
;         (Pulse.Lib.Raise.raise_val v0)
;         (Pulse.Lib.Raise.raise_val v1)) ==
;   Pulse.Lib.Core.Refs.ghost_pcm_pts_to r (Pulse.Lib.Raise.raise_val (FStar.PCM.op pcm v0 v1))
; Context: While encoding a query
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.gather] (...)’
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
      (@x8 Term)
      (@x9 Term)
      (@x10 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType @x6 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType @x7 Prims.unit)
       (HasType @x8 (Tm_refine_7b920907116bede730a5d25590d2f9ba a @x5 @x6))
       (HasType @x9 (Tm_refine_3ea1136feaa8a5e604e00d929cf90eec a @x8 @x5 @x6))
       (HasType @x10 (Prims.squash (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
      ;; def=Pulse.Lib.GhostPCMReference.fst(32,34-141,73); use=Pulse.Lib.GhostPCMReference.fst(32,34-141,73)
      (and
       ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(229,34-229,36)
       (or
        label_1
        ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(229,34-229,36)
        (Valid
         ;; def=FStar.PCM.fst(85,43-85,59); use=Pulse.Lib.Core.Refs.fsti(229,34-229,36)
         (FStar.PCM.composable
          (U_succ (U_succ (U_succ U_zero)))
          (Pulse.Lib.Raise.raise_t
           a
           (U_succ (U_succ (U_succ U_zero)))
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           @x0)
          (Pulse.Lib.PCM.Raise.raise
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           @x1)
          (Pulse.Lib.Raise.raise_val
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           @x3)
          (Pulse.Lib.Raise.raise_val
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           @x4))))
       ;; def=Pulse.Lib.GhostPCMReference.fst(32,34-141,73); use=Pulse.Lib.GhostPCMReference.fst(32,34-141,73)
       (or
        label_2
        ;; def=Pulse.Lib.GhostPCMReference.fst(32,34-141,73); use=Pulse.Lib.GhostPCMReference.fst(32,34-141,73)
        (=
         (Pulse.Lib.Core.Refs.ghost_pcm_pts_to
          (Pulse.Lib.Raise.raise_t
           a
           (U_succ (U_succ (U_succ U_zero)))
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           @x0)
          (Pulse.Lib.PCM.Raise.raise
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           @x1)
          @x2
          (FStar.PCM.op
           (U_succ (U_succ (U_succ U_zero)))
           (Pulse.Lib.Raise.raise_t
            a
            (U_succ (U_succ (U_succ U_zero)))
            (Pulse.Lib.SmallType.of_small_type
             a
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
            @x0)
           (Pulse.Lib.PCM.Raise.raise
            a
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            (Pulse.Lib.SmallType.of_small_type
             a
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
            @x1)
           (Pulse.Lib.Raise.raise_val
            a
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            (Pulse.Lib.SmallType.of_small_type
             a
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
            @x3)
           (Pulse.Lib.Raise.raise_val
            a
            (U_succ (U_succ (U_succ U_zero)))
            @x0
            (Pulse.Lib.SmallType.of_small_type
             a
             (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
            @x4)))
         (Pulse.Lib.Core.Refs.ghost_pcm_pts_to
          (Pulse.Lib.Raise.raise_t
           a
           (U_succ (U_succ (U_succ U_zero)))
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           @x0)
          (Pulse.Lib.PCM.Raise.raise
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           @x1)
          @x2
          (Pulse.Lib.Raise.raise_val
           a
           (U_succ (U_succ (U_succ U_zero)))
           @x0
           (Pulse.Lib.SmallType.of_small_type
            a
            (FStar.Ghost.reveal U_zero (Pulse.Lib.SmallType.small_type a) @x5))
           (FStar.PCM.op a @x0 @x1 @x3 @x4)))))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.gather, 5)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Core.Refs.null_core_ghost_pcm_ref (Dummy_sort) Term)
(declare-fun Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null (Universe Term Term) Term)
(declare-fun Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref (Dummy_sort) Term)
(declare-fun Tm_refine_435623be719801e99c472bfe1ddf4c05 (Term) Term)
; Equation for Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(32,4-32,22); use=Pulse.Lib.GhostPCMReference.fsti(32,4-32,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null @u0 @x1 @x2)
     (Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref Dummy_value))
    :pattern ((Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null @u0 @x1 @x2))
    :qid equation_Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null))
  :named equation_Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null))
; Equation for Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(25,4-25,27); use=Pulse.Lib.GhostPCMReference.fst(25,4-25,27)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=Pulse.Lib.GhostPCMReference.fst(25,4-25,27); use=Pulse.Lib.GhostPCMReference.fst(25,4-25,27)
     (Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref @u0)
     (Pulse.Lib.Core.Refs.null_core_ghost_pcm_ref Dummy_value))
    :pattern
     (;; def=Pulse.Lib.GhostPCMReference.fst(25,4-25,27); use=Pulse.Lib.GhostPCMReference.fst(25,4-25,27)
      (Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref @u0))
    :qid equation_Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref))
  :named equation_Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref))
; haseq for Tm_refine_435623be719801e99c472bfe1ddf4c05
;;; Fact-ids: Name Pulse.Lib.Core.Refs.ghost_pts_to_not_null; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(170,20-170,51); use=Pulse.Lib.Core.Refs.fsti(170,20-170,51)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_435623be719801e99c472bfe1ddf4c05 @x0)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_435623be719801e99c472bfe1ddf4c05 @x0))))
    :qid haseqTm_refine_435623be719801e99c472bfe1ddf4c05))
  :named haseqTm_refine_435623be719801e99c472bfe1ddf4c05))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Core.Refs.ghost_pts_to_not_null; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(170,20-170,51); use=Pulse.Lib.Core.Refs.fsti(170,20-170,51)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_435623be719801e99c472bfe1ddf4c05 @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Core.Refs.fsti(170,20-170,51); use=Pulse.Lib.Core.Refs.fsti(170,20-170,51)
      (not
       ;; def=Pulse.Lib.Core.Refs.fsti(170,20-170,51); use=Pulse.Lib.Core.Refs.fsti(170,20-170,51)
       (= @x2 (Pulse.Lib.Core.Refs.null_core_ghost_pcm_ref Dummy_value)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_435623be719801e99c472bfe1ddf4c05 @x2)))
    :qid refinement_interpretation_Tm_refine_435623be719801e99c472bfe1ddf4c05))
  :named refinement_interpretation_Tm_refine_435623be719801e99c472bfe1ddf4c05))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Core.Refs.ghost_pts_to_not_null; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(170,20-170,51); use=Pulse.Lib.Core.Refs.fsti(170,20-170,51)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_435623be719801e99c472bfe1ddf4c05 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_435623be719801e99c472bfe1ddf4c05 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_435623be719801e99c472bfe1ddf4c05))
  :named refinement_kinding_Tm_refine_435623be719801e99c472bfe1ddf4c05))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Core.Refs.null_core_ghost_pcm_ref; Namespace Pulse.Lib.Core.Refs
(assert
 (! ;; def=Pulse.Lib.Core.Refs.fsti(140,4-140,27); use=Pulse.Lib.Core.Refs.fsti(140,4-140,27)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.Core.Refs.null_core_ghost_pcm_ref @u0)
     Pulse.Lib.Core.Refs.core_ghost_pcm_ref)
    :pattern ((Pulse.Lib.Core.Refs.null_core_ghost_pcm_ref @u0))
    :qid typing_Pulse.Lib.Core.Refs.null_core_ghost_pcm_ref))
  :named typing_Pulse.Lib.Core.Refs.null_core_ghost_pcm_ref))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fsti(32,4-32,22); use=Pulse.Lib.GhostPCMReference.fsti(32,4-32,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)))
     (HasType
      (Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null @u0 @x1 @x2)
      (Pulse.Lib.GhostPCMReference.ghost_pcm_ref @u0 @x1 @x2)))
    :pattern ((Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null @u0 @x1 @x2))
    :qid typing_Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null))
  :named typing_Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null))
; free var typing
;;; Fact-ids: Name Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref; Namespace Pulse.Lib.GhostPCMReference
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(25,4-25,27); use=Pulse.Lib.GhostPCMReference.fst(25,4-25,27)
  (forall ((@u0 Dummy_sort))
   (! (HasType
     (Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref @u0)
     Pulse.Lib.GhostPCMReference.core_ghost_pcm_ref)
    :pattern ((Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref @u0))
    :qid typing_Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref))
  :named typing_Pulse.Lib.GhostPCMReference.null_core_ghost_pcm_ref))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref p)
;   (v: a)
;   (_inst4: FStar.Ghost.erased Pulse.Lib.SmallType.small_type)
;   (__: Prims.squash (~(r == Pulse.Lib.Core.Refs.null_core_ghost_pcm_ref))).
;   ~(r == Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null p)
; Context: While encoding a query
; @Pulse.Lib.GhostPCMReference.fst(150,2-150,4): check_return
; @Pulse.Lib.GhostPCMReference.fst(150,2-150,4): Tm_Return
; @Pulse.Lib.GhostPCMReference.fst(149,2-150,4): check_bind
; @Pulse.Lib.GhostPCMReference.fst(149,2-150,4): Tm_Bind
; @Pulse.Lib.GhostPCMReference.fst(149,2-150,4): check_bind
; @Pulse.Lib.GhostPCMReference.fst(149,2-150,4): Tm_Bind
; @Pulse.Lib.GhostPCMReference.fst(149,2-150,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.pts_to_not_null] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType @x5 (Tm_refine_435623be719801e99c472bfe1ddf4c05 @x2)))
      ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
       (not
        ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
        (= @x2 (Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null a @x0 @x1)))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.pts_to_not_null, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)

(declare-fun Tm_refine_0ec305a9c88fc03418e99435341bafa5 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0ec305a9c88fc03418e99435341bafa5 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_0ec305a9c88fc03418e99435341bafa5 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ec305a9c88fc03418e99435341bafa5))
  :named refinement_kinding_Tm_refine_0ec305a9c88fc03418e99435341bafa5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ec305a9c88fc03418e99435341bafa5 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
      (not
       ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
       (= @x3 (Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null @u2 @x4 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ec305a9c88fc03418e99435341bafa5 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0ec305a9c88fc03418e99435341bafa5))
  :named refinement_interpretation_Tm_refine_0ec305a9c88fc03418e99435341bafa5))
; haseq for Tm_refine_0ec305a9c88fc03418e99435341bafa5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ec305a9c88fc03418e99435341bafa5 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_0ec305a9c88fc03418e99435341bafa5 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0ec305a9c88fc03418e99435341bafa5))
  :named haseqTm_refine_0ec305a9c88fc03418e99435341bafa5))
; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (r: Pulse.Lib.GhostPCMReference.gref p)
;   (v: a)
;   (_inst4: FStar.Ghost.erased Pulse.Lib.SmallType.small_type)
;   (__: Prims.squash (~(r == Pulse.Lib.Core.Refs.null_core_ghost_pcm_ref)))
;   (__: Prims.unit)
;   (__: Prims.squash (~(r == Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null p)))
;   (_inst8: FStar.Ghost.erased Pulse.Lib.SmallType.small_type).
;   ~(r == Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null p)
; Context: While encoding a query
; @Pulse.Lib.GhostPCMReference.fst(150,2-150,4): check_return
; @Pulse.Lib.GhostPCMReference.fst(150,2-150,4): Tm_Return
; @Pulse.Lib.GhostPCMReference.fst(149,2-150,4): check_bind
; @Pulse.Lib.GhostPCMReference.fst(149,2-150,4): Tm_Bind
; @Pulse.Lib.GhostPCMReference.fst(149,2-150,4): check_bind
; @Pulse.Lib.GhostPCMReference.fst(149,2-150,4): Tm_Bind
; @Pulse.Lib.GhostPCMReference.fst(149,2-150,4): Tm_ForwardJumpLabel
; While running primitive Pulse.Main.check_pulse_after_desugar (plugin)
; While normalizing a term
; While running splice with a tactic
; While typechecking the top-level declaration ‘%splice_t[Pulse.Lib.GhostPCMReference.pts_to_not_null] (...)’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (Pulse.Lib.GhostPCMReference.gref a @x0 @x1))
       (HasType @x3 @x0)
       (HasType @x4 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a)))
       (HasType @x5 (Tm_refine_435623be719801e99c472bfe1ddf4c05 @x2))
       (HasType @x6 Prims.unit)
       (HasType @x7 (Tm_refine_0ec305a9c88fc03418e99435341bafa5 a @x2 @x0 @x1))
       (HasType @x8 (FStar.Ghost.erased U_zero (Pulse.Lib.SmallType.small_type a))))
      ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
      (or
       label_1
       ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
       (not
        ;; def=Pulse.Lib.GhostPCMReference.fst(145,12-147,42); use=Pulse.Lib.GhostPCMReference.fst(145,12-147,42)
        (= @x2 (Pulse.Lib.GhostPCMReference.ghost_pcm_ref_null a @x0 @x1)))))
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

; QUERY ID: (Pulse.Lib.GhostPCMReference.pts_to_not_null, 2)
; STATUS: unsat
