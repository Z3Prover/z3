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
(declare-fun FStar.PCM.composable (Universe Term Term Term Term) Term)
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
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
; projectee: pcm' a -> x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_b3fac581c29dc335883c32c911e60a35 (Universe) Term)
; projectee: pcm' a -> symrel a
(declare-fun Tm_arrow_c71e8e57f344346f459228466fb8d275 (Universe) Term)
; x: a -> y: a{projectee.composable x y} -> a
(declare-fun Tm_arrow_da5936f5874c2d80cb185c7556127efb (Term Universe Term) Term)
; x: a -> y: a{p.composable x y} -> Lemma (ensures p.op x y == p.op y x)
(declare-fun Tm_arrow_ddd5a35bb7f53e400b8799662e65ef8d (Term Universe Term) Term)
; x: a -> y: a -> z: a{p.composable x y /\ p.composable (p.op x y) z}   -> Lemma     (ensures p.composable y z /\ p.composable x (p.op y z) /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_e14da214a54226494910be7e049c0cf9 (Term Universe Term) Term)
; x: a -> y: a{composable x y} -> a
(declare-fun Tm_arrow_e1534e83cb62e69f328ebb02235e963c (Term Universe Term) Term)
; _: a -> _: a -> prop
(declare-fun Tm_arrow_e45db00acd4175c5113071bde065fbe3 (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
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
  (= (Term_constr_id __@x0) 180)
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
  (= (Term_constr_id __@x0) 119)
  (=
   __@x0
   (FStar.PCM.Mkpcm_
    (FStar.PCM.Mkpcm__@0 __@x0)
    (FStar.PCM.Mkpcm__@a __@x0)
    (FStar.PCM.Mkpcm__@composable __@x0)
    (FStar.PCM.Mkpcm__@op __@x0)
    (FStar.PCM.Mkpcm__@one __@x0)))))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_3c055086a08e88c89daeb19fcce00db5))
  :named @kick_partial_app_3c055086a08e88c89daeb19fcce00db5))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_74f121cc86224ed50380dacda15fe4d8))
  :named @kick_partial_app_74f121cc86224ed50380dacda15fe4d8))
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
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_8947bb36804fdaaaef010d04a3e80f3d))
  :named @kick_partial_app_8947bb36804fdaaaef010d04a3e80f3d))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_a20fc3ca2a5f3c71af3351eeb8131a22))
  :named @kick_partial_app_a20fc3ca2a5f3c71af3351eeb8131a22))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_a528033500e314b226a8eed38230c01b))
  :named @kick_partial_app_a528033500e314b226a8eed38230c01b))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_commutative; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_a855b94b6153fb8ad7f42fc63c0ca1ee))
  :named @kick_partial_app_a855b94b6153fb8ad7f42fc63c0ca1ee))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_is_unit; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_b120dbf695c08c9b8a3a7e85548f6eba))
  :named @kick_partial_app_b120dbf695c08c9b8a3a7e85548f6eba))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_r; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_b56eb73be511d502006afbfe2379e18a))
  :named @kick_partial_app_b56eb73be511d502006afbfe2379e18a))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.composable; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__composable @u0 @x1 @x2))
    :qid @kick_partial_app_b573817246adbc8f59ca9209adf3199f))
  :named @kick_partial_app_b573817246adbc8f59ca9209adf3199f))
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.lem_assoc_l; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_c98bdc18e6aee53d93cb1b998827ee15))
  :named @kick_partial_app_c98bdc18e6aee53d93cb1b998827ee15))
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
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (= 180 (Term_constr_id (FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)))
    :pattern ((FStar.PCM.Mkpcm @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7))
    :qid constructor_distinct_FStar.PCM.Mkpcm))
  :named constructor_distinct_FStar.PCM.Mkpcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 119 (Term_constr_id (FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.PCM.Mkpcm_ @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_FStar.PCM.Mkpcm_))
  :named constructor_distinct_FStar.PCM.Mkpcm_))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-69,8); use=FStar.PCM.fst(69,5-69,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 171 (Term_constr_id (FStar.PCM.pcm @u0 @x1)))
    :pattern ((FStar.PCM.pcm @u0 @x1))
    :qid constructor_distinct_FStar.PCM.pcm))
  :named constructor_distinct_FStar.PCM.pcm))
; Constructor distinct
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(28,5-28,9); use=FStar.PCM.fst(28,5-28,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 109 (Term_constr_id (FStar.PCM.pcm_ @u0 @x1)))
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
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm; Namespace FStar.PCM; Name FStar.PCM.Mkpcm; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 172 (Term_constr_id (FStar.PCM.pcm@tok @u0)))
    :pattern ((FStar.PCM.pcm@tok @u0))
    :qid fresh_token_FStar.PCM.pcm@tok))
  :named fresh_token_FStar.PCM.pcm@tok))
; fresh token
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe))
   (! (= 110 (Term_constr_id (FStar.PCM.pcm_@tok @u0)))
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
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x3)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named haseqTm_refine_0c9cc7066f159da9f2304f36bc009670))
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
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x5)
      ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
      (Valid
       ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(30,17-30,31)
       (ApplyTT (ApplyTT @x3 @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_interpretation_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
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
;;; Fact-ids: Name FStar.PCM.pcm'; Namespace FStar.PCM; Name FStar.PCM.Mkpcm'; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(30,13-30,32); use=FStar.PCM.fst(30,13-30,32)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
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
; universe local constant
(declare-fun uu___94 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (x: FStar.Ghost.erased a) (v: a) (y: a).
;   (* - Could not prove post-condition *)
;   forall (frame: a).
;     FStar.PCM.composable p x frame ==>
;     (forall (any_result: a). x == any_result ==> FStar.PCM.composable p x frame)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let frame_compatible’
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
       (HasType @x0 (Tm_type uu___94))
       (HasType @x1 (FStar.PCM.pcm uu___94 @x0))
       (HasType @x2 (FStar.Ghost.erased uu___94 @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x0))
      ;; def=FStar.PCM.fst(141,2-145,30); use=FStar.PCM.fst(141,2-145,30)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 @x0)
          ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
          (Valid
           ;; def=FStar.PCM.fst(142,12-142,32); use=FStar.PCM.fst(142,12-142,32)
           (FStar.PCM.composable uu___94 @x0 @x1 (FStar.Ghost.reveal uu___94 @x0 @x2) @x5)))
         ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(142,12-143,29)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 @x0)
             ;; def=FStar.PCM.fst(85,33-140,36); use=FStar.PCM.fst(142,12-143,29)
             (= (FStar.Ghost.reveal uu___94 @x0 @x2) @x6))
            ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(143,24-143,29)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(143,24-143,29)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(143,24-143,29)
              (FStar.PCM.composable uu___94 @x0 @x1 (FStar.Ghost.reveal uu___94 @x0 @x2) @x5))))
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

; QUERY ID: (FStar.PCM.frame_compatible, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine (Universe Term Term) Term)
(declare-fun FStar.PCM.__proj__Mkpcm__item__refine@tok (Universe) Term)
(declare-fun FStar.PCM.compatible (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.op (Universe Term Term Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
; projectee: pcm a -> _: a -> prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
(declare-fun Tm_refine_e4bacacd37ffee86dbfec609a586dee4 (Universe Term Term Term) Term)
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
; kinding_Tm_arrow_332060865f066facd747a5d9fce4066e
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(69,5-75,19); use=FStar.PCM.fst(69,5-75,19)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_332060865f066facd747a5d9fce4066e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
  :named kinding_Tm_arrow_332060865f066facd747a5d9fce4066e))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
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
;;; Fact-ids: Name FStar.PCM.__proj__Mkpcm__item__refine; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(75,2-75,8); use=FStar.PCM.fst(75,2-75,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (= (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2) (FStar.PCM.Mkpcm_@refine @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid proj_equation_FStar.PCM.Mkpcm_@refine))
  :named proj_equation_FStar.PCM.Mkpcm_@refine))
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
; refinement kinding
;;; Fact-ids: Name FStar.PCM.op; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(85,38-85,61); use=FStar.PCM.fst(85,38-85,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
  :named refinement_kinding_Tm_refine_e4bacacd37ffee86dbfec609a586dee4))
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
(declare-fun Tm_refine_8157fde0532d9ef693c74298825c2165 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8157fde0532d9ef693c74298825c2165))
  :named refinement_kinding_Tm_refine_8157fde0532d9ef693c74298825c2165))
; refinement_interpretation
;;; Fact-ids: 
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
; haseq for Tm_refine_8157fde0532d9ef693c74298825c2165
;;; Fact-ids: 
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


; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (x: a)
;   (y: a)
;   (v: a{p.refine v /\ FStar.PCM.compatible p x v}).
;   (* - Subtyping check failed\n  - Expected type Type got type Type *)
;   forall (v_new: a).
;     p.refine v_new /\ FStar.PCM.compatible p y v_new ==>
;     (forall (frame: a{FStar.PCM.composable p x frame}).
;         FStar.PCM.composable p y frame ==>
;         FStar.PCM.op p x frame == v ==>
;         FStar.PCM.composable p x frame ==> FStar.PCM.composable p y frame)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let frame_preserving_upd’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_8157fde0532d9ef693c74298825c2165 a @x0 @x1 @x2)))
      ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 @x0)
          ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
          (Valid
           ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(159,4-159,18)
           (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1) @x5))
          ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
          (Valid
           ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(160,4-160,24)
           (FStar.PCM.compatible a @x0 @x1 @x3 @x5)))
         ;; def=FStar.PCM.fst(159,4-163,53); use=FStar.PCM.fst(159,4-163,53)
         (forall ((@x6 Term))
          (! (implies
            (and
             (HasType @x6 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 a @x0 @x1 @x2))
             ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
             (Valid
              ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
              (FStar.PCM.composable a @x0 @x1 @x3 @x6))
             ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(163,8-163,25)
             (= (FStar.PCM.op a @x0 @x1 @x2 @x6) @x4)
             ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(163,37-163,42)
             (Valid
              ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(163,37-163,42)
              (FStar.PCM.composable a @x0 @x1 @x2 @x6)))
            ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(163,37-163,42)
            (or
             label_1
             ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(163,37-163,42)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(163,37-163,42)
              (FStar.PCM.composable a @x0 @x1 @x3 @x6))))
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

; QUERY ID: (FStar.PCM.frame_preserving_upd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (pcm: FStar.PCM.pcm a) (x: a) (y: a).
;   (* - Could not prove post-condition *)
;   (forall (frame: a). FStar.PCM.composable pcm frame x ==> FStar.PCM.composable pcm frame y) ==>
;   (forall (frame: a). FStar.PCM.composable pcm frame x ==> FStar.PCM.composable pcm frame y)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let frame_preserving’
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
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       ;; def=FStar.PCM.fst(172,4-172,69); use=FStar.PCM.fst(172,4-172,69)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 @x0)
           ;; def=FStar.PCM.fst(172,19-172,41); use=FStar.PCM.fst(172,19-172,41)
           (Valid
            ;; def=FStar.PCM.fst(172,19-172,41); use=FStar.PCM.fst(172,19-172,41)
            (FStar.PCM.composable a @x0 @x1 @x4 @x2)))
          ;; def=FStar.PCM.fst(172,46-172,68); use=FStar.PCM.fst(172,46-172,68)
          (Valid
           ;; def=FStar.PCM.fst(172,46-172,68); use=FStar.PCM.fst(172,46-172,68)
           (FStar.PCM.composable a @x0 @x1 @x4 @x3)))
         :qid @query.1)))
      ;; def=FStar.PCM.fst(172,4-173,101); use=FStar.PCM.fst(172,4-173,101)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 @x0)
          ;; def=FStar.PCM.fst(173,54-173,76); use=FStar.PCM.fst(173,54-173,76)
          (Valid
           ;; def=FStar.PCM.fst(173,54-173,76); use=FStar.PCM.fst(173,54-173,76)
           (FStar.PCM.composable a @x0 @x1 @x4 @x2)))
         ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(173,94-173,95)
         (or
          label_1
          ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(173,94-173,95)
          (Valid
           ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(173,94-173,95)
           (FStar.PCM.composable a @x0 @x1 @x4 @x3))))
        :qid @query.2)))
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

; QUERY ID: (FStar.PCM.frame_preserving, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.frame_preserving (Universe Term Term Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341 (Term Universe Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_5261e89d06ec4816e850ba1353daca44))
  :named @kick_partial_app_5261e89d06ec4816e850ba1353daca44))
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
; ==> interpretation
;;; Fact-ids: Name Prims.l_imp; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (implies (Valid @x0) (Valid @x1)) (Valid (Prims.l_imp @x0 @x1)))
    :pattern ((Prims.l_imp @x0 @x1))
    :qid l_imp-interp))
  :named l_imp-interp))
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
(declare-fun a () Universe)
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
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
(declare-fun Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(179,21-179,64); use=FStar.PCM.fst(179,21-179,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e))
  :named refinement_kinding_Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(179,21-179,64); use=FStar.PCM.fst(179,21-179,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(179,26-179,48); use=FStar.PCM.fst(179,26-179,48)
      (Valid
       ;; def=FStar.PCM.fst(179,26-179,48); use=FStar.PCM.fst(179,26-179,48)
       (FStar.PCM.frame_preserving @u2 @x3 @x4 (FStar.Ghost.reveal @u2 @x3 @x5) @x1))
      ;; def=FStar.PCM.fst(179,52-179,62); use=FStar.PCM.fst(179,52-179,62)
      (Valid
       ;; def=FStar.PCM.fst(179,52-179,62); use=FStar.PCM.fst(179,52-179,62)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e))
  :named refinement_interpretation_Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e))
; haseq for Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(179,21-179,64); use=FStar.PCM.fst(179,21-179,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6c60845c3039ade2ce8ad2c2853cca9e))
  :named haseqTm_refine_6c60845c3039ade2ce8ad2c2853cca9e))

(declare-fun Tm_refine_f794d1f3ca41bd587df960093b896a31 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f794d1f3ca41bd587df960093b896a31))
  :named refinement_kinding_Tm_refine_f794d1f3ca41bd587df960093b896a31))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(181,4-182,14)
      (Valid
       ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(181,4-182,14)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x3 @x4))
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f794d1f3ca41bd587df960093b896a31))
  :named refinement_interpretation_Tm_refine_f794d1f3ca41bd587df960093b896a31))
; haseq for Tm_refine_f794d1f3ca41bd587df960093b896a31
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f794d1f3ca41bd587df960093b896a31))
  :named haseqTm_refine_f794d1f3ca41bd587df960093b896a31))




; _: y: a{p.p.composable v y} -> prop
(declare-fun Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574 (Universe Term Term Term) Term)
; kinding_Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid kinding_Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574))
  :named kinding_Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574 @u2 @x3 @x4 @x5))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574 @u2 @x3 @x4 @x5)))
    :qid FStar.PCM_pre_typing_Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574))
  :named FStar.PCM_pre_typing_Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574))
; interpretation_Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574 @u1 @x2 @x3 @x4))
     (and
      ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.PCM.fst(181,4-182,14)
      (forall ((@x5 Term))
       (! (implies
         (HasType @x5 (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u1 @x2 @x3 @x4))
         (HasType (ApplyTT @x0 @x5) Prims.prop))
        :pattern ((ApplyTT @x0 @x5))
        :qid FStar.PCM_interpretation_Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574 @u1 @x2 @x3 @x4)))
    :qid FStar.PCM_interpretation_Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574))
  :named FStar.PCM_interpretation_Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574))

(declare-fun Tm_refine_6bbdfefda52c3881c15482f697410377 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6bbdfefda52c3881c15482f697410377 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6bbdfefda52c3881c15482f697410377 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6bbdfefda52c3881c15482f697410377))
  :named refinement_kinding_Tm_refine_6bbdfefda52c3881c15482f697410377))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bbdfefda52c3881c15482f697410377 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(181,4-182,14)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(181,4-182,14)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(181,4-182,14)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(181,4-182,14)
       (FStar.PCM.compatible @u2 @x3 @x4 (FStar.Ghost.reveal @u2 @x3 @x5) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bbdfefda52c3881c15482f697410377 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6bbdfefda52c3881c15482f697410377))
  :named refinement_interpretation_Tm_refine_6bbdfefda52c3881c15482f697410377))
; haseq for Tm_refine_6bbdfefda52c3881c15482f697410377
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6bbdfefda52c3881c15482f697410377 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_6bbdfefda52c3881c15482f697410377 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6bbdfefda52c3881c15482f697410377))
  :named haseqTm_refine_6bbdfefda52c3881c15482f697410377))

(declare-fun Tm_refine_3439c7a38f56491f012144672afb9fd8 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(182,13-182,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3439c7a38f56491f012144672afb9fd8))
  :named refinement_kinding_Tm_refine_3439c7a38f56491f012144672afb9fd8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(182,13-182,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(182,13-182,14)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(182,13-182,14)
       (FStar.PCM.composable @u2 @x3 @x4 (FStar.Ghost.reveal @u2 @x3 @x5) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3439c7a38f56491f012144672afb9fd8))
  :named refinement_interpretation_Tm_refine_3439c7a38f56491f012144672afb9fd8))
; haseq for Tm_refine_3439c7a38f56491f012144672afb9fd8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(182,13-182,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3439c7a38f56491f012144672afb9fd8))
  :named haseqTm_refine_3439c7a38f56491f012144672afb9fd8))



; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_a2d549f87087e7ac1bb6c15707c69521))
  :named @kick_partial_app_a2d549f87087e7ac1bb6c15707c69521))








(declare-fun Tm_abs_59a9abd59459815e7868447a2aa8cc5d (Universe Term Term Term) Term)
; typing_Tm_abs_59a9abd59459815e7868447a2aa8cc5d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_59a9abd59459815e7868447a2aa8cc5d @u0 @x1 @x2 @x3)
     (Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574 @u0 @x1 @x2 @x3))
    :pattern ((Tm_abs_59a9abd59459815e7868447a2aa8cc5d @u0 @x1 @x2 @x3))
    :qid typing_Tm_abs_59a9abd59459815e7868447a2aa8cc5d))
  :named typing_Tm_abs_59a9abd59459815e7868447a2aa8cc5d))
; interpretation_Tm_abs_59a9abd59459815e7868447a2aa8cc5d
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(181,4-182,14)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_59a9abd59459815e7868447a2aa8cc5d @u1 @x2 @x3 @x4) @x0)
     (Prims.eq2
      @u1
      @x2
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u1) @x2)
         (FStar.PCM.__proj__Mkpcm__item__p @u1 @x2 @x3))
        @x4)
       @x0)
      (ApplyTT
       (ApplyTT
        (ApplyTT
         (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u1) @x2)
         (FStar.PCM.__proj__Mkpcm__item__p @u1 @x2 @x3))
        @x0)
       @x4)))
    :pattern ((ApplyTT (Tm_abs_59a9abd59459815e7868447a2aa8cc5d @u1 @x2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_59a9abd59459815e7868447a2aa8cc5d))
  :named interpretation_Tm_abs_59a9abd59459815e7868447a2aa8cc5d))
; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (x: FStar.Ghost.erased a)
;   (v: a{FStar.PCM.frame_preserving p x v /\ p.refine v}).
;   (* - Could not prove post-condition *)
;   (forall (y: a{p.p.composable v y}).
;       (* - Could not prove post-condition *)
;       FStar.PCM.frame_preserving p x v /\ p.refine v ==> p.p.composable y v) /\
;   (forall (any_result: (_: y: a{p.p.composable v y} -> Prims.prop)).
;       (fun y -> p.p.op v y == p.p.op y v) == any_result ==>
;       (forall (pure_result: Prims.unit).
;           (forall (x: y: a{p.p.composable v y}). p.p.op v x == p.p.op x v) ==>
;           (forall (_: v: a{p.refine v /\ FStar.PCM.compatible p x v}).
;               (* - Could not prove post-condition *)
;               FStar.PCM.frame_preserving p x v /\ p.refine v ==>
;               p.refine v /\ FStar.PCM.compatible p v v /\
;               (forall (frame: a{FStar.PCM.composable p x frame}).
;                   {:pattern FStar.PCM.composable p x frame}
;                   FStar.PCM.composable p v frame /\
;                   (FStar.PCM.op p x frame == _ ==> FStar.PCM.op p v frame == v)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let frame_preserving_val_to_fp_upd’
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
       (HasType @x2 (FStar.Ghost.erased a @x0))
       (HasType @x3 (Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e a @x0 @x1 @x2)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(181,4-182,14)
      (and
       ;; def=FStar.PCM.fst(181,4-182,14); use=FStar.PCM.fst(181,4-182,14)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Tm_refine_f794d1f3ca41bd587df960093b896a31 a @x0 @x1 @x3))
           ;; def=FStar.PCM.fst(179,26-179,48); use=FStar.PCM.fst(181,4-182,14)
           (Valid
            ;; def=FStar.PCM.fst(179,26-179,48); use=FStar.PCM.fst(181,4-182,14)
            (FStar.PCM.frame_preserving a @x0 @x1 (FStar.Ghost.reveal a @x0 @x2) @x3))
           ;; def=FStar.PCM.fst(179,52-179,62); use=FStar.PCM.fst(181,4-182,14)
           (Valid
            ;; def=FStar.PCM.fst(179,52-179,62); use=FStar.PCM.fst(181,4-182,14)
            (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1) @x3)))
          ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(181,35-181,36)
          (or
           label_1
           ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(181,4-182,14)
           (Valid
            ;; def=FStar.PCM.fst(30,17-30,31); use=FStar.PCM.fst(181,4-182,14)
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok a) @x0)
               (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
              @x4)
             @x3))))
         :qid @query.1))
       ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(181,4-182,14)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Tm_arrow_1d169fb995c8c188ee1da03c3d1e8574 a @x0 @x1 @x3))
           ;; def=FStar.Classical.fsti(196,30-196,31); use=FStar.PCM.fst(181,4-182,14)
           (= (Tm_abs_59a9abd59459815e7868447a2aa8cc5d a @x0 @x1 @x3) @x4))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(181,14-181,26)
          (forall ((@x5 Term))
           (! (implies
             (and
              (HasType @x5 Prims.unit)
              ;; def=FStar.Classical.fsti(197,12-197,32); use=FStar.PCM.fst(181,14-181,26)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 (Tm_refine_f794d1f3ca41bd587df960093b896a31 a @x0 @x1 @x3))
                 ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(181,14-181,26)
                 (=
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                     (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                    @x3)
                   @x6)
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                     (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                    @x6)
                   @x3)))
                :qid @query.4)))
             ;; def=FStar.PCM.fst(181,4-182,14); use=FStar.PCM.fst(181,4-182,14)
             (forall ((@x6 Term))
              (! (implies
                (and
                 (HasType @x6 (Tm_refine_6bbdfefda52c3881c15482f697410377 a @x0 @x1 @x2))
                 ;; def=FStar.PCM.fst(179,26-179,48); use=FStar.PCM.fst(182,13-182,14)
                 (Valid
                  ;; def=FStar.PCM.fst(179,26-179,48); use=FStar.PCM.fst(182,13-182,14)
                  (FStar.PCM.frame_preserving a @x0 @x1 (FStar.Ghost.reveal a @x0 @x2) @x3))
                 ;; def=FStar.PCM.fst(179,52-179,62); use=FStar.PCM.fst(182,13-182,14)
                 (Valid
                  ;; def=FStar.PCM.fst(179,52-179,62); use=FStar.PCM.fst(182,13-182,14)
                  (ApplyTT
                   (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
                   @x3)))
                ;; def=FStar.PCM.fst(159,4-163,53); use=FStar.PCM.fst(182,13-182,14)
                (and
                 ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(182,13-182,14)
                 (or
                  label_2
                  ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(182,13-182,14)
                  (Valid
                   ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(182,13-182,14)
                   (ApplyTT
                    (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
                    @x3)))
                 ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(182,13-182,14)
                 (or
                  label_3
                  ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(182,13-182,14)
                  (Valid
                   ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(182,13-182,14)
                   (FStar.PCM.compatible a @x0 @x1 @x3 @x3)))
                 ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(182,13-182,14)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (Tm_refine_3439c7a38f56491f012144672afb9fd8 a @x0 @x1 @x2))
                    ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(182,13-182,14)
                    (and
                     ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(182,13-182,14)
                     (or
                      label_4
                      ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(182,13-182,14)
                      (Valid
                       ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(182,13-182,14)
                       (FStar.PCM.composable a @x0 @x1 @x3 @x7)))
                     (implies
                      ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(182,13-182,14)
                      (= (FStar.PCM.op a @x0 @x1 (FStar.Ghost.reveal a @x0 @x2) @x7) @x6)
                      ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(182,13-182,14)
                      (or
                       label_5
                       ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(182,13-182,14)
                       (= (FStar.PCM.op a @x0 @x1 @x3 @x7) @x3)))))
                   :pattern ((FStar.PCM.composable a @x0 @x1 (FStar.Ghost.reveal a @x0 @x2) @x7))
                   :qid @query.6))))
               :qid @query.5)))
            :qid @query.3)))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.PCM.frame_preserving_val_to_fp_upd, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.exclusive (Universe Term Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Tm_abs_a583238058c3f37d34ecd0bae165bf81 (Term Universe Term Term) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
(declare-fun Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 (Universe Term Term) Term)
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
; Equation for FStar.PCM.exclusive
;;; Fact-ids: Name FStar.PCM.exclusive; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(185,4-185,13); use=FStar.PCM.fst(185,4-185,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.PCM.exclusive @u0 @x1 @x2 @x3)
     (Prims.l_Forall @u0 @x1 (Tm_abs_a583238058c3f37d34ecd0bae165bf81 @x1 @u0 @x2 @x3)))
    :pattern ((FStar.PCM.exclusive @u0 @x1 @x2 @x3))
    :qid defn_equation_FStar.PCM.exclusive))
  :named defn_equation_FStar.PCM.exclusive))
; Equation for FStar.PCM.exclusive
;;; Fact-ids: Name FStar.PCM.exclusive; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(185,4-185,13); use=FStar.PCM.fst(185,4-185,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Valid (FStar.PCM.exclusive @u0 @x1 @x2 @x3))
     ;; def=FStar.PCM.fst(186,2-186,61); use=FStar.PCM.fst(186,2-186,61)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.PCM.fst(186,20-186,40); use=FStar.PCM.fst(186,20-186,40)
         (Valid
          ;; def=FStar.PCM.fst(186,20-186,40); use=FStar.PCM.fst(186,20-186,40)
          (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4)))
        ;; def=FStar.PCM.fst(186,45-186,61); use=FStar.PCM.fst(186,45-186,61)
        (=
         @x4
         (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))))
       :qid equation_FStar.PCM.exclusive.1)))
    :pattern ((FStar.PCM.exclusive @u0 @x1 @x2 @x3))
    :qid equation_FStar.PCM.exclusive))
  :named equation_FStar.PCM.exclusive))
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
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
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
; interpretation_Tm_abs_a583238058c3f37d34ecd0bae165bf81
;;; Fact-ids: Name FStar.PCM.exclusive; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(186,2-186,61); use=FStar.PCM.fst(186,2-186,61)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a583238058c3f37d34ecd0bae165bf81 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_imp
      (FStar.PCM.composable @u2 @x1 @x3 @x4 @x0)
      (Prims.eq2
       @u2
       @x1
       @x0
       (FStar.PCM.__proj__Mkpcm___item__one @u2 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u2 @x1 @x3)))))
    :pattern ((ApplyTT (Tm_abs_a583238058c3f37d34ecd0bae165bf81 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a583238058c3f37d34ecd0bae165bf81))
  :named interpretation_Tm_abs_a583238058c3f37d34ecd0bae165bf81))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.PCM.exclusive; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(186,2-186,61); use=FStar.PCM.fst(186,2-186,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a583238058c3f37d34ecd0bae165bf81 @x1 @u0 @x2 @x3)))
     ;; def=FStar.PCM.fst(186,2-186,61); use=FStar.PCM.fst(186,2-186,61)
     (forall ((@x4 Term))
      (! (implies
        (and
         (HasType @x4 @x1)
         ;; def=FStar.PCM.fst(186,20-186,40); use=FStar.PCM.fst(186,20-186,40)
         (Valid
          ;; def=FStar.PCM.fst(186,20-186,40); use=FStar.PCM.fst(186,20-186,40)
          (FStar.PCM.composable @u0 @x1 @x2 @x3 @x4)))
        ;; def=FStar.PCM.fst(186,45-186,61); use=FStar.PCM.fst(186,45-186,61)
        (=
         @x4
         (FStar.PCM.__proj__Mkpcm___item__one @u0 @x1 (FStar.PCM.__proj__Mkpcm__item__p @u0 @x1 @x2))))
       :qid l_quant_interp_29565d7b66356680bb93dfcd827e1c08.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_a583238058c3f37d34ecd0bae165bf81 @x1 @u0 @x2 @x3))))
    :qid l_quant_interp_29565d7b66356680bb93dfcd827e1c08))
  :named l_quant_interp_29565d7b66356680bb93dfcd827e1c08))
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
; refinement kinding
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,48); use=Prims.fst(281,39-281,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
  :named refinement_kinding_Tm_refine_d79dab86b7f5fc89b7215ab23d0f2c81))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.PCM.exclusive; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(185,4-185,13); use=FStar.PCM.fst(185,4-185,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (FStar.PCM.pcm @u0 @x1)) (HasType @x3 @x1))
     (HasType (FStar.PCM.exclusive @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((FStar.PCM.exclusive @u0 @x1 @x2 @x3))
    :qid typing_FStar.PCM.exclusive))
  :named typing_FStar.PCM.exclusive))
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
; typing_Tm_abs_a583238058c3f37d34ecd0bae165bf81
;;; Fact-ids: Name FStar.PCM.exclusive; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(186,2-186,61); use=FStar.PCM.fst(186,2-186,61)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a583238058c3f37d34ecd0bae165bf81 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a583238058c3f37d34ecd0bae165bf81 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a583238058c3f37d34ecd0bae165bf81))
  :named typing_Tm_abs_a583238058c3f37d34ecd0bae165bf81))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_a2d549f87087e7ac1bb6c15707c69521))
  :named @kick_partial_app_a2d549f87087e7ac1bb6c15707c69521))


; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (x: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.PCM.exclusive p x /\
;     (forall (pure_result: Prims.unit). FStar.PCM.frame_preserving p x p.p.one ==> p pure_result) ==>
;     (forall (pure_result: Prims.unit).
;         p.p.composable x p.p.one /\ p.p.op x p.p.one == x ==>
;         (forall (pure_result: Prims.unit).
;             p.p.composable p.p.one p.p.one /\ p.p.op p.p.one p.p.one == p.p.one ==> p pure_result))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let exclusive_is_frame_preserving’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.PCM.pcm a @x0)) (HasType @x2 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Prims.pure_post U_zero Prims.unit))
          ;; def=FStar.PCM.fst(190,20-190,33); use=FStar.PCM.fst(192,4-193,21)
          (Valid
           ;; def=FStar.PCM.fst(190,20-190,33); use=FStar.PCM.fst(192,4-193,21)
           (FStar.PCM.exclusive a @x0 @x1 @x2))
          ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(192,4-193,21)
          (forall ((@x4 Term))
           (! (implies
             (and
              (or label_1 (HasType @x4 Prims.unit))
              ;; def=FStar.PCM.fst(191,19-191,47); use=FStar.PCM.fst(192,4-193,21)
              (or
               label_2
               ;; def=FStar.PCM.fst(191,19-191,47); use=FStar.PCM.fst(192,4-193,21)
               (Valid
                ;; def=FStar.PCM.fst(191,19-191,47); use=FStar.PCM.fst(192,4-193,21)
                (FStar.PCM.frame_preserving
                 a
                 @x0
                 @x1
                 @x2
                 (FStar.PCM.__proj__Mkpcm___item__one
                  a
                  @x0
                  (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))))
             ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(192,4-193,21)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(192,4-193,21)
              (ApplyTT @x3 @x4)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(192,4-193,21)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(192,4-193,21)
               (ApplyTT @x3 @x4)))
            :qid @query.2)))
         ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(192,4-193,21)
         (forall ((@x4 Term))
          (! (implies
            (and
             (HasType @x4 Prims.unit)
             ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(192,4-193,21)
             (Valid
              ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(192,4-193,21)
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok a) @x0)
                 (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                @x2)
               (FStar.PCM.__proj__Mkpcm___item__one
                a
                @x0
                (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))
             ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.PCM.fst(192,4-193,21)
             (=
              (ApplyTT
               (ApplyTT
                (ApplyTT
                 (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                 (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                @x2)
               (FStar.PCM.__proj__Mkpcm___item__one
                a
                @x0
                (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))
              @x2))
            ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(192,4-193,21)
            (forall ((@x5 Term))
             (! (implies
               (and
                (HasType @x5 Prims.unit)
                ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(192,4-193,21)
                (Valid
                 ;; def=FStar.PCM.fst(64,9-64,29); use=FStar.PCM.fst(192,4-193,21)
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok a) @x0)
                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                   (FStar.PCM.__proj__Mkpcm___item__one
                    a
                    @x0
                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))
                  (FStar.PCM.__proj__Mkpcm___item__one
                   a
                   @x0
                   (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))
                ;; def=FStar.PCM.fst(65,9-65,26); use=FStar.PCM.fst(192,4-193,21)
                (=
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                   (FStar.PCM.__proj__Mkpcm___item__one
                    a
                    @x0
                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))
                  (FStar.PCM.__proj__Mkpcm___item__one
                   a
                   @x0
                   (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1)))
                 (FStar.PCM.__proj__Mkpcm___item__one
                  a
                  @x0
                  (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))))
               ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(192,4-193,21)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(192,4-193,21)
                (ApplyTT @x3 @x5)))
              :qid @query.4)))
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

; QUERY ID: (FStar.PCM.exclusive_is_frame_preserving, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Tm_refine_8157fde0532d9ef693c74298825c2165 (Universe Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_a50689e9ca9bc10a7e1cd554d6db3bc8))
  :named @kick_partial_app_a50689e9ca9bc10a7e1cd554d6db3bc8))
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
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8157fde0532d9ef693c74298825c2165 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8157fde0532d9ef693c74298825c2165))
  :named refinement_kinding_Tm_refine_8157fde0532d9ef693c74298825c2165))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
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
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))




; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (x: a).
;   (* - Could not prove post-condition *)
;   forall (v: a{p.refine v /\ FStar.PCM.compatible p x v}).
;     (* - Could not prove post-condition *)
;     p.refine v /\ FStar.PCM.compatible p x v ==>
;     p.refine v /\ FStar.PCM.compatible p x v /\
;     (forall (frame: a{FStar.PCM.composable p x frame}). {:pattern FStar.PCM.composable p x frame}
;         FStar.PCM.composable p x frame)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let no_op_is_frame_preserving’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.PCM.pcm a @x0)) (HasType @x2 @x0))
      ;; def=FStar.PCM.fst(200,4-200,14); use=FStar.PCM.fst(200,4-200,14)
      (forall ((@x3 Term))
       (! (implies
         (and
          (HasType @x3 (Tm_refine_8157fde0532d9ef693c74298825c2165 a @x0 @x1 @x2))
          ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(200,13-200,14)
          (Valid
           ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(200,13-200,14)
           (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1) @x3))
          ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(200,13-200,14)
          (Valid
           ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(200,13-200,14)
           (FStar.PCM.compatible a @x0 @x1 @x2 @x3)))
         ;; def=FStar.PCM.fst(159,4-163,53); use=FStar.PCM.fst(200,13-200,14)
         (and
          ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(200,13-200,14)
          (or
           label_1
           ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(200,13-200,14)
           (Valid
            ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(200,13-200,14)
            (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1) @x3)))
          ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(200,13-200,14)
          (or
           label_2
           ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(200,13-200,14)
           (Valid
            ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(200,13-200,14)
            (FStar.PCM.compatible a @x0 @x1 @x2 @x3)))
          ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(200,13-200,14)
          (forall ((@x4 Term))
           (! (implies
             (HasType @x4 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 a @x0 @x1 @x2))
             ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(200,13-200,14)
             (or
              label_3
              ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(200,13-200,14)
              (Valid
               ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(200,13-200,14)
               (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
            :pattern ((FStar.PCM.composable a @x0 @x1 @x2 @x4))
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

; QUERY ID: (FStar.PCM.no_op_is_frame_preserving, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.PCM.frame_preserving_upd (Universe Term Term Term Term) Term)
; v: a{p.refine v /\ compatible p x v}   -> v_new:     a       { p.refine v_new /\ compatible p y v_new /\         (forall (frame: a{composable p x frame}). {:pattern composable p x frame}             composable p y frame /\ (op p x frame == v ==> op p y frame == v_new)) }
(declare-fun Tm_arrow_e64b5bb03c41d368188b20cb09670a72 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_bda0467d3cd9f0c6146626736bff2d1a (Universe Term Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.no_op_is_frame_preserving; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_594dc0a66476397404b361f728439cb6))
  :named @kick_partial_app_594dc0a66476397404b361f728439cb6))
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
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
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))








(declare-fun
 Tm_refine_f3c0ecf698f118f07b06236906c7bb35
 (Universe Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(207,13-207,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_f3c0ecf698f118f07b06236906c7bb35 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_refine_f3c0ecf698f118f07b06236906c7bb35 @u0 @x1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f3c0ecf698f118f07b06236906c7bb35))
  :named refinement_kinding_Tm_refine_f3c0ecf698f118f07b06236906c7bb35))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(207,13-207,20)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f3c0ecf698f118f07b06236906c7bb35 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(207,13-207,20)
      (Valid
       ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(207,13-207,20)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(207,13-207,20)
      (Valid
       ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(207,13-207,20)
       (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x1))
      ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(207,13-207,20)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 @u2 @x3 @x4 @x6))
         ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(207,13-207,20)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(207,13-207,20)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(207,13-207,20)
           (FStar.PCM.composable @u2 @x3 @x4 @x5 @x9))
          ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.PCM.fst(207,13-207,20)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(207,13-207,20)
           (= (FStar.PCM.op @u2 @x3 @x4 @x6 @x9) (ApplyTT @x7 @x8))
           ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(207,13-207,20)
           (= (FStar.PCM.op @u2 @x3 @x4 @x5 @x9) @x1))))
        :pattern ((FStar.PCM.composable @u2 @x3 @x4 @x6 @x9))
        :qid refinement_interpretation_Tm_refine_f3c0ecf698f118f07b06236906c7bb35.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_f3c0ecf698f118f07b06236906c7bb35 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_f3c0ecf698f118f07b06236906c7bb35))
  :named refinement_interpretation_Tm_refine_f3c0ecf698f118f07b06236906c7bb35))
; haseq for Tm_refine_f3c0ecf698f118f07b06236906c7bb35
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(207,13-207,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u0 (Tm_refine_f3c0ecf698f118f07b06236906c7bb35 @u0 @x1 @x2 @x3 @x4 @x5 @x6)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid
       (Prims.hasEq @u0 (Tm_refine_f3c0ecf698f118f07b06236906c7bb35 @u0 @x1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_f3c0ecf698f118f07b06236906c7bb35))
  :named haseqTm_refine_f3c0ecf698f118f07b06236906c7bb35))




; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (x: a)
;   (y: a)
;   (z: a)
;   (f: FStar.PCM.frame_preserving_upd p x y)
;   (g: FStar.PCM.frame_preserving_upd p y z).
;   (* - Could not prove post-condition *)
;   forall (v: a{p.refine v /\ FStar.PCM.compatible p x v}).
;     (* - Could not prove post-condition *)
;     (p.refine (f v) /\ FStar.PCM.compatible p y (f v) /\
;       (forall (frame: a{FStar.PCM.composable p x frame}). {:pattern FStar.PCM.composable p x frame}
;           FStar.PCM.composable p y frame /\
;           (FStar.PCM.op p x frame == v ==> FStar.PCM.op p y frame == f v)) ==>
;       p.refine (f v) /\ FStar.PCM.compatible p y (f v)) /\
;     (forall (return_val: v: a{p.refine v /\ FStar.PCM.compatible p y v}).
;         return_val == f v ==>
;         (forall (any_result:
;             v_new:
;             a
;               { p.refine v_new /\ FStar.PCM.compatible p z v_new /\
;                 (forall (frame: a{FStar.PCM.composable p y frame}).
;                     {:pattern FStar.PCM.composable p y frame}
;                     FStar.PCM.composable p z frame /\
;                     (FStar.PCM.op p y frame == f v ==> FStar.PCM.op p z frame == v_new)) }).
;             g (f v) == any_result ==>
;             p.refine (g (f v)) /\ FStar.PCM.compatible p z (g (f v)) /\
;             (forall (frame: a{FStar.PCM.composable p y frame}).
;                 {:pattern FStar.PCM.composable p y frame}
;                 FStar.PCM.composable p z frame /\
;                 (FStar.PCM.op p y frame == f v ==> FStar.PCM.op p z frame == g (f v))) ==>
;             p.refine (g (f v)) /\ FStar.PCM.compatible p z (g (f v)) /\
;             (forall (frame: a{FStar.PCM.composable p x frame}).
;                 {:pattern FStar.PCM.composable p x frame}
;                 FStar.PCM.composable p z frame /\
;                 (FStar.PCM.op p x frame == v ==> FStar.PCM.op p z frame == g (f v)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let compose_frame_preserving_updates’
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
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 (FStar.PCM.frame_preserving_upd a @x0 @x1 @x2 @x3))
       (HasType @x6 (FStar.PCM.frame_preserving_upd a @x0 @x1 @x3 @x4)))
      ;; def=FStar.PCM.fst(207,4-207,20); use=FStar.PCM.fst(207,4-207,20)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (Tm_refine_8157fde0532d9ef693c74298825c2165 a @x0 @x1 @x2))
         ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(207,13-207,20)
         (and
          (implies
           ;; def=FStar.PCM.fst(159,4-163,53); use=FStar.PCM.fst(207,15-207,20)
           (and
            ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(207,15-207,20)
            (Valid
             ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(207,15-207,20)
             (ApplyTT
              (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
              (ApplyTT @x5 @x7)))
            ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(207,15-207,20)
            (Valid
             ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(207,15-207,20)
             (FStar.PCM.compatible a @x0 @x1 @x3 (ApplyTT @x5 @x7)))
            ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(207,15-207,20)
            (forall ((@x8 Term))
             (! (implies
               (HasType @x8 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 a @x0 @x1 @x2))
               ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(207,15-207,20)
               (and
                ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(207,15-207,20)
                (Valid
                 ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(207,15-207,20)
                 (FStar.PCM.composable a @x0 @x1 @x3 @x8))
                ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.PCM.fst(207,15-207,20)
                (implies
                 ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(207,15-207,20)
                 (= (FStar.PCM.op a @x0 @x1 @x2 @x8) @x7)
                 ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(207,15-207,20)
                 (= (FStar.PCM.op a @x0 @x1 @x3 @x8) (ApplyTT @x5 @x7)))))
              :pattern ((FStar.PCM.composable a @x0 @x1 @x2 @x8))
              :qid @query.2)))
           ;; def=FStar.PCM.fst(155,4-156,20); use=FStar.PCM.fst(207,15-207,20)
           (and
            ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(207,15-207,20)
            (or
             label_1
             ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(207,15-207,20)
             (Valid
              ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(207,15-207,20)
              (ApplyTT
               (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
               (ApplyTT @x5 @x7))))
            ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(207,15-207,20)
            (or
             label_2
             ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(207,15-207,20)
             (Valid
              ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(207,15-207,20)
              (FStar.PCM.compatible a @x0 @x1 @x3 (ApplyTT @x5 @x7))))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.PCM.fst(207,13-207,20)
          (forall ((@x8 Term))
           (! (implies
             (and
              (HasType @x8 (Tm_refine_8157fde0532d9ef693c74298825c2165 a @x0 @x1 @x3))
              ;; def=Prims.fst(322,26-322,41); use=FStar.PCM.fst(207,13-207,20)
              (= @x8 (ApplyTT @x5 @x7)))
             ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(207,13-207,20)
             (forall ((@x9 Term))
              (! (implies
                (and
                 (HasType @x9 (Tm_refine_f3c0ecf698f118f07b06236906c7bb35 a @x0 @x1 @x4 @x3 @x5 @x7))
                 ;; def=FStar.PCM.fst(158,2-207,20); use=FStar.PCM.fst(207,13-207,20)
                 (= (ApplyTT @x6 (ApplyTT @x5 @x7)) @x9)
                 ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(207,13-207,20)
                 (Valid
                  ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(207,13-207,20)
                  (ApplyTT
                   (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
                   (ApplyTT @x6 (ApplyTT @x5 @x7))))
                 ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(207,13-207,20)
                 (Valid
                  ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(207,13-207,20)
                  (FStar.PCM.compatible a @x0 @x1 @x4 (ApplyTT @x6 (ApplyTT @x5 @x7))))
                 ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(207,13-207,20)
                 (forall ((@x10 Term))
                  (! (implies
                    (HasType @x10 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 a @x0 @x1 @x3))
                    ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(207,13-207,20)
                    (and
                     ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(207,13-207,20)
                     (Valid
                      ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(207,13-207,20)
                      (FStar.PCM.composable a @x0 @x1 @x4 @x10))
                     ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.PCM.fst(207,13-207,20)
                     (implies
                      ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(207,13-207,20)
                      (= (FStar.PCM.op a @x0 @x1 @x3 @x10) (ApplyTT @x5 @x7))
                      ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(207,13-207,20)
                      (= (FStar.PCM.op a @x0 @x1 @x4 @x10) (ApplyTT @x6 (ApplyTT @x5 @x7))))))
                   :pattern ((FStar.PCM.composable a @x0 @x1 @x3 @x10))
                   :qid @query.5)))
                ;; def=FStar.PCM.fst(159,4-163,53); use=FStar.PCM.fst(207,13-207,20)
                (and
                 ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(207,13-207,20)
                 (or
                  label_3
                  ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(207,13-207,20)
                  (Valid
                   ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(207,13-207,20)
                   (ApplyTT
                    (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
                    (ApplyTT @x6 (ApplyTT @x5 @x7)))))
                 ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(207,13-207,20)
                 (or
                  label_4
                  ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(207,13-207,20)
                  (Valid
                   ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(207,13-207,20)
                   (FStar.PCM.compatible a @x0 @x1 @x4 (ApplyTT @x6 (ApplyTT @x5 @x7)))))
                 ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(207,13-207,20)
                 (forall ((@x10 Term))
                  (! (implies
                    (HasType @x10 (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 a @x0 @x1 @x2))
                    ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(207,13-207,20)
                    (and
                     ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(207,13-207,20)
                     (or
                      label_5
                      ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(207,13-207,20)
                      (Valid
                       ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(207,13-207,20)
                       (FStar.PCM.composable a @x0 @x1 @x4 @x10)))
                     (implies
                      ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(207,13-207,20)
                      (= (FStar.PCM.op a @x0 @x1 @x2 @x10) @x7)
                      ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(207,13-207,20)
                      (or
                       label_6
                       ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(207,13-207,20)
                       (= (FStar.PCM.op a @x0 @x1 @x4 @x10) (ApplyTT @x6 (ApplyTT @x5 @x7)))))))
                   :pattern ((FStar.PCM.composable a @x0 @x1 @x2 @x10))
                   :qid @query.6))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.PCM.compose_frame_preserving_updates, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; kick_partial_app
;;; Fact-ids: Name FStar.PCM.compose_frame_preserving_updates; Namespace FStar.PCM
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_4452a03cae4b9d8d4cbf2de0ace3a410))
  :named @kick_partial_app_4452a03cae4b9d8d4cbf2de0ace3a410))
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_54 () Bool)
(declare-fun label_53 () Bool)
(declare-fun label_52 () Bool)
(declare-fun label_51 () Bool)
(declare-fun label_50 () Bool)
(declare-fun label_49 () Bool)
(declare-fun label_48 () Bool)
(declare-fun label_47 () Bool)
(declare-fun label_46 () Bool)
(declare-fun label_45 () Bool)
(declare-fun label_44 () Bool)
(declare-fun label_43 () Bool)
(declare-fun label_42 () Bool)
(declare-fun label_41 () Bool)
(declare-fun label_40 () Bool)
(declare-fun label_39 () Bool)
(declare-fun label_38 () Bool)
(declare-fun label_37 () Bool)
(declare-fun label_36 () Bool)
(declare-fun label_35 () Bool)
(declare-fun label_34 () Bool)
(declare-fun label_33 () Bool)
(declare-fun label_32 () Bool)
(declare-fun label_31 () Bool)
(declare-fun label_30 () Bool)
(declare-fun label_29 () Bool)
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
(declare-fun Tm_refine_1fb1e3e8061501aa6bc961882746e6ef (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(210,2-210,66); use=FStar.PCM.fst(210,2-210,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_1fb1e3e8061501aa6bc961882746e6ef))
  :named refinement_kinding_Tm_refine_1fb1e3e8061501aa6bc961882746e6ef))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(210,2-210,66); use=FStar.PCM.fst(210,2-210,66)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(210,14-210,37)
      (Valid
       ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(210,14-210,37)
       (FStar.PCM.composable @u2 @x3 @x4 @x5 @x1))
      ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(210,41-210,64)
      (Valid
       ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(210,41-210,64)
       (FStar.PCM.composable @u2 @x3 @x4 @x6 @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_1fb1e3e8061501aa6bc961882746e6ef))
  :named refinement_interpretation_Tm_refine_1fb1e3e8061501aa6bc961882746e6ef))
; haseq for Tm_refine_1fb1e3e8061501aa6bc961882746e6ef
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(210,2-210,66); use=FStar.PCM.fst(210,2-210,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_1fb1e3e8061501aa6bc961882746e6ef))
  :named haseqTm_refine_1fb1e3e8061501aa6bc961882746e6ef))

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

(declare-fun Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(213,4-231,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8))
  :named refinement_kinding_Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(213,4-231,5)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(213,4-231,5)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(213,4-231,5)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(213,4-231,5)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(213,4-231,5)
       (FStar.PCM.compatible @u2 @x3 @x4 (FStar.PCM.op @u2 @x3 @x4 @x5 @x6) @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8))
  :named refinement_interpretation_Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8))
; haseq for Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(213,4-231,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_eb45bc79080bbd9b407d8bf757a70ce8))
  :named haseqTm_refine_eb45bc79080bbd9b407d8bf757a70ce8))


(declare-fun Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-119,67); use=FStar.PCM.fst(214,4-214,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e))
  :named refinement_kinding_Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-119,67); use=FStar.PCM.fst(214,4-214,19)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(119,20-119,42); use=FStar.PCM.fst(214,4-214,19)
      (Valid
       ;; def=FStar.PCM.fst(119,20-119,42); use=FStar.PCM.fst(214,4-214,19)
       (FStar.PCM.composable @u2 @x3 @x4 (FStar.PCM.op @u2 @x3 @x4 @x5 @x6) @x1))
      ;; def=FStar.PCM.fst(119,46-119,65); use=FStar.PCM.fst(214,4-214,19)
      (= (FStar.PCM.op @u2 @x3 @x4 @x1 (FStar.PCM.op @u2 @x3 @x4 @x5 @x6)) @x7)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e))
  :named refinement_interpretation_Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e))
; haseq for Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-119,67); use=FStar.PCM.fst(214,4-214,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_545d6efeb2e1bc57b1c2dd86cfed083e))
  :named haseqTm_refine_545d6efeb2e1bc57b1c2dd86cfed083e))



; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm___item__op @u0 @x1 @x2))
    :qid @kick_partial_app_a2d549f87087e7ac1bb6c15707c69521))
  :named @kick_partial_app_a2d549f87087e7ac1bb6c15707c69521))











(declare-fun Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(120,4-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca))
  :named refinement_kinding_Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(120,4-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(214,4-231,5)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(214,4-231,5)
       (forall ((@x7 Term))
        (! (implies
          (and
           (HasType @x7 Prims.unit)
           ;; def=FStar.PCM.fst(214,42-214,60); use=FStar.PCM.fst(214,4-231,5)
           (Valid
            ;; def=FStar.PCM.fst(214,42-214,60); use=FStar.PCM.fst(214,4-231,5)
            (FStar.PCM.compatible @u2 @x3 @x4 @x5 @x6)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(214,4-231,5)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(214,4-231,5)
           (= @x7 @x1)))
         :qid refinement_interpretation_Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca))
  :named refinement_interpretation_Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca))
; haseq for Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(120,4-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_d701032ce2a9bdc29ba7bf583d3c11ca))
  :named haseqTm_refine_d701032ce2a9bdc29ba7bf583d3c11ca))
; frame: a{composable p (op p x subframe) frame /\ op p frame (op p x subframe) == v}   -> Lemma (ensures compatible p x v)
(declare-fun Tm_arrow_6975a40164303e90d0813e8de0c90b88 (Universe Term Term Term Term Term) Term)
; kinding_Tm_arrow_6975a40164303e90d0813e8de0c90b88
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_arrow_6975a40164303e90d0813e8de0c90b88 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_arrow_6975a40164303e90d0813e8de0c90b88 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid kinding_Tm_arrow_6975a40164303e90d0813e8de0c90b88))
  :named kinding_Tm_arrow_6975a40164303e90d0813e8de0c90b88))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_6975a40164303e90d0813e8de0c90b88 @u2 @x3 @x4 @x5 @x6 @x7))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_arrow_6975a40164303e90d0813e8de0c90b88 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid FStar.PCM_pre_typing_Tm_arrow_6975a40164303e90d0813e8de0c90b88))
  :named FStar.PCM_pre_typing_Tm_arrow_6975a40164303e90d0813e8de0c90b88))
; interpretation_Tm_arrow_6975a40164303e90d0813e8de0c90b88
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_6975a40164303e90d0813e8de0c90b88 @u1 @x2 @x3 @x4 @x5 @x6))
     (and
      ;; def=FStar.PCM.fst(119,10-120,16); use=FStar.PCM.fst(214,4-231,5)
      (forall ((@x7 Term))
       (! (implies
         (HasType @x7 (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e @u1 @x2 @x3 @x4 @x5 @x6))
         (HasType (ApplyTT @x0 @x7) (Tm_refine_d701032ce2a9bdc29ba7bf583d3c11ca @u1 @x2 @x3 @x4 @x6)))
        :pattern ((ApplyTT @x0 @x7))
        :qid FStar.PCM_interpretation_Tm_arrow_6975a40164303e90d0813e8de0c90b88.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_6975a40164303e90d0813e8de0c90b88 @u1 @x2 @x3 @x4 @x5 @x6)))
    :qid FStar.PCM_interpretation_Tm_arrow_6975a40164303e90d0813e8de0c90b88))
  :named FStar.PCM_interpretation_Tm_arrow_6975a40164303e90d0813e8de0c90b88))









(declare-fun Tm_refine_5466e19687a346414b1204cecd5121c3 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(218,12-218,60); use=FStar.PCM.fst(218,12-218,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_5466e19687a346414b1204cecd5121c3 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_5466e19687a346414b1204cecd5121c3 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_5466e19687a346414b1204cecd5121c3))
  :named refinement_kinding_Tm_refine_5466e19687a346414b1204cecd5121c3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(218,12-218,60); use=FStar.PCM.fst(218,12-218,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5466e19687a346414b1204cecd5121c3 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(218,22-218,58)
      (Valid
       ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(218,22-218,58)
       (FStar.PCM.composable @u2 @x3 @x4 (FStar.PCM.op @u2 @x3 @x4 @x5 @x6) @x1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_5466e19687a346414b1204cecd5121c3 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_5466e19687a346414b1204cecd5121c3))
  :named refinement_interpretation_Tm_refine_5466e19687a346414b1204cecd5121c3))
; haseq for Tm_refine_5466e19687a346414b1204cecd5121c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(218,12-218,60); use=FStar.PCM.fst(218,12-218,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_5466e19687a346414b1204cecd5121c3 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_5466e19687a346414b1204cecd5121c3 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_5466e19687a346414b1204cecd5121c3))
  :named haseqTm_refine_5466e19687a346414b1204cecd5121c3))
(declare-fun Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 () Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! (HasType Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(219,6-221,60); use=FStar.PCM.fst(219,6-219,11)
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





























(declare-fun
 Tm_refine_f8071f0905b841267d053445f0dd0b05
 (Universe Term Term Term Term Term Term Term Term)
 Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(219,6-221,60); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (HasType
     (Tm_refine_f8071f0905b841267d053445f0dd0b05 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type U_zero))
    :pattern
     ((HasType
       (Tm_refine_f8071f0905b841267d053445f0dd0b05 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f8071f0905b841267d053445f0dd0b05))
  :named refinement_kinding_Tm_refine_f8071f0905b841267d053445f0dd0b05))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(219,6-221,60); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term)
     (@x10 Term))
   (! (iff
     (HasTypeFuel
      @u0
      @x1
      (Tm_refine_f8071f0905b841267d053445f0dd0b05 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(214,4-231,5)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(214,4-231,5)
       (forall ((@x11 Term))
        (! (implies
          (and
           (HasType @x11 Prims.unit)
           ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(214,4-231,5)
           (Valid
            ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(214,4-231,5)
            (FStar.PCM.composable @u2 @x3 @x4 (FStar.PCM.op @u2 @x3 @x4 @x5 @x6) @x7))
           ;; def=FStar.PCM.fst(220,13-220,86); use=FStar.PCM.fst(214,4-231,5)
           (implies
            ;; def=FStar.PCM.fst(220,14-220,47); use=FStar.PCM.fst(214,4-231,5)
            (= (FStar.PCM.op @u2 @x3 @x4 (FStar.PCM.op @u2 @x3 @x4 @x8 @x6) @x7) @x9)
            ;; def=FStar.PCM.fst(220,52-220,85); use=FStar.PCM.fst(214,4-231,5)
            (= (FStar.PCM.op @u2 @x3 @x4 (FStar.PCM.op @u2 @x3 @x4 @x5 @x6) @x7) @x10)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(214,4-231,5)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(214,4-231,5)
           (= @x11 @x1)))
         :qid refinement_interpretation_Tm_refine_f8071f0905b841267d053445f0dd0b05.1)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_f8071f0905b841267d053445f0dd0b05 @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_f8071f0905b841267d053445f0dd0b05))
  :named refinement_interpretation_Tm_refine_f8071f0905b841267d053445f0dd0b05))
; haseq for Tm_refine_f8071f0905b841267d053445f0dd0b05
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(219,6-221,60); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@u0 Universe)
     (@x1 Term)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (Valid
      (Prims.hasEq
       U_zero
       (Tm_refine_f8071f0905b841267d053445f0dd0b05 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq
        U_zero
        (Tm_refine_f8071f0905b841267d053445f0dd0b05 @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_f8071f0905b841267d053445f0dd0b05))
  :named haseqTm_refine_f8071f0905b841267d053445f0dd0b05))
; frame: a{composable p (op p x subframe) frame}   -> Lemma       (ensures         composable p (op p y subframe) frame /\         (op p (op p x subframe) frame == v ==> op p (op p y subframe) frame == any_result))       [SMTPat (composable p (op p y subframe) frame)]
(declare-fun
 Tm_arrow_a956aae72843f2d6cf13534788e969ce
 (Universe Term Term Term Term Term Term Term)
 Term)
; kinding_Tm_arrow_a956aae72843f2d6cf13534788e969ce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(218,12-221,60); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_arrow_a956aae72843f2d6cf13534788e969ce @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_arrow_a956aae72843f2d6cf13534788e969ce @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid kinding_Tm_arrow_a956aae72843f2d6cf13534788e969ce))
  :named kinding_Tm_arrow_a956aae72843f2d6cf13534788e969ce))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(218,12-221,60); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_a956aae72843f2d6cf13534788e969ce @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_a956aae72843f2d6cf13534788e969ce @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid FStar.PCM_pre_typing_Tm_arrow_a956aae72843f2d6cf13534788e969ce))
  :named FStar.PCM_pre_typing_Tm_arrow_a956aae72843f2d6cf13534788e969ce))
; interpretation_Tm_arrow_a956aae72843f2d6cf13534788e969ce
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(218,12-221,60); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a956aae72843f2d6cf13534788e969ce @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      ;; def=FStar.PCM.fst(218,12-221,60); use=FStar.PCM.fst(214,4-231,5)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_5466e19687a346414b1204cecd5121c3 @u1 @x2 @x3 @x4 @x5))
         (HasType
          (ApplyTT @x0 @x9)
          (Tm_refine_f8071f0905b841267d053445f0dd0b05 @u1 @x2 @x3 @x6 @x5 @x9 @x4 @x7 @x8)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.PCM_interpretation_Tm_arrow_a956aae72843f2d6cf13534788e969ce.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_a956aae72843f2d6cf13534788e969ce @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid FStar.PCM_interpretation_Tm_arrow_a956aae72843f2d6cf13534788e969ce))
  :named FStar.PCM_interpretation_Tm_arrow_a956aae72843f2d6cf13534788e969ce))








(declare-fun Tm_refine_f794d1f3ca41bd587df960093b896a31 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.PCM.fst(228,6-230,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f794d1f3ca41bd587df960093b896a31))
  :named refinement_kinding_Tm_refine_f794d1f3ca41bd587df960093b896a31))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.PCM.fst(228,6-230,36)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(228,6-230,36)
      (Valid
       ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(228,6-230,36)
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok @u2) @x3)
          (FStar.PCM.__proj__Mkpcm__item__p @u2 @x3 @x4))
         @x5)
        @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f794d1f3ca41bd587df960093b896a31))
  :named refinement_interpretation_Tm_refine_f794d1f3ca41bd587df960093b896a31))
; haseq for Tm_refine_f794d1f3ca41bd587df960093b896a31
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(37,2-37,23); use=FStar.PCM.fst(228,6-230,36)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_f794d1f3ca41bd587df960093b896a31 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f794d1f3ca41bd587df960093b896a31))
  :named haseqTm_refine_f794d1f3ca41bd587df960093b896a31))








(declare-fun Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c (Universe Term Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(120,4-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c))
  :named refinement_kinding_Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(120,4-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Prims.fst(588,71-588,95); use=FStar.PCM.fst(214,4-231,5)
      (not
       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(214,4-231,5)
       (forall ((@x8 Term))
        (! (implies
          (and
           (HasType @x8 Prims.unit)
           ;; def=FStar.PCM.fst(227,42-227,76); use=FStar.PCM.fst(214,4-231,5)
           (Valid
            ;; def=FStar.PCM.fst(227,42-227,76); use=FStar.PCM.fst(214,4-231,5)
            (FStar.PCM.compatible @u2 @x3 @x4 (FStar.PCM.op @u2 @x3 @x4 @x5 @x6) @x7)))
          ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(214,4-231,5)
          (not
           ;; def=Prims.fst(588,86-588,93); use=FStar.PCM.fst(214,4-231,5)
           (= @x8 @x1)))
         :qid refinement_interpretation_Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c.1)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c))
  :named refinement_interpretation_Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c))
; haseq for Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(120,4-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_8c5adc836f2c42a97a565bfe8b7f562c))
  :named haseqTm_refine_8c5adc836f2c42a97a565bfe8b7f562c))
; frame: a{composable p (op p x subframe) frame /\ op p frame (op p x subframe) == v}   -> Lemma (ensures compatible p (op p y subframe) any_result)
(declare-fun
 Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a
 (Universe Term Term Term Term Term Term Term)
 Term)
; kinding_Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (HasType
     (Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
     (Tm_type @u0))
    :pattern
     ((HasType
       (Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a @u0 @x1 @x2 @x3 @x4 @x5 @x6 @x7)
       (Tm_type @u0)))
    :qid kinding_Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a))
  :named kinding_Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term)
     (@x9 Term))
   (! (implies
     (HasTypeFuel
      @u0
      @x1
      (Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9))
     (is-Tm_arrow (PreType @x1)))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a @u2 @x3 @x4 @x5 @x6 @x7 @x8 @x9)))
    :qid FStar.PCM_pre_typing_Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a))
  :named FStar.PCM_pre_typing_Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a))
; interpretation_Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a
;;; Fact-ids: 
(assert
 (! ;; def=FStar.PCM.fst(119,10-120,16); use=FStar.PCM.fst(214,4-231,5)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@x2 Term)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8))
     (and
      ;; def=FStar.PCM.fst(119,10-120,16); use=FStar.PCM.fst(214,4-231,5)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e @u1 @x2 @x3 @x4 @x5 @x6))
         (HasType
          (ApplyTT @x0 @x9)
          (Tm_refine_8c5adc836f2c42a97a565bfe8b7f562c @u1 @x2 @x3 @x7 @x5 @x8)))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.PCM_interpretation_Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a @u1 @x2 @x3 @x4 @x5 @x6 @x7 @x8)))
    :qid FStar.PCM_interpretation_Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a))
  :named FStar.PCM_interpretation_Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a))





; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (x: a)
;   (y: a)
;   (subframe: a{FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe})
;   (f: FStar.PCM.frame_preserving_upd p x y).
;   (FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe ==>
;     FStar.PCM.composable p x subframe) /\
;   (forall (any_result:
;       subframe: a{FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe}).
;       subframe == any_result ==>
;       (forall (any_result: a).
;           FStar.PCM.op p x subframe == any_result ==>
;           FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe ==>
;           FStar.PCM.composable p y subframe)) /\
;   (forall (v: a).
;       p.refine v ==>
;       FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe ==>
;       FStar.PCM.composable p x subframe) /\
;   (forall (v: a{p.refine v /\ FStar.PCM.compatible p (FStar.PCM.op p x subframe) v}).
;       (* - Could not prove post-condition *)
;       (FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe ==>
;         FStar.PCM.composable p x subframe) /\
;       (forall (any_result:
;           subframe: a{FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe}).
;           subframe == any_result ==>
;           (forall (any_result: a).
;               FStar.PCM.op p x subframe == any_result ==>
;               (forall (frame: a).
;                   (FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe ==>
;                     FStar.PCM.composable p x subframe) /\
;                   (FStar.PCM.composable p (FStar.PCM.op p x subframe) frame ==>
;                     (FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe ==>
;                       FStar.PCM.composable p x subframe) /\
;                     (forall (any_result:
;                         subframe:
;                         a{FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe}).
;                         subframe == any_result ==>
;                         (forall (any_result: a).
;                             FStar.PCM.op p x subframe == any_result ==>
;                             FStar.PCM.composable p frame (FStar.PCM.op p x subframe))))) /\
;               (forall (frame:
;                   a
;                     { FStar.PCM.composable p (FStar.PCM.op p x subframe) frame /\
;                       FStar.PCM.op p frame (FStar.PCM.op p x subframe) == v }).
;                   (* - Could not prove post-condition *)
;                   forall (p: Prims.pure_post Prims.unit).
;                     (forall (pure_result: Prims.unit). FStar.PCM.compatible p x v ==> p pure_result) ==>
;                     (FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe ==>
;                       p.p.composable x subframe) /\
;                     (forall (any_result:
;                         subframe:
;                         a{FStar.PCM.composable p x subframe /\ FStar.PCM.composable p y subframe}).
;                         subframe == any_result ==>
;                         (forall (pure_result: Prims.unit).
;                             p.p.op x subframe == p.p.op subframe x ==>
;                             p.p.composable subframe x /\ p.p.composable frame (p.p.op subframe x) /\
;                             (forall (any_result: a).
;                                 x == any_result ==>
;                                 (forall (pure_result: Prims.unit).
;                                     p.p.composable frame subframe /\
;                                     p.p.composable (p.p.op frame subframe) x /\
;                                     p.p.op frame (p.p.op subframe x) ==
;                                     p.p.op (p.p.op frame subframe) x ==>
;                                     p pure_result))))) /\
;               (forall (any_result:
;                   (
;                         frame:
;                           a
;                             { FStar.PCM.composable p (FStar.PCM.op p x subframe) frame /\
;                               FStar.PCM.op p frame (FStar.PCM.op p x subframe) == v }
;                       -> FStar.Pervasives.Lemma (ensures FStar.PCM.compatible p x v))).
;                   FStar.PCM.compatible p (FStar.PCM.op p x subframe) v /\
;                   (forall (pure_result: Prims.unit).
;                       FStar.PCM.compatible p x v ==>
;                       (forall (v_new: a).
;                           p.refine v_new /\ FStar.PCM.compatible p y v_new ==>
;                           (forall (frame: a{FStar.PCM.composable p x frame}).
;                               FStar.PCM.composable p y frame ==>
;                               FStar.PCM.op p x frame == v ==>
;                               FStar.PCM.composable p x frame ==> FStar.PCM.composable p y frame)) /\
;                       (p.refine v /\ FStar.PCM.compatible p (FStar.PCM.op p x subframe) v ==>
;                         p.refine v /\ FStar.PCM.compatible p x v) /\
;                       (forall (any_result:
;                           v: a{p.refine v /\ FStar.PCM.compatible p (FStar.PCM.op p x subframe) v}).
;                           v == any_result ==>
;                           (forall (any_result:
;                               v_new:
;                               a
;                                 { p.refine v_new /\ FStar.PCM.compatible p y v_new /\
;                                   (forall (frame: a{FStar.PCM.composable p x frame}).
;                                       {:pattern FStar.PCM.composable p x frame}
;                                       FStar.PCM.composable p y frame /\
;                                       (FStar.PCM.op p x frame == v ==>
;                                         FStar.PCM.op p y frame == v_new)) }).
;                               f v == any_result ==>
;                               (forall (frame: a).
;                                   (* - Subtyping check failed\n  - Expected type y: a{composable p x y}\n    got type subframe: a{composable p x subframe /\ composable p y subframe} *)
;                                   FStar.PCM.composable p x subframe /\
;                                   FStar.PCM.composable p y subframe ==>
;                                   FStar.PCM.composable p x subframe) /\
;                               (forall (frame:
;                                   a{FStar.PCM.composable p (FStar.PCM.op p x subframe) frame})
;                                   (_: Prims.squash Prims.l_True).
;                                   (* - Could not prove post-condition *)
;                                   (FStar.PCM.composable p x subframe /\
;                                     FStar.PCM.composable p y subframe ==>
;                                     FStar.PCM.composable p y subframe) /\
;                                   (FStar.PCM.composable p (FStar.PCM.op p y subframe) frame ==>
;                                     (FStar.PCM.composable p x subframe /\
;                                       FStar.PCM.composable p y subframe ==>
;                                       FStar.PCM.composable p x subframe) /\
;                                     (FStar.PCM.op p (FStar.PCM.op p x subframe) frame == v ==>
;                                       (FStar.PCM.composable p x subframe /\
;                                         FStar.PCM.composable p y subframe ==>
;                                         FStar.PCM.composable p y subframe) /\
;                                       (forall (any_result:
;                                           subframe:
;                                           a
;                                             { FStar.PCM.composable p x subframe /\
;                                               FStar.PCM.composable p y subframe }).
;                                           subframe == any_result ==>
;                                           (forall (any_result: a).
;                                               FStar.PCM.op p y subframe == any_result ==>
;                                               FStar.PCM.composable p
;                                                 (FStar.PCM.op p x subframe)
;                                                 frame ==>
;                                               FStar.PCM.composable p
;                                                 (FStar.PCM.op p y subframe)
;                                                 frame))))) /\
;                               (forall (frame: a).
;                                   (* - Subtyping check failed\n  - Expected type y: a{composable p x y}\n    got type subframe: a{composable p x subframe /\ composable p y subframe} *)
;                                   FStar.PCM.composable p x subframe /\
;                                   FStar.PCM.composable p y subframe ==>
;                                   FStar.PCM.composable p x subframe) /\
;                               (forall (frame:
;                                   a{FStar.PCM.composable p (FStar.PCM.op p x subframe) frame}).
;                                   (forall (_: Prims.squash Prims.l_True).
;                                       (* - Could not prove post-condition *)
;                                       (FStar.PCM.composable p x subframe /\
;                                         FStar.PCM.composable p y subframe ==>
;                                         FStar.PCM.composable p y subframe) /\
;                                       (FStar.PCM.composable p (FStar.PCM.op p y subframe) frame ==>
;                                         (FStar.PCM.composable p x subframe /\
;                                           FStar.PCM.composable p y subframe ==>
;                                           FStar.PCM.composable p x subframe) /\
;                                         (FStar.PCM.op p (FStar.PCM.op p x subframe) frame == v ==>
;                                           (FStar.PCM.composable p x subframe /\
;                                             FStar.PCM.composable p y subframe ==>
;                                             FStar.PCM.composable p y subframe) /\
;                                           (forall (any_result:
;                                               subframe:
;                                               a
;                                                 { FStar.PCM.composable p x subframe /\
;                                                   FStar.PCM.composable p y subframe }).
;                                               subframe == any_result ==>
;                                               (forall (any_result: a).
;                                                   FStar.PCM.op p y subframe == any_result ==>
;                                                   FStar.PCM.composable p
;                                                     (FStar.PCM.op p x subframe)
;                                                     frame ==>
;                                                   FStar.PCM.composable p
;                                                     (FStar.PCM.op p y subframe)
;                                                     frame))))) /\
;                                   (forall (p: Prims.pure_post Prims.unit).
;                                       (forall (pure_result: Prims.unit).
;                                           FStar.PCM.composable p (FStar.PCM.op p y subframe) frame /\
;                                           (FStar.PCM.op p (FStar.PCM.op p x subframe) frame == v ==>
;                                             FStar.PCM.op p (FStar.PCM.op p y subframe) frame ==
;                                             any_result) ==>
;                                           p pure_result) ==>
;                                       (FStar.PCM.composable p (FStar.PCM.op p x subframe) frame ==>
;                                         p.p.composable x subframe /\
;                                         p.p.composable (p.p.op x subframe) frame) /\
;                                       (forall (any_result:
;                                           frame:
;                                           a
;                                             { FStar.PCM.composable p
;                                                 (FStar.PCM.op p x subframe)
;                                                 frame }).
;                                           frame == any_result ==>
;                                           (forall (pure_result: Prims.unit).
;                                               p.p.composable subframe frame /\
;                                               p.p.composable x (p.p.op subframe frame) /\
;                                               p.p.op x (p.p.op subframe frame) ==
;                                               p.p.op (p.p.op x subframe) frame ==>
;                                               (FStar.PCM.composable p
;                                                   (FStar.PCM.op p x subframe)
;                                                   frame ==>
;                                                 FStar.PCM.composable p subframe frame) /\
;                                               (forall (any_result:
;                                                   frame:
;                                                   a
;                                                     { FStar.PCM.composable p
;                                                         (FStar.PCM.op p x subframe)
;                                                         frame }).
;                                                   frame == any_result ==>
;                                                   (forall (any_result: a).
;                                                       FStar.PCM.op p subframe frame == any_result ==>
;                                                       (forall (any_result: Prims.prop).
;                                                           FStar.PCM.composable p
;                                                             x
;                                                             (FStar.PCM.op p subframe frame) ==
;                                                           any_result ==>
;                                                           FStar.PCM.composable p
;                                                             x
;                                                             (FStar.PCM.op p subframe frame) /\
;                                                           (forall (pure_result: Prims.unit).
;                                                               FStar.PCM.composable p
;                                                                 x
;                                                                 (FStar.PCM.op p subframe frame) ==>
;                                                               (FStar.PCM.composable p
;                                                                   (FStar.PCM.op p x subframe)
;                                                                   frame ==>
;                                                                 FStar.PCM.composable p
;                                                                   subframe
;                                                                   frame) /\
;                                                               (forall (any_result:
;                                                                   frame:
;                                                                   a
;                                                                     { FStar.PCM.composable p
;                                                                         (FStar.PCM.op p x subframe)
;                                                                         frame }).
;                                                                   frame == any_result ==>
;                                                                   (forall (any_result: a).
;                                                                       FStar.PCM.op p subframe frame ==
;                                                                       any_result ==>
;                                                                       (forall (any_result:
;                                                                           Prims.prop).
;                                                                           FStar.PCM.composable p
;                                                                             y
;                                                                             (FStar.PCM.op p
;                                                                                 subframe
;                                                                                 frame) ==
;                                                                           any_result ==>
;                                                                           FStar.PCM.composable p
;                                                                             y
;                                                                             (FStar.PCM.op p
;                                                                                 subframe
;                                                                                 frame) /\
;                                                                           (forall (pure_result:
;                                                                               Prims.unit).
;                                                                               FStar.PCM.composable p
;                                                                                 y
;                                                                                 (FStar.PCM.op p
;                                                                                     subframe
;                                                                                     frame) ==>
;                                                                               (FStar.PCM.composable p
;                                                                                   (FStar.PCM.op p
;                                                                                       x
;                                                                                       subframe)
;                                                                                   frame ==>
;                                                                                 p.p.composable subframe
;                                                                                   frame /\
;                                                                                 p.p.composable y
;                                                                                   (p.p.op subframe
;                                                                                       frame)) /\
;                                                                               (forall (any_result:
;                                                                                   frame:
;                                                                                   a
;                                                                                     { FStar.PCM.composable
;                                                                                         p
;                                                                                         (FStar.PCM.op
;                                                                                             p
;                                                                                             x
;                                                                                             subframe
;                                                                                         )
;                                                                                         frame }).
;                                                                                   frame ==
;                                                                                   any_result ==>
;                                                                                   (forall (pure_result:
;                                                                                       Prims.unit).
;                                                                                       p.p.composable
;                                                                                         y
;                                                                                         subframe /\
;                                                                                       p.p.composable
;                                                                                         (p.p.op y
;                                                                                             subframe
;                                                                                         )
;                                                                                         frame /\
;                                                                                       p.p.op y
;                                                                                         (p.p.op subframe
;                                                                                             frame) ==
;                                                                                       p.p.op (p.p.op
;                                                                                             y
;                                                                                             subframe
;                                                                                         )
;                                                                                         frame ==>
;                                                                                       p pure_result)
;                                                                               ))))))))))))) /\
;                               (forall (any_result:
;                                   (
;                                         frame:
;                                           a
;                                             { FStar.PCM.composable p
;                                                 (FStar.PCM.op p x subframe)
;                                                 frame }
;                                       -> FStar.Pervasives.Lemma
;                                           (ensures
;                                             FStar.PCM.composable p (FStar.PCM.op p y subframe) frame /\
;                                             (FStar.PCM.op p (FStar.PCM.op p x subframe) frame == v ==>
;                                               FStar.PCM.op p (FStar.PCM.op p y subframe) frame ==
;                                               any_result))
;                                           [
;                                             SMTPat (FStar.PCM.composable p
;                                                   (FStar.PCM.op p y subframe)
;                                                   frame)
;                                           ])).
;                                   (forall (frame:
;                                       a{FStar.PCM.composable p (FStar.PCM.op p x subframe) frame}).
;                                       {:pattern
;                                       FStar.PCM.composable p (FStar.PCM.op p y subframe) frame}
;                                       FStar.PCM.composable p (FStar.PCM.op p y subframe) frame /\
;                                       (FStar.PCM.op p (FStar.PCM.op p x subframe) frame == v ==>
;                                         FStar.PCM.op p (FStar.PCM.op p y subframe) frame ==
;                                         any_result)) ==>
;                                   (FStar.PCM.composable p x subframe /\
;                                     FStar.PCM.composable p y subframe ==>
;                                     FStar.PCM.composable p x subframe) /\
;                                   (forall (any_result:
;                                       subframe:
;                                       a
;                                         { FStar.PCM.composable p x subframe /\
;                                           FStar.PCM.composable p y subframe }).
;                                       subframe == any_result ==>
;                                       (forall (any_result: a).
;                                           FStar.PCM.op p x subframe == any_result ==>
;                                           (FStar.PCM.composable p x subframe /\
;                                             FStar.PCM.composable p y subframe ==>
;                                             FStar.PCM.composable p y subframe) /\
;                                           (forall (any_result:
;                                               subframe:
;                                               a
;                                                 { FStar.PCM.composable p x subframe /\
;                                                   FStar.PCM.composable p y subframe }).
;                                               subframe == any_result ==>
;                                               (forall (any_result: a).
;                                                   FStar.PCM.op p y subframe == any_result ==>
;                                                   (forall (any_result: Prims.prop).
;                                                       FStar.PCM.compatible p
;                                                         (FStar.PCM.op p y subframe)
;                                                         any_result ==
;                                                       any_result ==>
;                                                       (forall (frame: a).
;                                                           (FStar.PCM.composable p x subframe /\
;                                                             FStar.PCM.composable p y subframe ==>
;                                                             FStar.PCM.composable p x subframe) /\
;                                                           (FStar.PCM.composable p
;                                                               (FStar.PCM.op p x subframe)
;                                                               frame ==>
;                                                             (FStar.PCM.composable p x subframe /\
;                                                               FStar.PCM.composable p y subframe ==>
;                                                               FStar.PCM.composable p x subframe) /\
;                                                             (forall (any_result:
;                                                                 subframe:
;                                                                 a
;                                                                   { FStar.PCM.composable p
;                                                                       x
;                                                                       subframe /\
;                                                                     FStar.PCM.composable p
;                                                                       y
;                                                                       subframe }).
;                                                                 subframe == any_result ==>
;                                                                 (forall (any_result: a).
;                                                                     FStar.PCM.op p x subframe ==
;                                                                     any_result ==>
;                                                                     FStar.PCM.composable p
;                                                                       frame
;                                                                       (FStar.PCM.op p x subframe))))
;                                                       ) /\
;                                                       (forall (frame:
;                                                           a
;                                                             { FStar.PCM.composable p
;                                                                 (FStar.PCM.op p x subframe)
;                                                                 frame /\
;                                                               FStar.PCM.op p
;                                                                 frame
;                                                                 (FStar.PCM.op p x subframe) ==
;                                                               v }).
;                                                           (* - Could not prove post-condition *)
;                                                           forall (p: Prims.pure_post Prims.unit).
;                                                             (forall (pure_result: Prims.unit).
;                                                                 FStar.PCM.compatible p
;                                                                   (FStar.PCM.op p y subframe)
;                                                                   any_result ==>
;                                                                 p pure_result) ==>
;                                                             (FStar.PCM.composable p
;                                                                 (FStar.PCM.op p x subframe)
;                                                                 frame /\
;                                                               FStar.PCM.op p
;                                                                 frame
;                                                                 (FStar.PCM.op p x subframe) ==
;                                                               v ==>
;                                                               FStar.PCM.composable p
;                                                                 (FStar.PCM.op p x subframe)
;                                                                 frame) /\
;                                                             (forall (any_result:
;                                                                 frame:
;                                                                 a
;                                                                   { FStar.PCM.composable p
;                                                                       (FStar.PCM.op p x subframe)
;                                                                       frame /\
;                                                                     FStar.PCM.op p
;                                                                       frame
;                                                                       (FStar.PCM.op p x subframe) ==
;                                                                     v }).
;                                                                 frame == any_result ==>
;                                                                 (forall (pure_result: Prims.unit).
;                                                                     FStar.PCM.composable p
;                                                                       (FStar.PCM.op p y subframe)
;                                                                       frame /\
;                                                                     (FStar.PCM.op p
;                                                                         (FStar.PCM.op p x subframe)
;                                                                         frame ==
;                                                                       v ==>
;                                                                       FStar.PCM.op p
;                                                                         (FStar.PCM.op p y subframe)
;                                                                         frame ==
;                                                                       any_result) ==>
;                                                                     (FStar.PCM.composable p
;                                                                         x
;                                                                         subframe /\
;                                                                       FStar.PCM.composable p
;                                                                         y
;                                                                         subframe ==>
;                                                                       FStar.PCM.composable p
;                                                                         x
;                                                                         subframe) /\
;                                                                     (forall (any_result:
;                                                                         subframe:
;                                                                         a
;                                                                           { FStar.PCM.composable p
;                                                                               x
;                                                                               subframe /\
;                                                                             FStar.PCM.composable p
;                                                                               y
;                                                                               subframe }).
;                                                                         subframe == any_result ==>
;                                                                         (forall (any_result: a).
;                                                                             FStar.PCM.op p
;                                                                               x
;                                                                               subframe ==
;                                                                             any_result ==>
;                                                                             p.p.composable frame
;                                                                               (FStar.PCM.op p
;                                                                                   x
;                                                                                   subframe) /\
;                                                                             (forall (return_val:
;                                                                                 y:
;                                                                                 a
;                                                                                   { p.p.composable frame
;                                                                                       y }).
;                                                                                 return_val ==
;                                                                                 FStar.PCM.op p
;                                                                                   x
;                                                                                   subframe ==>
;                                                                                 FStar.PCM.op p
;                                                                                   x
;                                                                                   subframe ==
;                                                                                 return_val ==>
;                                                                                 (forall (pure_result:
;                                                                                     Prims.unit).
;                                                                                     p.p.op frame
;                                                                                       (FStar.PCM.op p
;                                                                                           x
;                                                                                           subframe) ==
;                                                                                     p.p.op (FStar.PCM.op
;                                                                                           p
;                                                                                           x
;                                                                                           subframe)
;                                                                                       frame ==>
;                                                                                     (FStar.PCM.composable
;                                                                                         p
;                                                                                         x
;                                                                                         subframe /\
;                                                                                       FStar.PCM.composable
;                                                                                         p
;                                                                                         y
;                                                                                         subframe ==>
;                                                                                       FStar.PCM.composable
;                                                                                         p
;                                                                                         y
;                                                                                         subframe) /\
;                                                                                     (forall (any_result:
;                                                                                         subframe:
;                                                                                         a
;                                                                                           { FStar.PCM.composable
;                                                                                               p
;                                                                                               x
;                                                                                               subframe
;                                                                                              /\
;                                                                                             FStar.PCM.composable
;                                                                                               p
;                                                                                               y
;                                                                                               subframe
;                                                                                              }).
;                                                                                         subframe ==
;                                                                                         any_result ==>
;                                                                                         (forall (any_result:
;                                                                                             a).
;                                                                                             FStar.PCM.op
;                                                                                               p
;                                                                                               y
;                                                                                               subframe
;                                                                                              ==
;                                                                                             any_result ==>
;                                                                                             (FStar.PCM.composable
;                                                                                                 p
;                                                                                                 (FStar.PCM.op
;                                                                                                     p
;                                                                                                     x
;                                                                                                     subframe
;                                                                                                   )
;                                                                                                 frame
;                                                                                                /\
;                                                                                               FStar.PCM.op
;                                                                                                 p
;                                                                                                 frame
;                                                                                                 (FStar.PCM.op
;                                                                                                     p
;                                                                                                     x
;                                                                                                     subframe
;                                                                                                   ) ==
;                                                                                               v ==>
;                                                                                               p.p
;                                                                                                 .composable
;                                                                                                 (FStar.PCM.op
;                                                                                                     p
;                                                                                                     y
;                                                                                                     subframe
;                                                                                                   )
;                                                                                                 frame
;                                                                                               ) /\
;                                                                                             (forall (any_result:
;                                                                                                 frame:
;                                                                                                 a
;                                                                                                   { FStar.PCM.composable
;                                                                                                       p
;                                                                                                       (
;                                                                                                         FStar.PCM.op
;                                                                                                           p
;                                                                                                           x
;                                                                                                           subframe
; 
;                                                                                                       )
;                                                                                                       frame
;                                                                                                      /\
;                                                                                                     FStar.PCM.op
;                                                                                                       p
;                                                                                                       frame
;                                                                                                       (
;                                                                                                         FStar.PCM.op
;                                                                                                           p
;                                                                                                           x
;                                                                                                           subframe
; 
;                                                                                                       )
;                                                                                                      ==
;                                                                                                     v
;                                                                                                   })
;                                                                                               .
;                                                                                                 frame ==
;                                                                                                 any_result ==>
;                                                                                                 (forall
;                                                                                                     (pure_result:
;                                                                                                     Prims.unit)
;                                                                                                   .
;                                                                                                     p
;                                                                                                       .p
;                                                                                                       .op
;                                                                                                       (
;                                                                                                         FStar.PCM.op
;                                                                                                           p
;                                                                                                           y
;                                                                                                           subframe
; 
;                                                                                                       )
;                                                                                                       frame
;                                                                                                      ==
;                                                                                                     p
;                                                                                                       .p
;                                                                                                       .op
;                                                                                                       frame
;                                                                                                       (
;                                                                                                         FStar.PCM.op
;                                                                                                           p
;                                                                                                           y
;                                                                                                           subframe
; 
;                                                                                                       )
;                                                                                                      ==>
;                                                                                                     p
;                                                                                                       pure_result
; 
;                                                                                                 ))))
;                                                                                 ))))))) /\
;                                                       (forall (any_result:
;                                                           (
;                                                                 frame:
;                                                                   a
;                                                                     { FStar.PCM.composable p
;                                                                         (FStar.PCM.op p x subframe)
;                                                                         frame /\
;                                                                       FStar.PCM.op p
;                                                                         frame
;                                                                         (FStar.PCM.op p x subframe) ==
;                                                                       v }
;                                                               -> FStar.Pervasives.Lemma
;                                                                 (ensures
;                                                                   FStar.PCM.compatible p
;                                                                     (FStar.PCM.op p y subframe)
;                                                                     any_result))).
;                                                           FStar.PCM.compatible p
;                                                             (FStar.PCM.op p x subframe)
;                                                             v /\
;                                                           (forall (pure_result: Prims.unit).
;                                                               FStar.PCM.compatible p
;                                                                 (FStar.PCM.op p y subframe)
;                                                                 any_result ==>
;                                                               p.refine any_result /\
;                                                               FStar.PCM.compatible p y any_result /\
;                                                               (forall (frame:
;                                                                   a{FStar.PCM.composable p x frame})
;                                                                 .
;                                                                   {:pattern
;                                                                   FStar.PCM.composable p x frame}
;                                                                   FStar.PCM.composable p y frame /\
;                                                                   (FStar.PCM.op p x frame == v ==>
;                                                                     FStar.PCM.op p y frame ==
;                                                                     any_result)) ==>
;                                                               p.refine any_result /\
;                                                               FStar.PCM.compatible p
;                                                                 (FStar.PCM.op p y subframe)
;                                                                 any_result /\
;                                                               (forall (frame:
;                                                                   a
;                                                                     { FStar.PCM.composable p
;                                                                         (FStar.PCM.op p x subframe)
;                                                                         frame }).
;                                                                   {:pattern
; 
;                                                                     FStar.PCM.composable p
;                                                                       (FStar.PCM.op p x subframe)
;                                                                       frame}
;                                                                   FStar.PCM.composable p
;                                                                     (FStar.PCM.op p y subframe)
;                                                                     frame /\
;                                                                   (FStar.PCM.op p
;                                                                       (FStar.PCM.op p x subframe)
;                                                                       frame ==
;                                                                     v ==>
;                                                                     FStar.PCM.op p
;                                                                       (FStar.PCM.op p y subframe)
;                                                                       frame ==
;                                                                     any_result)))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let frame_preserving_subframe’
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
       (HasType @x2 @x0)
       (HasType @x3 @x0)
       (HasType @x4 (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef a @x0 @x1 @x2 @x3))
       (HasType @x5 (FStar.PCM.frame_preserving_upd a @x0 @x1 @x2 @x3)))
      ;; def=FStar.PCM.fst(213,4-231,5); use=FStar.PCM.fst(213,4-231,5)
      (and
       (implies
        ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(213,4-231,5)
        (and
         ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(213,4-231,5)
         (Valid
          ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(213,4-231,5)
          (FStar.PCM.composable a @x0 @x1 @x2 @x4))
         ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(213,4-231,5)
         (Valid
          ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(213,4-231,5)
          (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
        ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(212,35-212,43)
        (or
         label_1
         ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(213,4-231,5)
         (Valid
          ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(213,4-231,5)
          (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
       ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(213,4-231,5)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef a @x0 @x1 @x2 @x3))
           ;; def=FStar.PCM.fst(85,39-210,11); use=FStar.PCM.fst(213,4-231,5)
           (= @x4 @x6))
          ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(213,4-231,5)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 @x0)
              ;; def=FStar.PCM.fst(153,51-212,44); use=FStar.PCM.fst(213,4-231,5)
              (= (FStar.PCM.op a @x0 @x1 @x2 @x4) @x7)
              ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(213,4-231,5)
              (Valid
               ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(213,4-231,5)
               (FStar.PCM.composable a @x0 @x1 @x2 @x4))
              ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(213,4-231,5)
              (Valid
               ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(213,4-231,5)
               (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
             ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(212,53-212,61)
             (or
              label_2
              ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(213,4-231,5)
              (Valid
               ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(213,4-231,5)
               (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
            :qid @query.2)))
         :qid @query.1))
       ;; def=FStar.PCM.fst(214,4-231,5); use=FStar.PCM.fst(214,4-231,5)
       (forall ((@x6 Term))
        (! (implies
          (and
           (HasType @x6 @x0)
           ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(214,4-231,5)
           (Valid
            ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(214,4-231,5)
            (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1) @x6))
           ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(214,4-231,5)
           (Valid
            ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(214,4-231,5)
            (FStar.PCM.composable a @x0 @x1 @x2 @x4))
           ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(214,4-231,5)
           (Valid
            ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(214,4-231,5)
            (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
          ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(212,35-212,43)
          (or
           label_3
           ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(214,4-231,5)
           (Valid
            ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(214,4-231,5)
            (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
         :qid @query.3))
       ;; def=FStar.PCM.fst(213,4-231,5); use=FStar.PCM.fst(213,4-231,5)
       (forall ((@x6 Term))
        (! (implies
          (HasType @x6 (Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8 a @x0 @x1 @x2 @x4))
          ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(214,4-231,5)
          (and
           (implies
            ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(214,30-214,38)
            (and
             ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(214,30-214,38)
             (Valid
              ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(214,30-214,38)
              (FStar.PCM.composable a @x0 @x1 @x2 @x4))
             ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(214,30-214,38)
             (Valid
              ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(214,30-214,38)
              (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
            ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(214,30-214,38)
            (or
             label_4
             ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(214,30-214,38)
             (Valid
              ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(214,30-214,38)
              (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
           (forall ((@x7 Term))
            (! (implies
              (and
               (HasType @x7 (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef a @x0 @x1 @x2 @x3))
               ;; def=FStar.PCM.fst(85,39-210,11); use=FStar.PCM.fst(214,4-231,5)
               (= @x4 @x7))
              ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
              (forall ((@x8 Term))
               (! (implies
                 (and
                  (HasType @x8 @x0)
                  ;; def=FStar.PCM.fst(117,30-214,39); use=FStar.PCM.fst(214,4-231,5)
                  (= (FStar.PCM.op a @x0 @x1 @x2 @x4) @x8))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(214,4-231,5)
                 (and
                  ;; def=FStar.PCM.fst(215,6-216,30); use=FStar.PCM.fst(215,6-216,30)
                  (forall ((@x9 Term))
                   (! (implies
                     (HasType @x9 @x0)
                     ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(215,6-216,30)
                     (and
                      (implies
                       ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(215,6-216,30)
                       (and
                        ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(215,6-216,30)
                        (Valid
                         ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(215,6-216,30)
                         (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                        ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(215,6-216,30)
                        (Valid
                         ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(215,6-216,30)
                         (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(214,30-214,38)
                       (or
                        label_5
                        ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(215,6-216,30)
                        (Valid
                         ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(215,6-216,30)
                         (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
                      (implies
                       ;; def=FStar.PCM.fst(119,20-119,42); use=FStar.PCM.fst(215,6-216,30)
                       (Valid
                        ;; def=FStar.PCM.fst(119,20-119,42); use=FStar.PCM.fst(215,6-216,30)
                        (FStar.PCM.composable a @x0 @x1 (FStar.PCM.op a @x0 @x1 @x2 @x4) @x9))
                       ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(215,6-216,30)
                       (and
                        (implies
                         ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(215,6-216,30)
                         (and
                          ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(215,6-216,30)
                          (Valid
                           ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(215,6-216,30)
                           (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                          ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(215,6-216,30)
                          (Valid
                           ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(215,6-216,30)
                           (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                         ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(214,30-214,38)
                         (or
                          label_6
                          ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(215,6-216,30)
                          (Valid
                           ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(215,6-216,30)
                           (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(215,6-216,30)
                        (forall ((@x10 Term))
                         (! (implies
                           (and
                            (HasType
                             @x10
                             (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef a @x0 @x1 @x2 @x3))
                            ;; def=FStar.PCM.fst(85,39-210,11); use=FStar.PCM.fst(215,6-216,30)
                            (= @x4 @x10))
                           ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(215,6-216,30)
                           (forall ((@x11 Term))
                            (! (implies
                              (and
                               (HasType @x11 @x0)
                               ;; def=FStar.PCM.fst(85,38-214,39); use=FStar.PCM.fst(215,6-216,30)
                               (= (FStar.PCM.op a @x0 @x1 @x2 @x4) @x11))
                              ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(214,4-214,19)
                              (or
                               label_7
                               ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(215,6-216,30)
                               (Valid
                                ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(215,6-216,30)
                                (FStar.PCM.composable a @x0 @x1 @x9 (FStar.PCM.op a @x0 @x1 @x2 @x4)))))
                             :qid @query.9)))
                          :qid @query.8))))))
                    :qid @query.7))
                  ;; def=FStar.PCM.fst(214,4-231,5); use=FStar.PCM.fst(214,4-231,5)
                  (forall ((@x9 Term))
                   (! (implies
                     (HasType @x9 (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e a @x0 @x1 @x2 @x4 @x6))
                     ;; def=Prims.fst(373,4-373,44); use=FStar.PCM.fst(214,4-231,5)
                     (forall ((@x10 Term))
                      (! (implies
                        (and
                         (HasType @x10 (Prims.pure_post U_zero Prims.unit))
                         ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(215,6-216,30)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (or label_8 (HasType @x11 Prims.unit))
                             ;; def=FStar.PCM.fst(214,42-214,60); use=FStar.PCM.fst(215,6-216,30)
                             (or
                              label_9
                              ;; def=FStar.PCM.fst(214,42-214,60); use=FStar.PCM.fst(215,6-216,30)
                              (Valid
                               ;; def=FStar.PCM.fst(214,42-214,60); use=FStar.PCM.fst(215,6-216,30)
                               (FStar.PCM.compatible a @x0 @x1 @x2 @x6))))
                            ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(215,6-216,30)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(215,6-216,30)
                             (ApplyTT @x10 @x11)))
                           :pattern
                            (;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(215,6-216,30)
                             (Valid
                              ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(215,6-216,30)
                              (ApplyTT @x10 @x11)))
                           :qid @query.12)))
                        ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(215,6-216,30)
                        (and
                         (implies
                          ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(215,15-215,23)
                          (and
                           ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(215,15-215,23)
                           (Valid
                            ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(215,15-215,23)
                            (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                           ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(215,15-215,23)
                           (Valid
                            ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(215,15-215,23)
                            (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                          ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(215,15-215,23)
                          (or
                           label_10
                           ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(215,15-215,23)
                           (Valid
                            ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(215,15-215,23)
                            (ApplyTT
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok a) @x0)
                               (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                              @x2)
                             @x4))))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(215,6-216,30)
                         (forall ((@x11 Term))
                          (! (implies
                            (and
                             (HasType
                              @x11
                              (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef a @x0 @x1 @x2 @x3))
                             ;; def=FStar.PCM.fst(37,2-210,11); use=FStar.PCM.fst(215,6-216,30)
                             (= @x4 @x11))
                            ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(215,6-216,30)
                            (forall ((@x12 Term))
                             (! (implies
                               (and
                                (HasType @x12 Prims.unit)
                                ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(215,6-216,30)
                                (=
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                   @x2)
                                  @x4)
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                   @x4)
                                  @x2)))
                               ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(215,6-216,30)
                               (and
                                ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(216,29-216,30)
                                (or
                                 label_11
                                 ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(216,29-216,30)
                                 (Valid
                                  ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(216,29-216,30)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok a) @x0)
                                     (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                    @x4)
                                   @x2)))
                                ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(216,29-216,30)
                                (or
                                 label_12
                                 ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(216,29-216,30)
                                 (Valid
                                  ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(216,29-216,30)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT (FStar.PCM.__proj__Mkpcm___item__composable@tok a) @x0)
                                     (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                    @x9)
                                   (ApplyTT
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                     @x4)
                                    @x2))))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(215,6-216,30)
                                (forall ((@x13 Term))
                                 (! (implies
                                   (and
                                    (HasType @x13 @x0)
                                    ;; def=FStar.PCM.fst(44,2-209,56); use=FStar.PCM.fst(215,6-216,30)
                                    (= @x2 @x13))
                                   ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(215,6-216,30)
                                   (forall ((@x14 Term))
                                    (! (implies
                                      (and
                                       (HasType @x14 Prims.unit)
                                       ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(215,6-216,30)
                                       (Valid
                                        ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(215,6-216,30)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                            @x0)
                                           (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                          @x9)
                                         @x4))
                                       ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(215,6-216,30)
                                       (Valid
                                        ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(215,6-216,30)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                            @x0)
                                           (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                             (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                            @x9)
                                           @x4))
                                         @x2))
                                       ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.PCM.fst(215,6-216,30)
                                       (=
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                           (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                          @x9)
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                            (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                           @x4)
                                          @x2))
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                           (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT (FStar.PCM.__proj__Mkpcm___item__op@tok a) @x0)
                                             (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                            @x9)
                                           @x4))
                                         @x2)))
                                      ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(215,6-216,30)
                                      (Valid
                                       ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(215,6-216,30)
                                       (ApplyTT @x10 @x14)))
                                     :qid @query.16)))
                                  :qid @query.15))))
                              :qid @query.14)))
                           :qid @query.13))))
                       :qid @query.11)))
                    :qid @query.10))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
                  (forall ((@x9 Term))
                   (! (implies
                     (HasType @x9 (Tm_arrow_6975a40164303e90d0813e8de0c90b88 a @x0 @x1 @x2 @x4 @x6))
                     ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(214,4-214,19)
                     (and
                      ;; def=FStar.PCM.fst(122,22-122,42); use=FStar.PCM.fst(214,4-214,19)
                      (or
                       label_13
                       ;; def=FStar.PCM.fst(122,22-122,42); use=FStar.PCM.fst(214,4-214,19)
                       (Valid
                        ;; def=FStar.PCM.fst(122,22-122,42); use=FStar.PCM.fst(214,4-214,19)
                        (FStar.PCM.compatible a @x0 @x1 (FStar.PCM.op a @x0 @x1 @x2 @x4) @x6)))
                      ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(214,4-214,19)
                      (forall ((@x10 Term))
                       (! (implies
                         (and
                          (HasType @x10 Prims.unit)
                          ;; def=FStar.PCM.fst(214,42-214,60); use=FStar.PCM.fst(214,4-214,19)
                          (Valid
                           ;; def=FStar.PCM.fst(214,42-214,60); use=FStar.PCM.fst(214,4-214,19)
                           (FStar.PCM.compatible a @x0 @x1 @x2 @x6)))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(214,4-231,5)
                         (and
                          ;; def=FStar.PCM.fst(216,32-231,5); use=FStar.PCM.fst(216,32-231,5)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType @x11 @x0)
                              ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(216,32-231,5)
                              (Valid
                               ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(216,32-231,5)
                               (ApplyTT
                                (ApplyTT
                                 (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0)
                                 @x1)
                                @x11))
                              ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(216,32-231,5)
                              (Valid
                               ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(216,32-231,5)
                               (FStar.PCM.compatible a @x0 @x1 @x3 @x11)))
                             ;; def=FStar.PCM.fst(159,4-163,53); use=FStar.PCM.fst(216,32-231,5)
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x12
                                  (Tm_refine_e4bacacd37ffee86dbfec609a586dee4 a @x0 @x1 @x2))
                                 ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(216,32-231,5)
                                 (Valid
                                  ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(216,32-231,5)
                                  (FStar.PCM.composable a @x0 @x1 @x3 @x12))
                                 ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(216,32-231,5)
                                 (= (FStar.PCM.op a @x0 @x1 @x2 @x12) @x6)
                                 ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(216,32-231,5)
                                 (Valid
                                  ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(216,32-231,5)
                                  (FStar.PCM.composable a @x0 @x1 @x2 @x12)))
                                ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(163,37-163,42)
                                (or
                                 label_14
                                 ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(216,32-231,5)
                                 (Valid
                                  ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(216,32-231,5)
                                  (FStar.PCM.composable a @x0 @x1 @x3 @x12))))
                               :qid @query.20)))
                            :qid @query.19))
                          (implies
                           ;; def=FStar.PCM.fst(155,4-156,20); use=FStar.PCM.fst(217,14-217,15)
                           (and
                            ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(217,14-217,15)
                            (Valid
                             ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(217,14-217,15)
                             (ApplyTT
                              (ApplyTT
                               (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0)
                               @x1)
                              @x6))
                            ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(217,14-217,15)
                            (Valid
                             ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(217,14-217,15)
                             (FStar.PCM.compatible a @x0 @x1 (FStar.PCM.op a @x0 @x1 @x2 @x4) @x6)))
                           ;; def=FStar.PCM.fst(155,4-156,20); use=FStar.PCM.fst(217,14-217,15)
                           (and
                            ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(217,14-217,15)
                            (or
                             label_15
                             ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(217,14-217,15)
                             (Valid
                              ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(217,14-217,15)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0)
                                @x1)
                               @x6)))
                            ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(217,14-217,15)
                            (or
                             label_16
                             ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(217,14-217,15)
                             (Valid
                              ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(217,14-217,15)
                              (FStar.PCM.compatible a @x0 @x1 @x2 @x6)))))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
                          (forall ((@x11 Term))
                           (! (implies
                             (and
                              (HasType
                               @x11
                               (Tm_refine_eb45bc79080bbd9b407d8bf757a70ce8 a @x0 @x1 @x2 @x4))
                              ;; def=FStar.PCM.fst(154,2-213,9); use=FStar.PCM.fst(214,4-231,5)
                              (= @x6 @x11))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
                             (forall ((@x12 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x12
                                  (Tm_refine_bda0467d3cd9f0c6146626736bff2d1a a @x0 @x1 @x3 @x2 @x6))
                                 ;; def=FStar.PCM.fst(217,8-217,15); use=FStar.PCM.fst(217,8-217,15)
                                 (= (ApplyTT @x5 @x6) @x12))
                                ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(214,4-231,5)
                                (and
                                 ;; def=FStar.PCM.fst(218,12-221,60); use=FStar.PCM.fst(218,12-221,60)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType @x13 @x0)
                                     ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(218,43-218,51)
                                     (Valid
                                      ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(218,43-218,51)
                                      (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                     ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(218,43-218,51)
                                     (Valid
                                      ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(218,43-218,51)
                                      (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                    ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(218,43-218,51)
                                    (or
                                     label_17
                                     ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(218,43-218,51)
                                     (Valid
                                      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(218,43-218,51)
                                      (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
                                   :qid @query.23))
                                 ;; def=FStar.PCM.fst(217,18-231,5); use=FStar.PCM.fst(217,18-231,5)
                                 (forall ((@x13 Term) (@x14 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x13
                                      (Tm_refine_5466e19687a346414b1204cecd5121c3 a @x0 @x1 @x2 @x4))
                                     (HasType @x14 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(219,13-220,86)
                                    (and
                                     (implies
                                      ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(219,34-219,42)
                                      (and
                                       ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(219,34-219,42)
                                       (Valid
                                        ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(219,34-219,42)
                                        (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                       ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(219,34-219,42)
                                       (Valid
                                        ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(219,34-219,42)
                                        (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(219,34-219,42)
                                      (or
                                       label_18
                                       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(219,34-219,42)
                                       (Valid
                                        ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(219,34-219,42)
                                        (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
                                     (implies
                                      ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(219,13-219,49)
                                      (Valid
                                       ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(219,13-219,49)
                                       (FStar.PCM.composable
                                        a
                                        @x0
                                        @x1
                                        (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                        @x13))
                                      ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(220,13-220,86)
                                      (and
                                       (implies
                                        ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(220,27-220,35)
                                        (and
                                         ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(220,27-220,35)
                                         (Valid
                                          ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(220,27-220,35)
                                          (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                         ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(220,27-220,35)
                                         (Valid
                                          ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(220,27-220,35)
                                          (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                        ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,27-220,35)
                                        (or
                                         label_19
                                         ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,27-220,35)
                                         (Valid
                                          ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,27-220,35)
                                          (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
                                       (implies
                                        ;; def=FStar.PCM.fst(220,14-220,47); use=FStar.PCM.fst(220,14-220,47)
                                        (=
                                         (FStar.PCM.op
                                          a
                                          @x0
                                          @x1
                                          (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                          @x13)
                                         @x6)
                                        ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(220,13-220,86)
                                        (and
                                         (implies
                                          ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(220,65-220,73)
                                          (and
                                           ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(220,65-220,73)
                                           (Valid
                                            ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(220,65-220,73)
                                            (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                           ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(220,65-220,73)
                                           (Valid
                                            ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(220,65-220,73)
                                            (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                          ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,65-220,73)
                                          (or
                                           label_20
                                           ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,65-220,73)
                                           (Valid
                                            ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,65-220,73)
                                            (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(220,13-220,86)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x15
                                              (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef
                                               a
                                               @x0
                                               @x1
                                               @x2
                                               @x3))
                                             ;; def=FStar.PCM.fst(85,39-210,11); use=FStar.PCM.fst(220,13-220,86)
                                             (= @x4 @x15))
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(220,13-220,86)
                                            (forall ((@x16 Term))
                                             (! (implies
                                               (and
                                                (HasType @x16 @x0)
                                                ;; def=FStar.PCM.fst(85,33-220,74); use=FStar.PCM.fst(220,13-220,86)
                                                (= (FStar.PCM.op a @x0 @x1 @x3 @x4) @x16)
                                                ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(220,75-220,80)
                                                (Valid
                                                 ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(220,75-220,80)
                                                 (FStar.PCM.composable
                                                  a
                                                  @x0
                                                  @x1
                                                  (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                  @x13)))
                                               ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,75-220,80)
                                               (or
                                                label_21
                                                ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,75-220,80)
                                                (Valid
                                                 ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,75-220,80)
                                                 (FStar.PCM.composable
                                                  a
                                                  @x0
                                                  @x1
                                                  (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                                  @x13))))
                                              :qid @query.26)))
                                           :qid @query.25))))))))
                                   :qid @query.24))
                                 ;; def=FStar.PCM.fst(222,6-225,30); use=FStar.PCM.fst(222,6-225,30)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType @x13 @x0)
                                     ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(222,6-225,30)
                                     (Valid
                                      ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(222,6-225,30)
                                      (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                     ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(222,6-225,30)
                                     (Valid
                                      ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(222,6-225,30)
                                      (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                    ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(218,43-218,51)
                                    (or
                                     label_22
                                     ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(222,6-225,30)
                                     (Valid
                                      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(222,6-225,30)
                                      (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
                                   :qid @query.27))
                                 ;; def=FStar.PCM.fst(214,4-231,5); use=FStar.PCM.fst(214,4-231,5)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (HasType
                                     @x13
                                     (Tm_refine_5466e19687a346414b1204cecd5121c3 a @x0 @x1 @x2 @x4))
                                    ;; def=Prims.fst(373,4-373,44); use=FStar.PCM.fst(214,4-231,5)
                                    (and
                                     ;; def=FStar.PCM.fst(222,6-225,30); use=FStar.PCM.fst(222,6-225,30)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (HasType @x14 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9)
                                        ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(222,6-225,30)
                                        (and
                                         (implies
                                          ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(222,6-225,30)
                                          (and
                                           ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(222,6-225,30)
                                           (Valid
                                            ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(222,6-225,30)
                                            (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                           ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(222,6-225,30)
                                           (Valid
                                            ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(222,6-225,30)
                                            (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                          ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(219,34-219,42)
                                          (or
                                           label_23
                                           ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(222,6-225,30)
                                           (Valid
                                            ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(222,6-225,30)
                                            (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
                                         (implies
                                          ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(222,6-225,30)
                                          (Valid
                                           ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(222,6-225,30)
                                           (FStar.PCM.composable
                                            a
                                            @x0
                                            @x1
                                            (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                            @x13))
                                          ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(222,6-225,30)
                                          (and
                                           (implies
                                            ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(222,6-225,30)
                                            (and
                                             ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(222,6-225,30)
                                             (Valid
                                              ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(222,6-225,30)
                                              (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                             ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(222,6-225,30)
                                             (Valid
                                              ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(222,6-225,30)
                                              (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                            ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,27-220,35)
                                            (or
                                             label_24
                                             ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(222,6-225,30)
                                             (Valid
                                              ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(222,6-225,30)
                                              (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
                                           (implies
                                            ;; def=FStar.PCM.fst(220,14-220,47); use=FStar.PCM.fst(222,6-225,30)
                                            (=
                                             (FStar.PCM.op
                                              a
                                              @x0
                                              @x1
                                              (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                              @x13)
                                             @x6)
                                            ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(222,6-225,30)
                                            (and
                                             (implies
                                              ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(222,6-225,30)
                                              (and
                                               ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(222,6-225,30)
                                               (Valid
                                                ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(222,6-225,30)
                                                (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                               ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(222,6-225,30)
                                               (Valid
                                                ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(222,6-225,30)
                                                (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                              ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,65-220,73)
                                              (or
                                               label_25
                                               ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(222,6-225,30)
                                               (Valid
                                                ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(222,6-225,30)
                                                (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
                                             ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(222,6-225,30)
                                             (forall ((@x15 Term))
                                              (! (implies
                                                (and
                                                 (HasType
                                                  @x15
                                                  (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef
                                                   a
                                                   @x0
                                                   @x1
                                                   @x2
                                                   @x3))
                                                 ;; def=FStar.PCM.fst(85,39-210,11); use=FStar.PCM.fst(222,6-225,30)
                                                 (= @x4 @x15))
                                                ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(222,6-225,30)
                                                (forall ((@x16 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType @x16 @x0)
                                                    ;; def=FStar.PCM.fst(85,33-220,74); use=FStar.PCM.fst(222,6-225,30)
                                                    (= (FStar.PCM.op a @x0 @x1 @x3 @x4) @x16)
                                                    ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(222,6-225,30)
                                                    (Valid
                                                     ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(222,6-225,30)
                                                     (FStar.PCM.composable
                                                      a
                                                      @x0
                                                      @x1
                                                      (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                      @x13)))
                                                   ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(220,75-220,80)
                                                   (or
                                                    label_26
                                                    ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(222,6-225,30)
                                                    (Valid
                                                     ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(222,6-225,30)
                                                     (FStar.PCM.composable
                                                      a
                                                      @x0
                                                      @x1
                                                      (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                                      @x13))))
                                                  :qid @query.31)))
                                               :qid @query.30))))))))
                                       :qid @query.29))
                                     ;; def=Prims.fst(373,4-373,44); use=FStar.PCM.fst(214,4-231,5)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (and
                                         (HasType @x14 (Prims.pure_post U_zero Prims.unit))
                                         ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(222,6-225,30)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (and
                                             (or label_27 (HasType @x15 Prims.unit))
                                             ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(222,6-225,30)
                                             (or
                                              label_28
                                              ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(222,6-225,30)
                                              (Valid
                                               ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(222,6-225,30)
                                               (FStar.PCM.composable
                                                a
                                                @x0
                                                @x1
                                                (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                                @x13)))
                                             (implies
                                              ;; def=FStar.PCM.fst(220,14-220,47); use=FStar.PCM.fst(222,6-225,30)
                                              (=
                                               (FStar.PCM.op
                                                a
                                                @x0
                                                @x1
                                                (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                @x13)
                                               @x6)
                                              ;; def=FStar.PCM.fst(220,52-220,85); use=FStar.PCM.fst(222,6-225,30)
                                              (or
                                               label_29
                                               ;; def=FStar.PCM.fst(220,52-220,85); use=FStar.PCM.fst(222,6-225,30)
                                               (=
                                                (FStar.PCM.op
                                                 a
                                                 @x0
                                                 @x1
                                                 (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                                 @x13)
                                                @x12))))
                                            ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(222,6-225,30)
                                            (Valid
                                             ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(222,6-225,30)
                                             (ApplyTT @x14 @x15)))
                                           :pattern
                                            (;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(222,6-225,30)
                                             (Valid
                                              ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(222,6-225,30)
                                              (ApplyTT @x14 @x15)))
                                           :qid @query.33)))
                                        ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(222,6-225,30)
                                        (and
                                         (implies
                                          ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(222,27-222,32)
                                          (Valid
                                           ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(222,27-222,32)
                                           (FStar.PCM.composable
                                            a
                                            @x0
                                            @x1
                                            (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                            @x13))
                                          ;; def=FStar.PCM.fst(54,7-55,32); use=FStar.PCM.fst(222,27-222,32)
                                          (and
                                           ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(222,27-222,32)
                                           (or
                                            label_30
                                            ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(222,27-222,32)
                                            (Valid
                                             ;; def=FStar.PCM.fst(54,7-54,23); use=FStar.PCM.fst(222,27-222,32)
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                                 @x0)
                                                (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                               @x2)
                                              @x4)))
                                           ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(222,27-222,32)
                                           (or
                                            label_31
                                            ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(222,27-222,32)
                                            (Valid
                                             ;; def=FStar.PCM.fst(55,7-55,32); use=FStar.PCM.fst(222,27-222,32)
                                             (ApplyTT
                                              (ApplyTT
                                               (ApplyTT
                                                (ApplyTT
                                                 (FStar.PCM.__proj__Mkpcm___item__composable@tok a)
                                                 @x0)
                                                (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                               (ApplyTT
                                                (ApplyTT
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                   @x0)
                                                  (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                 @x2)
                                                @x4))
                                              @x13)))))
                                         ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(222,6-225,30)
                                         (forall ((@x15 Term))
                                          (! (implies
                                            (and
                                             (HasType
                                              @x15
                                              (Tm_refine_5466e19687a346414b1204cecd5121c3
                                               a
                                               @x0
                                               @x1
                                               @x2
                                               @x4))
                                             ;; def=FStar.PCM.fst(54,2-218,18); use=FStar.PCM.fst(222,6-225,30)
                                             (= @x13 @x15))
                                            ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(222,6-225,30)
                                            (forall ((@x16 Term))
                                             (! (implies
                                               (and
                                                (HasType @x16 Prims.unit)
                                                ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(222,6-225,30)
                                                (Valid
                                                 ;; def=FStar.PCM.fst(57,7-57,23); use=FStar.PCM.fst(222,6-225,30)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                      a)
                                                     @x0)
                                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                   @x4)
                                                  @x13))
                                                ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(222,6-225,30)
                                                (Valid
                                                 ;; def=FStar.PCM.fst(58,7-58,32); use=FStar.PCM.fst(222,6-225,30)
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                      a)
                                                     @x0)
                                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                   @x2)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                      @x0)
                                                     (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                    @x4)
                                                   @x13)))
                                                ;; def=FStar.PCM.fst(59,7-59,45); use=FStar.PCM.fst(222,6-225,30)
                                                (=
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                     @x0)
                                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                   @x2)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                      @x0)
                                                     (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                    @x4)
                                                   @x13))
                                                 (ApplyTT
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                     @x0)
                                                    (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (FStar.PCM.__proj__Mkpcm___item__op@tok a)
                                                       @x0)
                                                      (FStar.PCM.__proj__Mkpcm__item__p a @x0 @x1))
                                                     @x2)
                                                    @x4))
                                                  @x13)))
                                               ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(222,6-225,30)
                                               (and
                                                (implies
                                                 ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(223,44-223,49)
                                                 (Valid
                                                  ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(223,44-223,49)
                                                  (FStar.PCM.composable
                                                   a
                                                   @x0
                                                   @x1
                                                   (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                   @x13))
                                                 ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(223,44-223,49)
                                                 (or
                                                  label_32
                                                  ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(223,44-223,49)
                                                  (Valid
                                                   ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(223,44-223,49)
                                                   (FStar.PCM.composable a @x0 @x1 @x4 @x13))))
                                                ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(222,6-225,30)
                                                (forall ((@x17 Term))
                                                 (! (implies
                                                   (and
                                                    (HasType
                                                     @x17
                                                     (Tm_refine_5466e19687a346414b1204cecd5121c3
                                                      a
                                                      @x0
                                                      @x1
                                                      @x2
                                                      @x4))
                                                    ;; def=FStar.PCM.fst(85,39-218,18); use=FStar.PCM.fst(222,6-225,30)
                                                    (= @x13 @x17))
                                                   ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(222,6-225,30)
                                                   (forall ((@x18 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x18 @x0)
                                                       ;; def=FStar.PCM.fst(82,43-223,50); use=FStar.PCM.fst(222,6-225,30)
                                                       (= (FStar.PCM.op a @x0 @x1 @x4 @x13) @x18))
                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(222,6-225,30)
                                                      (forall ((@x19 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType @x19 Prims.prop)
                                                          ;; def=Prims.fst(620,13-620,14); use=FStar.PCM.fst(222,6-225,30)
                                                          (=
                                                           (FStar.PCM.composable
                                                            a
                                                            @x0
                                                            @x1
                                                            @x2
                                                            (FStar.PCM.op a @x0 @x1 @x4 @x13))
                                                           @x19))
                                                         ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(223,6-223,12)
                                                         (and
                                                          ;; def=FStar.PCM.fst(223,13-223,51); use=FStar.PCM.fst(223,6-223,12)
                                                          (or
                                                           label_33
                                                           ;; def=FStar.PCM.fst(223,13-223,51); use=FStar.PCM.fst(223,6-223,12)
                                                           (Valid
                                                            ;; def=FStar.PCM.fst(223,13-223,51); use=FStar.PCM.fst(223,6-223,12)
                                                            (FStar.PCM.composable
                                                             a
                                                             @x0
                                                             @x1
                                                             @x2
                                                             (FStar.PCM.op a @x0 @x1 @x4 @x13))))
                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(223,6-223,12)
                                                          (forall ((@x20 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x20 Prims.unit)
                                                              ;; def=FStar.PCM.fst(223,13-223,51); use=FStar.PCM.fst(223,6-223,12)
                                                              (Valid
                                                               ;; def=FStar.PCM.fst(223,13-223,51); use=FStar.PCM.fst(223,6-223,12)
                                                               (FStar.PCM.composable
                                                                a
                                                                @x0
                                                                @x1
                                                                @x2
                                                                (FStar.PCM.op a @x0 @x1 @x4 @x13))))
                                                             ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(222,6-225,30)
                                                             (and
                                                              (implies
                                                               ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(224,44-224,49)
                                                               (Valid
                                                                ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(224,44-224,49)
                                                                (FStar.PCM.composable
                                                                 a
                                                                 @x0
                                                                 @x1
                                                                 (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                                 @x13))
                                                               ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(224,44-224,49)
                                                               (or
                                                                label_34
                                                                ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(224,44-224,49)
                                                                (Valid
                                                                 ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(224,44-224,49)
                                                                 (FStar.PCM.composable
                                                                  a
                                                                  @x0
                                                                  @x1
                                                                  @x4
                                                                  @x13))))
                                                              ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(222,6-225,30)
                                                              (forall ((@x21 Term))
                                                               (! (implies
                                                                 (and
                                                                  (HasType
                                                                   @x21
                                                                   (Tm_refine_5466e19687a346414b1204cecd5121c3
                                                                    a
                                                                    @x0
                                                                    @x1
                                                                    @x2
                                                                    @x4))
                                                                  ;; def=FStar.PCM.fst(85,39-218,18); use=FStar.PCM.fst(222,6-225,30)
                                                                  (= @x13 @x21))
                                                                 ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(222,6-225,30)
                                                                 (forall ((@x22 Term))
                                                                  (! (implies
                                                                    (and
                                                                     (HasType @x22 @x0)
                                                                     ;; def=FStar.PCM.fst(82,43-224,50); use=FStar.PCM.fst(222,6-225,30)
                                                                     (=
                                                                      (FStar.PCM.op
                                                                       a
                                                                       @x0
                                                                       @x1
                                                                       @x4
                                                                       @x13)
                                                                      @x22))
                                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(222,6-225,30)
                                                                    (forall ((@x23 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType @x23 Prims.prop)
                                                                        ;; def=Prims.fst(620,13-620,14); use=FStar.PCM.fst(222,6-225,30)
                                                                        (=
                                                                         (FStar.PCM.composable
                                                                          a
                                                                          @x0
                                                                          @x1
                                                                          @x3
                                                                          (FStar.PCM.op
                                                                           a
                                                                           @x0
                                                                           @x1
                                                                           @x4
                                                                           @x13))
                                                                         @x23))
                                                                       ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(224,6-224,12)
                                                                       (and
                                                                        ;; def=FStar.PCM.fst(224,13-224,51); use=FStar.PCM.fst(224,6-224,12)
                                                                        (or
                                                                         label_35
                                                                         ;; def=FStar.PCM.fst(224,13-224,51); use=FStar.PCM.fst(224,6-224,12)
                                                                         (Valid
                                                                          ;; def=FStar.PCM.fst(224,13-224,51); use=FStar.PCM.fst(224,6-224,12)
                                                                          (FStar.PCM.composable
                                                                           a
                                                                           @x0
                                                                           @x1
                                                                           @x3
                                                                           (FStar.PCM.op
                                                                            a
                                                                            @x0
                                                                            @x1
                                                                            @x4
                                                                            @x13))))
                                                                        ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(224,6-224,12)
                                                                        (forall ((@x24 Term))
                                                                         (! (implies
                                                                           (and
                                                                            (HasType @x24 Prims.unit)
                                                                            ;; def=FStar.PCM.fst(224,13-224,51); use=FStar.PCM.fst(224,6-224,12)
                                                                            (Valid
                                                                             ;; def=FStar.PCM.fst(224,13-224,51); use=FStar.PCM.fst(224,6-224,12)
                                                                             (FStar.PCM.composable
                                                                              a
                                                                              @x0
                                                                              @x1
                                                                              @x3
                                                                              (FStar.PCM.op
                                                                               a
                                                                               @x0
                                                                               @x1
                                                                               @x4
                                                                               @x13))))
                                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(222,6-225,30)
                                                                           (and
                                                                            (implies
                                                                             ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(225,25-225,30)
                                                                             (Valid
                                                                              ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(225,25-225,30)
                                                                              (FStar.PCM.composable
                                                                               a
                                                                               @x0
                                                                               @x1
                                                                               (FStar.PCM.op
                                                                                a
                                                                                @x0
                                                                                @x1
                                                                                @x2
                                                                                @x4)
                                                                               @x13))
                                                                             ;; def=FStar.PCM.fst(44,6-44,51); use=FStar.PCM.fst(225,25-225,30)
                                                                             (and
                                                                              ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(225,25-225,30)
                                                                              (or
                                                                               label_36
                                                                               ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(225,25-225,30)
                                                                               (Valid
                                                                                ;; def=FStar.PCM.fst(44,6-44,22); use=FStar.PCM.fst(225,25-225,30)
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   (ApplyTT
                                                                                    (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                                     a)
                                                                                    @x0)
                                                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                                                    a
                                                                                    @x0
                                                                                    @x1))
                                                                                  @x4)
                                                                                 @x13)))
                                                                              ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(225,25-225,30)
                                                                              (or
                                                                               label_37
                                                                               ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(225,25-225,30)
                                                                               (Valid
                                                                                ;; def=FStar.PCM.fst(44,26-44,51); use=FStar.PCM.fst(225,25-225,30)
                                                                                (ApplyTT
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   (ApplyTT
                                                                                    (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                                     a)
                                                                                    @x0)
                                                                                   (FStar.PCM.__proj__Mkpcm__item__p
                                                                                    a
                                                                                    @x0
                                                                                    @x1))
                                                                                  @x3)
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   (ApplyTT
                                                                                    (ApplyTT
                                                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                                      a)
                                                                                     @x0)
                                                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                                                     a
                                                                                     @x0
                                                                                     @x1))
                                                                                   @x4)
                                                                                  @x13))))))
                                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(222,6-225,30)
                                                                            (forall ((@x25 Term))
                                                                             (! (implies
                                                                               (and
                                                                                (HasType
                                                                                 @x25
                                                                                 (Tm_refine_5466e19687a346414b1204cecd5121c3
                                                                                  a
                                                                                  @x0
                                                                                  @x1
                                                                                  @x2
                                                                                  @x4))
                                                                                ;; def=FStar.PCM.fst(44,2-218,18); use=FStar.PCM.fst(222,6-225,30)
                                                                                (= @x13 @x25))
                                                                               ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(222,6-225,30)
                                                                               (forall ((@x26 Term))
                                                                                (! (implies
                                                                                  (and
                                                                                   (HasType
                                                                                    @x26
                                                                                    Prims.unit)
                                                                                   ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(222,6-225,30)
                                                                                   (Valid
                                                                                    ;; def=FStar.PCM.fst(45,9-45,25); use=FStar.PCM.fst(222,6-225,30)
                                                                                    (ApplyTT
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                                         a)
                                                                                        @x0)
                                                                                       (FStar.PCM.__proj__Mkpcm__item__p
                                                                                        a
                                                                                        @x0
                                                                                        @x1))
                                                                                      @x3)
                                                                                     @x4))
                                                                                   ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(222,6-225,30)
                                                                                   (Valid
                                                                                    ;; def=FStar.PCM.fst(46,9-46,34); use=FStar.PCM.fst(222,6-225,30)
                                                                                    (ApplyTT
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                                         a)
                                                                                        @x0)
                                                                                       (FStar.PCM.__proj__Mkpcm__item__p
                                                                                        a
                                                                                        @x0
                                                                                        @x1))
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (ApplyTT
                                                                                         (ApplyTT
                                                                                          (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                                           a)
                                                                                          @x0)
                                                                                         (FStar.PCM.__proj__Mkpcm__item__p
                                                                                          a
                                                                                          @x0
                                                                                          @x1))
                                                                                        @x3)
                                                                                       @x4))
                                                                                     @x13))
                                                                                   ;; def=FStar.PCM.fst(47,9-47,47); use=FStar.PCM.fst(222,6-225,30)
                                                                                   (=
                                                                                    (ApplyTT
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                                         a)
                                                                                        @x0)
                                                                                       (FStar.PCM.__proj__Mkpcm__item__p
                                                                                        a
                                                                                        @x0
                                                                                        @x1))
                                                                                      @x3)
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (ApplyTT
                                                                                         (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                                          a)
                                                                                         @x0)
                                                                                        (FStar.PCM.__proj__Mkpcm__item__p
                                                                                         a
                                                                                         @x0
                                                                                         @x1))
                                                                                       @x4)
                                                                                      @x13))
                                                                                    (ApplyTT
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                                         a)
                                                                                        @x0)
                                                                                       (FStar.PCM.__proj__Mkpcm__item__p
                                                                                        a
                                                                                        @x0
                                                                                        @x1))
                                                                                      (ApplyTT
                                                                                       (ApplyTT
                                                                                        (ApplyTT
                                                                                         (ApplyTT
                                                                                          (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                                           a)
                                                                                          @x0)
                                                                                         (FStar.PCM.__proj__Mkpcm__item__p
                                                                                          a
                                                                                          @x0
                                                                                          @x1))
                                                                                        @x3)
                                                                                       @x4))
                                                                                     @x13)))
                                                                                  ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(222,6-225,30)
                                                                                  (Valid
                                                                                   ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(222,6-225,30)
                                                                                   (ApplyTT
                                                                                    @x14
                                                                                    @x26)))
                                                                                 :qid @query.45)))
                                                                              :qid @query.44))))
                                                                          :qid @query.43))))
                                                                      :qid @query.42)))
                                                                   :qid @query.41)))
                                                                :qid @query.40))))
                                                            :qid @query.39))))
                                                        :qid @query.38)))
                                                     :qid @query.37)))
                                                  :qid @query.36))))
                                              :qid @query.35)))
                                           :qid @query.34))))
                                       :qid @query.32))))
                                   :qid @query.28))
                                 ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
                                 (forall ((@x13 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x13
                                      (Tm_arrow_a956aae72843f2d6cf13534788e969ce
                                       a
                                       @x0
                                       @x1
                                       @x2
                                       @x4
                                       @x3
                                       @x6
                                       @x12))
                                     ;; def=FStar.PCM.fst(214,4-231,5); use=FStar.PCM.fst(214,4-231,5)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (HasType
                                         @x14
                                         (Tm_refine_5466e19687a346414b1204cecd5121c3
                                          a
                                          @x0
                                          @x1
                                          @x2
                                          @x4))
                                        ;; def=FStar.PCM.fst(219,12-220,87); use=FStar.PCM.fst(219,12-220,87)
                                        (and
                                         ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(219,13-219,49)
                                         (Valid
                                          ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(219,13-219,49)
                                          (FStar.PCM.composable
                                           a
                                           @x0
                                           @x1
                                           (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                           @x14))
                                         ;; def=FStar.PCM.fst(220,13-220,86); use=FStar.PCM.fst(220,13-220,86)
                                         (implies
                                          ;; def=FStar.PCM.fst(220,14-220,47); use=FStar.PCM.fst(220,14-220,47)
                                          (=
                                           (FStar.PCM.op
                                            a
                                            @x0
                                            @x1
                                            (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                            @x14)
                                           @x6)
                                          ;; def=FStar.PCM.fst(220,52-220,85); use=FStar.PCM.fst(220,52-220,85)
                                          (=
                                           (FStar.PCM.op
                                            a
                                            @x0
                                            @x1
                                            (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                            @x14)
                                           @x12))))
                                       :pattern
                                        ((FStar.PCM.composable
                                          a
                                          @x0
                                          @x1
                                          (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                          @x14))
                                       :qid @query.47)))
                                    ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(214,4-231,5)
                                    (and
                                     (implies
                                      ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(227,30-227,38)
                                      (and
                                       ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(227,30-227,38)
                                       (Valid
                                        ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(227,30-227,38)
                                        (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                       ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(227,30-227,38)
                                       (Valid
                                        ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(227,30-227,38)
                                        (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(227,30-227,38)
                                      (or
                                       label_38
                                       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(227,30-227,38)
                                       (Valid
                                        ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(227,30-227,38)
                                        (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
                                     ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
                                     (forall ((@x14 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x14
                                          (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef
                                           a
                                           @x0
                                           @x1
                                           @x2
                                           @x3))
                                         ;; def=FStar.PCM.fst(85,39-210,11); use=FStar.PCM.fst(214,4-231,5)
                                         (= @x4 @x14))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
                                        (forall ((@x15 Term))
                                         (! (implies
                                           (and
                                            (HasType @x15 @x0)
                                            ;; def=FStar.PCM.fst(117,30-227,39); use=FStar.PCM.fst(214,4-231,5)
                                            (= (FStar.PCM.op a @x0 @x1 @x2 @x4) @x15))
                                           ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(214,4-231,5)
                                           (and
                                            (implies
                                             ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(227,64-227,72)
                                             (and
                                              ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(227,64-227,72)
                                              (Valid
                                               ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(227,64-227,72)
                                               (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                              ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(227,64-227,72)
                                              (Valid
                                               ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(227,64-227,72)
                                               (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                             ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(227,64-227,72)
                                             (or
                                              label_39
                                              ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(227,64-227,72)
                                              (Valid
                                               ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(227,64-227,72)
                                               (FStar.PCM.composable a @x0 @x1 @x3 @x4))))
                                            ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
                                            (forall ((@x16 Term))
                                             (! (implies
                                               (and
                                                (HasType
                                                 @x16
                                                 (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef
                                                  a
                                                  @x0
                                                  @x1
                                                  @x2
                                                  @x3))
                                                ;; def=FStar.PCM.fst(85,39-210,11); use=FStar.PCM.fst(214,4-231,5)
                                                (= @x4 @x16))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
                                               (forall ((@x17 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x17 @x0)
                                                   ;; def=FStar.PCM.fst(91,43-227,73); use=FStar.PCM.fst(214,4-231,5)
                                                   (= (FStar.PCM.op a @x0 @x1 @x3 @x4) @x17))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
                                                  (forall ((@x18 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType @x18 Prims.prop)
                                                      ;; def=FStar.PCM.fst(118,3-227,76); use=FStar.PCM.fst(214,4-231,5)
                                                      (=
                                                       (FStar.PCM.compatible
                                                        a
                                                        @x0
                                                        @x1
                                                        (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                                        @x12)
                                                       @x18))
                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(214,4-231,5)
                                                     (and
                                                      ;; def=FStar.PCM.fst(228,6-230,36); use=FStar.PCM.fst(228,6-230,36)
                                                      (forall ((@x19 Term))
                                                       (! (implies
                                                         (HasType @x19 @x0)
                                                         ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(228,6-230,36)
                                                         (and
                                                          (implies
                                                           ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(228,6-230,36)
                                                           (and
                                                            ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(228,6-230,36)
                                                            (Valid
                                                             ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(228,6-230,36)
                                                             (FStar.PCM.composable a @x0 @x1 @x2 @x4))
                                                            ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(228,6-230,36)
                                                            (Valid
                                                             ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(228,6-230,36)
                                                             (FStar.PCM.composable a @x0 @x1 @x3 @x4)))
                                                           ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(227,30-227,38)
                                                           (or
                                                            label_40
                                                            ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(228,6-230,36)
                                                            (Valid
                                                             ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(228,6-230,36)
                                                             (FStar.PCM.composable a @x0 @x1 @x2 @x4))))
                                                          (implies
                                                           ;; def=FStar.PCM.fst(119,20-119,42); use=FStar.PCM.fst(228,6-230,36)
                                                           (Valid
                                                            ;; def=FStar.PCM.fst(119,20-119,42); use=FStar.PCM.fst(228,6-230,36)
                                                            (FStar.PCM.composable
                                                             a
                                                             @x0
                                                             @x1
                                                             (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                             @x19))
                                                           ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(228,6-230,36)
                                                           (and
                                                            (implies
                                                             ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(228,6-230,36)
                                                             (and
                                                              ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(228,6-230,36)
                                                              (Valid
                                                               ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(228,6-230,36)
                                                               (FStar.PCM.composable
                                                                a
                                                                @x0
                                                                @x1
                                                                @x2
                                                                @x4))
                                                              ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(228,6-230,36)
                                                              (Valid
                                                               ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(228,6-230,36)
                                                               (FStar.PCM.composable
                                                                a
                                                                @x0
                                                                @x1
                                                                @x3
                                                                @x4)))
                                                             ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(227,30-227,38)
                                                             (or
                                                              label_41
                                                              ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(228,6-230,36)
                                                              (Valid
                                                               ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(228,6-230,36)
                                                               (FStar.PCM.composable
                                                                a
                                                                @x0
                                                                @x1
                                                                @x2
                                                                @x4))))
                                                            ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(228,6-230,36)
                                                            (forall ((@x20 Term))
                                                             (! (implies
                                                               (and
                                                                (HasType
                                                                 @x20
                                                                 (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef
                                                                  a
                                                                  @x0
                                                                  @x1
                                                                  @x2
                                                                  @x3))
                                                                ;; def=FStar.PCM.fst(85,39-210,11); use=FStar.PCM.fst(228,6-230,36)
                                                                (= @x4 @x20))
                                                               ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(228,6-230,36)
                                                               (forall ((@x21 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x21 @x0)
                                                                   ;; def=FStar.PCM.fst(85,38-227,39); use=FStar.PCM.fst(228,6-230,36)
                                                                   (=
                                                                    (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                                    @x21))
                                                                  ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(227,4-227,19)
                                                                  (or
                                                                   label_42
                                                                   ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(228,6-230,36)
                                                                   (Valid
                                                                    ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(228,6-230,36)
                                                                    (FStar.PCM.composable
                                                                     a
                                                                     @x0
                                                                     @x1
                                                                     @x19
                                                                     (FStar.PCM.op a @x0 @x1 @x2 @x4)))))
                                                                 :qid @query.55)))
                                                              :qid @query.54))))))
                                                        :qid @query.53))
                                                      ;; def=FStar.PCM.fst(214,4-231,5); use=FStar.PCM.fst(214,4-231,5)
                                                      (forall ((@x19 Term))
                                                       (! (implies
                                                         (HasType
                                                          @x19
                                                          (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e
                                                           a
                                                           @x0
                                                           @x1
                                                           @x2
                                                           @x4
                                                           @x6))
                                                         ;; def=Prims.fst(373,4-373,44); use=FStar.PCM.fst(214,4-231,5)
                                                         (forall ((@x20 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x20
                                                              (Prims.pure_post U_zero Prims.unit))
                                                             ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(228,6-230,36)
                                                             (forall ((@x21 Term))
                                                              (! (implies
                                                                (and
                                                                 (or
                                                                  label_43
                                                                  (HasType @x21 Prims.unit))
                                                                 ;; def=FStar.PCM.fst(227,42-227,76); use=FStar.PCM.fst(228,6-230,36)
                                                                 (or
                                                                  label_44
                                                                  ;; def=FStar.PCM.fst(227,42-227,76); use=FStar.PCM.fst(228,6-230,36)
                                                                  (Valid
                                                                   ;; def=FStar.PCM.fst(227,42-227,76); use=FStar.PCM.fst(228,6-230,36)
                                                                   (FStar.PCM.compatible
                                                                    a
                                                                    @x0
                                                                    @x1
                                                                    (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                                                    @x12))))
                                                                ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(228,6-230,36)
                                                                (Valid
                                                                 ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(228,6-230,36)
                                                                 (ApplyTT @x20 @x21)))
                                                               :pattern
                                                                (;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(228,6-230,36)
                                                                 (Valid
                                                                  ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(228,6-230,36)
                                                                  (ApplyTT @x20 @x21)))
                                                               :qid @query.58)))
                                                            ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(228,6-230,36)
                                                            (and
                                                             (implies
                                                              ;; def=FStar.PCM.fst(119,20-119,65); use=FStar.PCM.fst(228,10-228,15)
                                                              (and
                                                               ;; def=FStar.PCM.fst(119,20-119,42); use=FStar.PCM.fst(228,10-228,15)
                                                               (Valid
                                                                ;; def=FStar.PCM.fst(119,20-119,42); use=FStar.PCM.fst(228,10-228,15)
                                                                (FStar.PCM.composable
                                                                 a
                                                                 @x0
                                                                 @x1
                                                                 (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                                 @x19))
                                                               ;; def=FStar.PCM.fst(119,46-119,65); use=FStar.PCM.fst(228,10-228,15)
                                                               (=
                                                                (FStar.PCM.op
                                                                 a
                                                                 @x0
                                                                 @x1
                                                                 @x19
                                                                 (FStar.PCM.op a @x0 @x1 @x2 @x4))
                                                                @x6))
                                                              ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(228,10-228,15)
                                                              (or
                                                               label_45
                                                               ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(228,10-228,15)
                                                               (Valid
                                                                ;; def=FStar.PCM.fst(218,22-218,58); use=FStar.PCM.fst(228,10-228,15)
                                                                (FStar.PCM.composable
                                                                 a
                                                                 @x0
                                                                 @x1
                                                                 (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                                 @x19))))
                                                             ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(228,6-230,36)
                                                             (forall ((@x21 Term))
                                                              (! (implies
                                                                (and
                                                                 (HasType
                                                                  @x21
                                                                  (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e
                                                                   a
                                                                   @x0
                                                                   @x1
                                                                   @x2
                                                                   @x4
                                                                   @x6))
                                                                 ;; def=FStar.PCM.fst(218,13-227,87); use=FStar.PCM.fst(228,6-230,36)
                                                                 (= @x19 @x21))
                                                                ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(228,6-228,9)
                                                                (forall ((@x22 Term))
                                                                 (! (implies
                                                                   (and
                                                                    (HasType @x22 Prims.unit)
                                                                    ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(228,6-228,9)
                                                                    (Valid
                                                                     ;; def=FStar.PCM.fst(219,13-219,49); use=FStar.PCM.fst(228,6-228,9)
                                                                     (FStar.PCM.composable
                                                                      a
                                                                      @x0
                                                                      @x1
                                                                      (FStar.PCM.op
                                                                       a
                                                                       @x0
                                                                       @x1
                                                                       @x3
                                                                       @x4)
                                                                      @x19))
                                                                    ;; def=FStar.PCM.fst(220,13-220,86); use=FStar.PCM.fst(228,6-228,9)
                                                                    (implies
                                                                     ;; def=FStar.PCM.fst(220,14-220,47); use=FStar.PCM.fst(228,6-228,9)
                                                                     (=
                                                                      (FStar.PCM.op
                                                                       a
                                                                       @x0
                                                                       @x1
                                                                       (FStar.PCM.op
                                                                        a
                                                                        @x0
                                                                        @x1
                                                                        @x2
                                                                        @x4)
                                                                       @x19)
                                                                      @x6)
                                                                     ;; def=FStar.PCM.fst(220,52-220,85); use=FStar.PCM.fst(228,6-228,9)
                                                                     (=
                                                                      (FStar.PCM.op
                                                                       a
                                                                       @x0
                                                                       @x1
                                                                       (FStar.PCM.op
                                                                        a
                                                                        @x0
                                                                        @x1
                                                                        @x3
                                                                        @x4)
                                                                       @x19)
                                                                      @x12)))
                                                                   ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(228,6-230,36)
                                                                   (and
                                                                    (implies
                                                                     ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(229,27-229,35)
                                                                     (and
                                                                      ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(229,27-229,35)
                                                                      (Valid
                                                                       ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(229,27-229,35)
                                                                       (FStar.PCM.composable
                                                                        a
                                                                        @x0
                                                                        @x1
                                                                        @x2
                                                                        @x4))
                                                                      ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(229,27-229,35)
                                                                      (Valid
                                                                       ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(229,27-229,35)
                                                                       (FStar.PCM.composable
                                                                        a
                                                                        @x0
                                                                        @x1
                                                                        @x3
                                                                        @x4)))
                                                                     ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(229,27-229,35)
                                                                     (or
                                                                      label_46
                                                                      ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(229,27-229,35)
                                                                      (Valid
                                                                       ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(229,27-229,35)
                                                                       (FStar.PCM.composable
                                                                        a
                                                                        @x0
                                                                        @x1
                                                                        @x2
                                                                        @x4))))
                                                                    ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(228,6-230,36)
                                                                    (forall ((@x23 Term))
                                                                     (! (implies
                                                                       (and
                                                                        (HasType
                                                                         @x23
                                                                         (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef
                                                                          a
                                                                          @x0
                                                                          @x1
                                                                          @x2
                                                                          @x3))
                                                                        ;; def=FStar.PCM.fst(85,39-210,11); use=FStar.PCM.fst(228,6-230,36)
                                                                        (= @x4 @x23))
                                                                       ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(228,6-230,36)
                                                                       (forall ((@x24 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x24 @x0)
                                                                           ;; def=FStar.PCM.fst(37,2-229,36); use=FStar.PCM.fst(228,6-230,36)
                                                                           (=
                                                                            (FStar.PCM.op
                                                                             a
                                                                             @x0
                                                                             @x1
                                                                             @x2
                                                                             @x4)
                                                                            @x24))
                                                                          ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(228,6-230,36)
                                                                          (and
                                                                           ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(229,19-229,36)
                                                                           (or
                                                                            label_47
                                                                            ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(229,19-229,36)
                                                                            (Valid
                                                                             ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(229,19-229,36)
                                                                             (ApplyTT
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                                  a)
                                                                                 @x0)
                                                                                (FStar.PCM.__proj__Mkpcm__item__p
                                                                                 a
                                                                                 @x0
                                                                                 @x1))
                                                                               @x19)
                                                                              (FStar.PCM.op
                                                                               a
                                                                               @x0
                                                                               @x1
                                                                               @x2
                                                                               @x4))))
                                                                           ;; def=Prims.fst(322,2-322,58); use=FStar.PCM.fst(228,6-230,36)
                                                                           (forall ((@x25 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x25
                                                                                (Tm_refine_f794d1f3ca41bd587df960093b896a31
                                                                                 a
                                                                                 @x0
                                                                                 @x1
                                                                                 @x19))
                                                                               ;; def=Prims.fst(322,26-322,41); use=FStar.PCM.fst(228,6-230,36)
                                                                               (=
                                                                                @x25
                                                                                (FStar.PCM.op
                                                                                 a
                                                                                 @x0
                                                                                 @x1
                                                                                 @x2
                                                                                 @x4))
                                                                               ;; def=FStar.PCM.fst(37,2-229,36); use=FStar.PCM.fst(228,6-230,36)
                                                                               (=
                                                                                (FStar.PCM.op
                                                                                 a
                                                                                 @x0
                                                                                 @x1
                                                                                 @x2
                                                                                 @x4)
                                                                                @x25))
                                                                              ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(228,6-230,36)
                                                                              (forall ((@x26 Term))
                                                                               (! (implies
                                                                                 (and
                                                                                  (HasType
                                                                                   @x26
                                                                                   Prims.unit)
                                                                                  ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(228,6-230,36)
                                                                                  (=
                                                                                   (ApplyTT
                                                                                    (ApplyTT
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                                        a)
                                                                                       @x0)
                                                                                      (FStar.PCM.__proj__Mkpcm__item__p
                                                                                       a
                                                                                       @x0
                                                                                       @x1))
                                                                                     @x19)
                                                                                    (FStar.PCM.op
                                                                                     a
                                                                                     @x0
                                                                                     @x1
                                                                                     @x2
                                                                                     @x4))
                                                                                   (ApplyTT
                                                                                    (ApplyTT
                                                                                     (ApplyTT
                                                                                      (ApplyTT
                                                                                       (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                                        a)
                                                                                       @x0)
                                                                                      (FStar.PCM.__proj__Mkpcm__item__p
                                                                                       a
                                                                                       @x0
                                                                                       @x1))
                                                                                     (FStar.PCM.op
                                                                                      a
                                                                                      @x0
                                                                                      @x1
                                                                                      @x2
                                                                                      @x4))
                                                                                    @x19)))
                                                                                 ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(228,6-230,36)
                                                                                 (and
                                                                                  (implies
                                                                                   ;; def=FStar.PCM.fst(210,14-210,64); use=FStar.PCM.fst(230,21-230,29)
                                                                                   (and
                                                                                    ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(230,21-230,29)
                                                                                    (Valid
                                                                                     ;; def=FStar.PCM.fst(210,14-210,37); use=FStar.PCM.fst(230,21-230,29)
                                                                                     (FStar.PCM.composable
                                                                                      a
                                                                                      @x0
                                                                                      @x1
                                                                                      @x2
                                                                                      @x4))
                                                                                    ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(230,21-230,29)
                                                                                    (Valid
                                                                                     ;; def=FStar.PCM.fst(210,41-210,64); use=FStar.PCM.fst(230,21-230,29)
                                                                                     (FStar.PCM.composable
                                                                                      a
                                                                                      @x0
                                                                                      @x1
                                                                                      @x3
                                                                                      @x4)))
                                                                                   ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(230,21-230,29)
                                                                                   (or
                                                                                    label_48
                                                                                    ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(230,21-230,29)
                                                                                    (Valid
                                                                                     ;; def=FStar.PCM.fst(85,43-85,59); use=FStar.PCM.fst(230,21-230,29)
                                                                                     (FStar.PCM.composable
                                                                                      a
                                                                                      @x0
                                                                                      @x1
                                                                                      @x3
                                                                                      @x4))))
                                                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(228,6-230,36)
                                                                                  (forall
                                                                                    ((@x27 Term))
                                                                                   (! (implies
                                                                                     (and
                                                                                      (HasType
                                                                                       @x27
                                                                                       (Tm_refine_1fb1e3e8061501aa6bc961882746e6ef
                                                                                        a
                                                                                        @x0
                                                                                        @x1
                                                                                        @x2
                                                                                        @x3))
                                                                                      ;; def=FStar.PCM.fst(85,39-210,11); use=FStar.PCM.fst(228,6-230,36)
                                                                                      (= @x4 @x27))
                                                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(228,6-230,36)
                                                                                     (forall
                                                                                       ((@x28 Term))
                                                                                      (! (implies
                                                                                        (and
                                                                                         (HasType
                                                                                          @x28
                                                                                          @x0)
                                                                                         ;; def=FStar.PCM.fst(36,2-230,30); use=FStar.PCM.fst(228,6-230,36)
                                                                                         (=
                                                                                          (FStar.PCM.op
                                                                                           a
                                                                                           @x0
                                                                                           @x1
                                                                                           @x3
                                                                                           @x4)
                                                                                          @x28))
                                                                                        ;; def=Prims.fst(427,77-427,89); use=FStar.PCM.fst(228,6-230,36)
                                                                                        (and
                                                                                         (implies
                                                                                          ;; def=FStar.PCM.fst(119,20-119,65); use=FStar.PCM.fst(230,31-230,36)
                                                                                          (and
                                                                                           ;; def=FStar.PCM.fst(119,20-119,42); use=FStar.PCM.fst(230,31-230,36)
                                                                                           (Valid
                                                                                            ;; def=FStar.PCM.fst(119,20-119,42); use=FStar.PCM.fst(230,31-230,36)
                                                                                            (FStar.PCM.composable
                                                                                             a
                                                                                             @x0
                                                                                             @x1
                                                                                             (FStar.PCM.op
                                                                                              a
                                                                                              @x0
                                                                                              @x1
                                                                                              @x2
                                                                                              @x4)
                                                                                             @x19))
                                                                                           ;; def=FStar.PCM.fst(119,46-119,65); use=FStar.PCM.fst(230,31-230,36)
                                                                                           (=
                                                                                            (FStar.PCM.op
                                                                                             a
                                                                                             @x0
                                                                                             @x1
                                                                                             @x19
                                                                                             (FStar.PCM.op
                                                                                              a
                                                                                              @x0
                                                                                              @x1
                                                                                              @x2
                                                                                              @x4))
                                                                                            @x6))
                                                                                          ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(230,31-230,36)
                                                                                          (or
                                                                                           label_49
                                                                                           ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(230,31-230,36)
                                                                                           (Valid
                                                                                            ;; def=FStar.PCM.fst(37,6-37,22); use=FStar.PCM.fst(230,31-230,36)
                                                                                            (ApplyTT
                                                                                             (ApplyTT
                                                                                              (ApplyTT
                                                                                               (ApplyTT
                                                                                                (FStar.PCM.__proj__Mkpcm___item__composable@tok
                                                                                                 a)
                                                                                                @x0)
                                                                                               (FStar.PCM.__proj__Mkpcm__item__p
                                                                                                a
                                                                                                @x0
                                                                                                @x1))
                                                                                              (FStar.PCM.op
                                                                                               a
                                                                                               @x0
                                                                                               @x1
                                                                                               @x3
                                                                                               @x4))
                                                                                             @x19))))
                                                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(228,6-230,36)
                                                                                         (forall
                                                                                           ((@x29
                                                                                             Term))
                                                                                          (! (implies
                                                                                            (and
                                                                                             (HasType
                                                                                              @x29
                                                                                              (Tm_refine_545d6efeb2e1bc57b1c2dd86cfed083e
                                                                                               a
                                                                                               @x0
                                                                                               @x1
                                                                                               @x2
                                                                                               @x4
                                                                                               @x6))
                                                                                             ;; def=FStar.PCM.fst(37,2-227,87); use=FStar.PCM.fst(228,6-230,36)
                                                                                             (=
                                                                                              @x19
                                                                                              @x29))
                                                                                            ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(228,6-230,36)
                                                                                            (forall
                                                                                              ((@x30
                                                                                                Term))
                                                                                             (! (implies
                                                                                               (and
                                                                                                (HasType
                                                                                                 @x30
                                                                                                 Prims.unit)
                                                                                                ;; def=FStar.PCM.fst(38,10-38,32); use=FStar.PCM.fst(228,6-230,36)
                                                                                                (=
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   (ApplyTT
                                                                                                    (ApplyTT
                                                                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                                                      a)
                                                                                                     @x0)
                                                                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                                                                     a
                                                                                                     @x0
                                                                                                     @x1))
                                                                                                   (FStar.PCM.op
                                                                                                    a
                                                                                                    @x0
                                                                                                    @x1
                                                                                                    @x3
                                                                                                    @x4))
                                                                                                  @x19)
                                                                                                 (ApplyTT
                                                                                                  (ApplyTT
                                                                                                   (ApplyTT
                                                                                                    (ApplyTT
                                                                                                     (FStar.PCM.__proj__Mkpcm___item__op@tok
                                                                                                      a)
                                                                                                     @x0)
                                                                                                    (FStar.PCM.__proj__Mkpcm__item__p
                                                                                                     a
                                                                                                     @x0
                                                                                                     @x1))
                                                                                                   @x19)
                                                                                                  (FStar.PCM.op
                                                                                                   a
                                                                                                   @x0
                                                                                                   @x1
                                                                                                   @x3
                                                                                                   @x4))))
                                                                                               ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(228,6-230,36)
                                                                                               (Valid
                                                                                                ;; def=Prims.fst(409,83-409,96); use=FStar.PCM.fst(228,6-230,36)
                                                                                                (ApplyTT
                                                                                                 @x20
                                                                                                 @x30)))
                                                                                              :qid
                                                                                               @query.68)))
                                                                                           :qid
                                                                                            @query.67))))
                                                                                       :qid
                                                                                        @query.66)))
                                                                                    :qid @query.65))))
                                                                                :qid @query.64)))
                                                                             :qid @query.63))))
                                                                         :qid @query.62)))
                                                                      :qid @query.61))))
                                                                  :qid @query.60)))
                                                               :qid @query.59))))
                                                           :qid @query.57)))
                                                        :qid @query.56))
                                                      ;; def=Prims.fst(419,66-419,102); use=FStar.PCM.fst(214,4-231,5)
                                                      (forall ((@x19 Term))
                                                       (! (implies
                                                         (HasType
                                                          @x19
                                                          (Tm_arrow_e8f8ab2f4081aebd6da9990ad364ab5a
                                                           a
                                                           @x0
                                                           @x1
                                                           @x2
                                                           @x4
                                                           @x6
                                                           @x3
                                                           @x12))
                                                         ;; def=Prims.fst(409,29-409,97); use=FStar.PCM.fst(227,4-227,19)
                                                         (and
                                                          ;; def=FStar.PCM.fst(122,22-122,42); use=FStar.PCM.fst(227,4-227,19)
                                                          (or
                                                           label_50
                                                           ;; def=FStar.PCM.fst(122,22-122,42); use=FStar.PCM.fst(227,4-227,19)
                                                           (Valid
                                                            ;; def=FStar.PCM.fst(122,22-122,42); use=FStar.PCM.fst(227,4-227,19)
                                                            (FStar.PCM.compatible
                                                             a
                                                             @x0
                                                             @x1
                                                             (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                             @x6)))
                                                          ;; def=Prims.fst(409,36-409,97); use=FStar.PCM.fst(227,4-227,19)
                                                          (forall ((@x20 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x20 Prims.unit)
                                                              ;; def=FStar.PCM.fst(227,42-227,76); use=FStar.PCM.fst(227,4-227,19)
                                                              (Valid
                                                               ;; def=FStar.PCM.fst(227,42-227,76); use=FStar.PCM.fst(227,4-227,19)
                                                               (FStar.PCM.compatible
                                                                a
                                                                @x0
                                                                @x1
                                                                (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                                                @x12))
                                                              ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(231,4-231,5)
                                                              (Valid
                                                               ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(231,4-231,5)
                                                               (ApplyTT
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (FStar.PCM.__proj__Mkpcm__item__refine@tok
                                                                   a)
                                                                  @x0)
                                                                 @x1)
                                                                @x12))
                                                              ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(231,4-231,5)
                                                              (Valid
                                                               ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(231,4-231,5)
                                                               (FStar.PCM.compatible
                                                                a
                                                                @x0
                                                                @x1
                                                                @x3
                                                                @x12))
                                                              ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(231,4-231,5)
                                                              (forall ((@x21 Term))
                                                               (! (implies
                                                                 (HasType
                                                                  @x21
                                                                  (Tm_refine_e4bacacd37ffee86dbfec609a586dee4
                                                                   a
                                                                   @x0
                                                                   @x1
                                                                   @x2))
                                                                 ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(231,4-231,5)
                                                                 (and
                                                                  ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(231,4-231,5)
                                                                  (Valid
                                                                   ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(231,4-231,5)
                                                                   (FStar.PCM.composable
                                                                    a
                                                                    @x0
                                                                    @x1
                                                                    @x3
                                                                    @x21))
                                                                  ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.PCM.fst(231,4-231,5)
                                                                  (implies
                                                                   ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(231,4-231,5)
                                                                   (=
                                                                    (FStar.PCM.op a @x0 @x1 @x2 @x21)
                                                                    @x6)
                                                                   ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(231,4-231,5)
                                                                   (=
                                                                    (FStar.PCM.op a @x0 @x1 @x3 @x21)
                                                                    @x12))))
                                                                :pattern
                                                                 ((FStar.PCM.composable
                                                                   a
                                                                   @x0
                                                                   @x1
                                                                   @x2
                                                                   @x21))
                                                                :qid @query.71)))
                                                             ;; def=FStar.PCM.fst(159,4-163,53); use=FStar.PCM.fst(231,4-231,5)
                                                             (and
                                                              ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(231,4-231,5)
                                                              (or
                                                               label_51
                                                               ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(231,4-231,5)
                                                               (Valid
                                                                ;; def=FStar.PCM.fst(159,4-159,18); use=FStar.PCM.fst(231,4-231,5)
                                                                (ApplyTT
                                                                 (ApplyTT
                                                                  (ApplyTT
                                                                   (FStar.PCM.__proj__Mkpcm__item__refine@tok
                                                                    a)
                                                                   @x0)
                                                                  @x1)
                                                                 @x12)))
                                                              ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(231,4-231,5)
                                                              (or
                                                               label_52
                                                               ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(231,4-231,5)
                                                               (Valid
                                                                ;; def=FStar.PCM.fst(160,4-160,24); use=FStar.PCM.fst(231,4-231,5)
                                                                (FStar.PCM.compatible
                                                                 a
                                                                 @x0
                                                                 @x1
                                                                 (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                                                 @x12)))
                                                              ;; def=FStar.PCM.fst(161,4-163,53); use=FStar.PCM.fst(231,4-231,5)
                                                              (forall ((@x21 Term))
                                                               (! (implies
                                                                 (HasType
                                                                  @x21
                                                                  (Tm_refine_5466e19687a346414b1204cecd5121c3
                                                                   a
                                                                   @x0
                                                                   @x1
                                                                   @x2
                                                                   @x4))
                                                                 ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(231,4-231,5)
                                                                 (and
                                                                  ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(231,4-231,5)
                                                                  (or
                                                                   label_53
                                                                   ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(231,4-231,5)
                                                                   (Valid
                                                                    ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(231,4-231,5)
                                                                    (FStar.PCM.composable
                                                                     a
                                                                     @x0
                                                                     @x1
                                                                     (FStar.PCM.op a @x0 @x1 @x3 @x4)
                                                                     @x21)))
                                                                  (implies
                                                                   ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(231,4-231,5)
                                                                   (=
                                                                    (FStar.PCM.op
                                                                     a
                                                                     @x0
                                                                     @x1
                                                                     (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                                     @x21)
                                                                    @x6)
                                                                   ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(231,4-231,5)
                                                                   (or
                                                                    label_54
                                                                    ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(231,4-231,5)
                                                                    (=
                                                                     (FStar.PCM.op
                                                                      a
                                                                      @x0
                                                                      @x1
                                                                      (FStar.PCM.op
                                                                       a
                                                                       @x0
                                                                       @x1
                                                                       @x3
                                                                       @x4)
                                                                      @x21)
                                                                     @x12)))))
                                                                :pattern
                                                                 ((FStar.PCM.composable
                                                                   a
                                                                   @x0
                                                                   @x1
                                                                   (FStar.PCM.op a @x0 @x1 @x2 @x4)
                                                                   @x21))
                                                                :qid @query.72))))
                                                            :qid @query.70))))
                                                        :qid @query.69))))
                                                    :qid @query.52)))
                                                 :qid @query.51)))
                                              :qid @query.50))))
                                          :qid @query.49)))
                                       :qid @query.48))))
                                   :qid @query.46))))
                               :qid @query.22)))
                            :qid @query.21))))
                        :qid @query.18))))
                    :qid @query.17))))
                :qid @query.6)))
             :qid @query.5))))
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
(echo "label_54")
(echo "label_53")
(echo "label_52")
(echo "label_51")
(echo "label_50")
(echo "label_49")
(echo "label_48")
(echo "label_47")
(echo "label_46")
(echo "label_45")
(echo "label_44")
(echo "label_43")
(echo "label_42")
(echo "label_41")
(echo "label_40")
(echo "label_39")
(echo "label_38")
(echo "label_37")
(echo "label_36")
(echo "label_35")
(echo "label_34")
(echo "label_33")
(echo "label_32")
(echo "label_31")
(echo "label_30")
(echo "label_29")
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

; QUERY ID: (FStar.PCM.frame_preserving_subframe, 1)
; STATUS: unsat
