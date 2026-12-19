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
(declare-fun FStar.Preorder.preorder (Universe Term) Term)
(declare-fun FStar.Preorder.preorder_rel (Universe Term Term) Term)
(declare-fun FStar.Preorder.reflexive (Universe Term Term) Term)
(declare-fun FStar.Preorder.relation (Universe Term) Term)
(declare-fun FStar.Preorder.transitive (Universe Term Term) Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.l_Exists (Universe Term Term) Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.l_imp (Term Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_abs_2731b09397256d9a47374d9f82e2d034 (Term Universe Term) Term)
(declare-fun Tm_abs_a554333e41fe09d0a618a331aa416c78 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_cafb707b7f037edb87efddab40dde2b8 (Term Universe Term) Term)
(declare-fun Tm_abs_dee702e12f23a86ceb02d2057cb9c94e (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_e0f4762bfbd4803896d91b951f187426 (Term Universe Term Term) Term)
; projectee: pcm a -> _: a -> Prims.prop
(declare-fun Tm_arrow_332060865f066facd747a5d9fce4066e (Universe) Term)
; x: a -> y: a -> z: a{p.composable y z /\ p.composable x (p.op y z)}   -> FStar.Pervasives.Lemma     (ensures p.composable x y /\ p.composable (p.op x y) z /\ p.op x (p.op y z) == p.op (p.op x y) z     )
(declare-fun Tm_arrow_4ffe152f734ae4d19ec9ee9a0f23261d (Term Universe Term) Term)
; x: a -> FStar.Pervasives.Lemma (ensures p.composable x p.one /\ p.op x p.one == x)
(declare-fun Tm_arrow_56e92dbffd13cc8c0ad49c6bf91ea60e (Term Universe Term) Term)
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
; v: a{p.refine v /\ compatible p x v}   -> v_new:     a       { p.refine v_new /\ compatible p y v_new /\         (forall (frame: a{composable p x frame}). {:pattern composable p x frame}             composable p y frame /\ (op p x frame == v ==> op p y frame == v_new)) }
(declare-fun Tm_arrow_e64b5bb03c41d368188b20cb09670a72 (Universe Term Term Term Term) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_008234c63858379db49cc5ea2545247b (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_0c9cc7066f159da9f2304f36bc009670 (Universe Term Term Term) Term)
(declare-fun Tm_refine_8157fde0532d9ef693c74298825c2165 (Universe Term Term Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_b12092c65c1c48799fb8f0642b431935 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b36aec17ab518ffeb2440b8fbbd36093 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_b6dbea2fd04077cba8ed1bcab5a526c4 (Universe Term Term Term) Term)
(declare-fun Tm_refine_b8db5a672f5081a8d8af76d8f5919128 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_bda0467d3cd9f0c6146626736bff2d1a (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_c7b453f20f8fb7d24d4e96bfef4457db (Universe Term) Term)
(declare-fun Tm_refine_cf63becb12ffbdf5c3ea7d1e75c3d75a (Universe Term) Term)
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
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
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
;;; Fact-ids: Name FStar.Ghost.elift2_p; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(133,21-133,35); use=FStar.Ghost.fsti(133,21-133,35)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0c9cc7066f159da9f2304f36bc009670 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
  :named refinement_kinding_Tm_refine_0c9cc7066f159da9f2304f36bc009670))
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
; free var typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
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
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))

; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a) (q: FStar.Preorder.preorder a).
;   (* - Could not prove post-condition *)
;   forall (x: a).
;     (* - Could not prove post-condition *)
;     forall (y: a).
;       (* - Could not prove post-condition *)
;       forall (f: FStar.PCM.frame_preserving_upd p x y).
;         (* - Could not prove post-condition *)
;         forall (v: a).
;           p.refine v ==> FStar.PCM.compatible p x v ==> p.refine v /\ FStar.PCM.compatible p x v
; Context: While encoding a query
; While typechecking the top-level declaration ‘let induces_preorder’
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
       (HasType @x0 (Tm_type a))
       (HasType @x1 (FStar.PCM.pcm a @x0))
       (HasType @x2 (FStar.Preorder.preorder a @x0)))
      ;; def=PulseCore.Preorder.fst(36,2-37,49); use=PulseCore.Preorder.fst(36,2-37,49)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 @x0)
         ;; def=PulseCore.Preorder.fst(36,9-37,49); use=PulseCore.Preorder.fst(36,9-37,49)
         (forall ((@x4 Term))
          (! (implies
            (HasType @x4 @x0)
            ;; def=PulseCore.Preorder.fst(36,17-37,49); use=PulseCore.Preorder.fst(36,17-37,49)
            (forall ((@x5 Term))
             (! (implies
               (HasType @x5 (FStar.PCM.frame_preserving_upd a @x0 @x1 @x3 @x4))
               ;; def=PulseCore.Preorder.fst(36,48-37,49); use=PulseCore.Preorder.fst(36,48-37,49)
               (forall ((@x6 Term))
                (! (implies
                  (and
                   (HasType @x6 @x0)
                   ;; def=PulseCore.Preorder.fst(37,4-37,14); use=PulseCore.Preorder.fst(37,4-37,14)
                   (Valid
                    ;; def=PulseCore.Preorder.fst(37,4-37,14); use=PulseCore.Preorder.fst(37,4-37,14)
                    (ApplyTT
                     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
                     @x6))
                   ;; def=PulseCore.Preorder.fst(37,19-37,35); use=PulseCore.Preorder.fst(37,19-37,35)
                   (Valid
                    ;; def=PulseCore.Preorder.fst(37,19-37,35); use=PulseCore.Preorder.fst(37,19-37,35)
                    (FStar.PCM.compatible a @x0 @x1 @x3 @x6)))
                  ;; def=FStar.PCM.fst(155,4-156,20); use=PulseCore.Preorder.fst(37,47-37,48)
                  (and
                   ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(37,47-37,48)
                   (or
                    label_1
                    ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(37,47-37,48)
                    (Valid
                     ;; def=FStar.PCM.fst(155,4-155,14); use=PulseCore.Preorder.fst(37,47-37,48)
                     (ApplyTT
                      (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x1)
                      @x6)))
                   ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(37,47-37,48)
                   (or
                    label_2
                    ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(37,47-37,48)
                    (Valid
                     ;; def=FStar.PCM.fst(156,4-156,20); use=PulseCore.Preorder.fst(37,47-37,48)
                     (FStar.PCM.compatible a @x0 @x1 @x3 @x6)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Preorder.induces_preorder, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Preorder.induces_preorder (Universe Term Term Term) Term)
(declare-fun Tm_abs_5f3b70a70b2bdbd9229abffa2f2ca4ba (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_c5ab78ffb816958c5ecdc5bb61ea4de1 (Term Universe Term Term Term Term) Term)
(declare-fun Tm_abs_e3e42e89926dfcc4f45d1bb28b9f3d21 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_f9cb2d0acdf5baa5d882031bd3e20c63 (Term Universe Term Term) Term)
; f: frame_preserving_upd p x y -> Prims.GTot prop
(declare-fun Tm_arrow_30e5b05cda0fbfd4708e6e5739881621 (Universe Term Term Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; q: preorder a -> Prims.GTot prop
(declare-fun Tm_arrow_fd551f184755f187d3bc134188742643 (Universe Term) Term)
; kinding_Tm_arrow_fd551f184755f187d3bc134188742643
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(45,23-45,33); use=PulseCore.Preorder.fst(45,20-45,34)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_fd551f184755f187d3bc134188742643 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_fd551f184755f187d3bc134188742643 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_fd551f184755f187d3bc134188742643))
  :named kinding_Tm_arrow_fd551f184755f187d3bc134188742643))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(45,23-45,33); use=PulseCore.Preorder.fst(45,20-45,34)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_fd551f184755f187d3bc134188742643 @u2 @x3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_fd551f184755f187d3bc134188742643 @u2 @x3)))
    :qid PulseCore.Preorder_pre_typing_Tm_arrow_fd551f184755f187d3bc134188742643))
  :named PulseCore.Preorder_pre_typing_Tm_arrow_fd551f184755f187d3bc134188742643))
; interpretation_Tm_arrow_fd551f184755f187d3bc134188742643
;;; Fact-ids: 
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
(declare-fun Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b (Universe Term Term Term Term) Term)
; typing_Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(45,13-45,66); use=PulseCore.Preorder.fst(45,13-45,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_fd551f184755f187d3bc134188742643 @u0 @x1))
    :pattern ((Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b))
  :named typing_Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b))
; interpretation_Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b
;;; Fact-ids: 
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
; Interpretation of deeply embedded quantifier
;;; Fact-ids: 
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

(declare-fun Tm_abs_079ee7b687502e13def56094311f43e8 (Term Universe Term) Term)
; typing_Tm_abs_079ee7b687502e13def56094311f43e8
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(45,13-45,66); use=PulseCore.Preorder.fst(45,13-45,66)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_079ee7b687502e13def56094311f43e8 @x0 @u1 @x2)
     (Tm_arrow_e45db00acd4175c5113071bde065fbe3 @x0 @u1))
    :pattern ((Tm_abs_079ee7b687502e13def56094311f43e8 @x0 @u1 @x2))
    :qid typing_Tm_abs_079ee7b687502e13def56094311f43e8))
  :named typing_Tm_abs_079ee7b687502e13def56094311f43e8))
; interpretation_Tm_abs_079ee7b687502e13def56094311f43e8
;;; Fact-ids: 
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
; Encoding query formula : forall (a: Type) (p: FStar.PCM.pcm a).
;   (* - Could not prove post-condition *)
;   FStar.Preorder.preorder_rel (fun x y ->
;         forall (q: FStar.Preorder.preorder a). PulseCore.Preorder.induces_preorder p q ==> q x y)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let preorder_of_pcm’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.PCM.pcm a @x0)))
      ;; def=FStar.Preorder.fst(33,40-33,56); use=PulseCore.Preorder.fst(45,13-45,66)
      (or
       label_1
       ;; def=FStar.Preorder.fst(33,40-33,56); use=PulseCore.Preorder.fst(45,13-45,66)
       (Valid
        ;; def=FStar.Preorder.fst(33,40-33,56); use=PulseCore.Preorder.fst(45,13-45,66)
        (FStar.Preorder.preorder_rel a @x0 (Tm_abs_079ee7b687502e13def56094311f43e8 @x0 a @x1)))))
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

; QUERY ID: (PulseCore.Preorder.preorder_of_pcm, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.preorder_of_pcm (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.preorder_of_pcm@tok (Universe) Term)
(declare-fun Tm_abs_079ee7b687502e13def56094311f43e8 (Term Universe Term) Term)
(declare-fun Tm_abs_8f72b3df4f0b7a58087ecb1c7655a65b (Universe Term Term Term Term) Term)
; p: pcm a -> preorder a
(declare-fun Tm_arrow_60fc5c98d938c786a38d73961509e14c (Universe) Term)
; _: a{pre} -> prop
(declare-fun Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 (Universe Term Term) Term)
; q: preorder a -> Prims.GTot prop
(declare-fun Tm_arrow_fd551f184755f187d3bc134188742643 (Universe Term) Term)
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
; interpretation_Tm_arrow_60fc5c98d938c786a38d73961509e14c
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(44,24-44,56); use=PulseCore.Preorder.fst(44,24-44,56)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_60fc5c98d938c786a38d73961509e14c @u1))
     (and
      ;; def=PulseCore.Preorder.fst(44,24-44,56); use=PulseCore.Preorder.fst(44,24-44,56)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.PCM.pcm @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) (FStar.Preorder.preorder @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_60fc5c98d938c786a38d73961509e14c.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(44,24-44,56); use=PulseCore.Preorder.fst(44,24-44,56)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_60fc5c98d938c786a38d73961509e14c.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_60fc5c98d938c786a38d73961509e14c @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_60fc5c98d938c786a38d73961509e14c))
  :named PulseCore.Preorder_interpretation_Tm_arrow_60fc5c98d938c786a38d73961509e14c))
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
; function token typing
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert
 (! (HasType Prims.l_True Prims.prop) :named function_token_typing_Prims.l_True))
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(44,4-44,19); use=PulseCore.Preorder.fst(44,4-44,19)
  (forall ((@u0 Universe))
   (! (HasType
     (PulseCore.Preorder.preorder_of_pcm@tok @u0)
     (Tm_arrow_60fc5c98d938c786a38d73961509e14c @u0))
    :pattern ((PulseCore.Preorder.preorder_of_pcm@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.preorder_of_pcm))
  :named function_token_typing_PulseCore.Preorder.preorder_of_pcm))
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
; kinding_Tm_arrow_60fc5c98d938c786a38d73961509e14c
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(44,24-44,56); use=PulseCore.Preorder.fst(44,24-44,56)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_60fc5c98d938c786a38d73961509e14c @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_60fc5c98d938c786a38d73961509e14c @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_60fc5c98d938c786a38d73961509e14c))
  :named kinding_Tm_arrow_60fc5c98d938c786a38d73961509e14c))
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
; Name-token correspondence
;;; Fact-ids: Name PulseCore.Preorder.preorder_of_pcm; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(44,4-44,19); use=PulseCore.Preorder.fst(44,4-44,19)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(44,4-44,19); use=PulseCore.Preorder.fst(44,4-44,19)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (PulseCore.Preorder.preorder_of_pcm@tok @u0) @x1) @x2)
       (PulseCore.Preorder.preorder_of_pcm @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (PulseCore.Preorder.preorder_of_pcm@tok @u0) @x1) @x2))
      :pattern ((PulseCore.Preorder.preorder_of_pcm @u0 @x1 @x2))
      :qid token_correspondence_PulseCore.Preorder.preorder_of_pcm.1))
    :pattern ((PulseCore.Preorder.preorder_of_pcm@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.preorder_of_pcm))
  :named token_correspondence_PulseCore.Preorder.preorder_of_pcm))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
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
     (FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2)
     (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u0) @x1) @x2))
    :pattern ((FStar.PCM.__proj__Mkpcm__item__refine @u0 @x1 @x2))
    :qid @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))
  :named @kick_partial_app_45d06af6b242a5eb7e0451c2dd2d8874))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.preorder_of_pcm @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.preorder_of_pcm@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.preorder_of_pcm @u0 @x1 @x2))
    :qid @kick_partial_app_b409cc925ccca43b4e306b07b609d202))
  :named @kick_partial_app_b409cc925ccca43b4e306b07b609d202))
; Encoding query formula : forall (a: Type)
;   (p: FStar.PCM.pcm a)
;   (x: a)
;   (y: a)
;   (f: FStar.PCM.frame_preserving_upd p x y)
;   (v_old: a{p.refine v_old /\ FStar.PCM.compatible p x v_old}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         PulseCore.Preorder.preorder_of_pcm p v_old (f v_old) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let frame_preserving_upd_is_preorder_preserving’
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
       (HasType @x4 (FStar.PCM.frame_preserving_upd a @x0 @x1 @x2 @x3))
       (HasType @x5 (Tm_refine_8157fde0532d9ef693c74298825c2165 a @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(51,4-51,6)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=PulseCore.Preorder.fst(50,10-50,47); use=PulseCore.Preorder.fst(51,4-51,6)
              (or
               label_2
               ;; def=PulseCore.Preorder.fst(50,10-50,47); use=PulseCore.Preorder.fst(51,4-51,6)
               (Valid
                ;; def=PulseCore.Preorder.fst(50,10-50,47); use=PulseCore.Preorder.fst(51,4-51,6)
                (ApplyTT
                 (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.preorder_of_pcm@tok a) @x0) @x1) @x5)
                 (ApplyTT @x4 @x5)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(51,4-51,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(51,4-51,6)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(51,4-51,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(51,4-51,6)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x7 Term))
          (! (implies
            (HasType @x7 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
             (ApplyTT @x6 @x7)))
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

; QUERY ID: (PulseCore.Preorder.frame_preserving_upd_is_preorder_preserving, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Preorder.predicate (Universe Term) Term)
(declare-fun FStar.Preorder.stable (Universe Term Term Term) Term)
(declare-fun Tm_abs_ced7f6f0882bf115ddcd896e46d1b651 (Term Universe Term Term) Term)
(declare-fun Tm_abs_e8793f5407c5f299060fd93f377f2013 (Term Universe Term Term Term) Term)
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
(declare-fun a () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (fact: (_: a -> Prims.prop)) (q: FStar.Preorder.preorder a) (p: FStar.PCM.pcm a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Preorder.stable fact q /\ PulseCore.Preorder.induces_preorder p q /\
;     (forall (pure_result: Prims.unit).
;         FStar.Preorder.stable fact (PulseCore.Preorder.preorder_of_pcm p) ==> p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let stability’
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
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 a))
       (HasType @x2 (FStar.Preorder.preorder a @x0))
       (HasType @x3 (FStar.PCM.pcm a @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.Preorder.fst(59,14-59,27); use=PulseCore.Preorder.fst(62,4-62,6)
          (Valid
           ;; def=PulseCore.Preorder.fst(59,14-59,27); use=PulseCore.Preorder.fst(62,4-62,6)
           (FStar.Preorder.stable a @x0 @x1 @x2))
          ;; def=PulseCore.Preorder.fst(60,14-60,34); use=PulseCore.Preorder.fst(62,4-62,6)
          (Valid
           ;; def=PulseCore.Preorder.fst(60,14-60,34); use=PulseCore.Preorder.fst(62,4-62,6)
           (PulseCore.Preorder.induces_preorder a @x0 @x3 @x2))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(62,4-62,6)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=PulseCore.Preorder.fst(61,14-61,45); use=PulseCore.Preorder.fst(62,4-62,6)
              (or
               label_2
               ;; def=PulseCore.Preorder.fst(61,14-61,45); use=PulseCore.Preorder.fst(62,4-62,6)
               (Valid
                ;; def=PulseCore.Preorder.fst(61,14-61,45); use=PulseCore.Preorder.fst(62,4-62,6)
                (FStar.Preorder.stable a @x0 @x1 (PulseCore.Preorder.preorder_of_pcm a @x0 @x3)))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(62,4-62,6)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(62,4-62,6)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(62,4-62,6)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(62,4-62,6)
               (ApplyTT @x4 @x5)))
            :qid @query.2)))
         ;; def=Prims.fst(419,66-419,102); use=Prims.fst(422,31-422,44)
         (forall ((@x5 Term))
          (! (implies
            (HasType @x5 Prims.unit)
            ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
            (Valid
             ;; def=Prims.fst(419,90-419,102); use=Prims.fst(422,31-422,44)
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

; QUERY ID: (PulseCore.Preorder.stability, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
(declare-fun FStar.PCM.frame_preserving (Universe Term Term Term Term) Term)
(declare-fun FStar.PCM.frame_preserving_val_to_fp_upd (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_300fb2cf5cf811c277875e22b3047b69 (Universe Term Term Term Term) Term)
(declare-fun Tm_abs_a776d5dde5bc9cbaf0357d2fcb3fbeb0 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_bbd155388d99b7e8ff0d0fd766fbd341 (Term Universe Term Term Term) Term)
; _: v: a{p.refine v /\ compatible p x v}   -> v_new:     a       { p.refine v_new /\ compatible p v v_new /\         (forall (frame: a{composable p x frame}). {:pattern composable p x frame}             composable p v frame /\ (op p x frame == _ ==> op p v frame == v_new)) }
(declare-fun Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_3439c7a38f56491f012144672afb9fd8 (Universe Term Term Term) Term)
(declare-fun Tm_refine_6bbdfefda52c3881c15482f697410377 (Universe Term Term Term) Term)
(declare-fun Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e (Universe Term Term Term) Term)
(declare-fun Tm_refine_a5ce784562c7a9427e9464e2bd95baf1 (Universe Term Term Term Term Term) Term)
; interpretation_Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_6bbdfefda52c3881c15482f697410377 @u1 @x2 @x3 @x4))
         (HasType
          (ApplyTT @x0 @x6)
          (Tm_refine_a5ce784562c7a9427e9464e2bd95baf1 @u1 @x2 @x3 @x5 @x4 @x6)))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.PCM_interpretation_Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.PCM_interpretation_Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147))
  :named FStar.PCM_interpretation_Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147))
; Constructor distinct
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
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
; Equation for FStar.PCM.frame_preserving_val_to_fp_upd
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(178,4-178,34); use=FStar.PCM.fst(178,4-178,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.PCM.frame_preserving_val_to_fp_upd @u0 @x1 @x2 @x3 @x4)
     (Tm_abs_300fb2cf5cf811c277875e22b3047b69 @u0 @x1 @x2 @x3 @x4))
    :pattern ((FStar.PCM.frame_preserving_val_to_fp_upd @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.PCM.frame_preserving_val_to_fp_upd))
  :named equation_FStar.PCM.frame_preserving_val_to_fp_upd))
; haseq for Tm_refine_3439c7a38f56491f012144672afb9fd8
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_3439c7a38f56491f012144672afb9fd8))
  :named haseqTm_refine_3439c7a38f56491f012144672afb9fd8))
; haseq for Tm_refine_6bbdfefda52c3881c15482f697410377
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6bbdfefda52c3881c15482f697410377 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_6bbdfefda52c3881c15482f697410377 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6bbdfefda52c3881c15482f697410377))
  :named haseqTm_refine_6bbdfefda52c3881c15482f697410377))
; haseq for Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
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
; haseq for Tm_refine_a5ce784562c7a9427e9464e2bd95baf1
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_a5ce784562c7a9427e9464e2bd95baf1 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_a5ce784562c7a9427e9464e2bd95baf1 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_a5ce784562c7a9427e9464e2bd95baf1))
  :named haseqTm_refine_a5ce784562c7a9427e9464e2bd95baf1))
; interpretation_Tm_abs_300fb2cf5cf811c277875e22b3047b69
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(179,22-179,23); use=FStar.PCM.fst(182,13-182,14)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= (ApplyTT (Tm_abs_300fb2cf5cf811c277875e22b3047b69 @u1 @x2 @x3 @x4 @x5) @x0) @x5)
    :pattern ((ApplyTT (Tm_abs_300fb2cf5cf811c277875e22b3047b69 @u1 @x2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_300fb2cf5cf811c277875e22b3047b69))
  :named interpretation_Tm_abs_300fb2cf5cf811c277875e22b3047b69))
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
; kinding_Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-163,54); use=FStar.PCM.fst(154,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0))
    :pattern
     ((HasType (Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147 @u0 @x1 @x2 @x3 @x4) (Tm_type @u0)))
    :qid kinding_Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147))
  :named kinding_Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147))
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
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(161,21-161,41)
      (Valid
       ;; def=FStar.PCM.fst(161,21-161,41); use=FStar.PCM.fst(161,21-161,41)
       (FStar.PCM.composable @u2 @x3 @x4 (FStar.Ghost.reveal @u2 @x3 @x5) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_3439c7a38f56491f012144672afb9fd8))
  :named refinement_interpretation_Tm_refine_3439c7a38f56491f012144672afb9fd8))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6bbdfefda52c3881c15482f697410377 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
      (Valid
       ;; def=FStar.PCM.fst(155,4-155,14); use=FStar.PCM.fst(155,4-155,14)
       (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok @u2) @x3) @x4) @x1))
      ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
      (Valid
       ;; def=FStar.PCM.fst(156,4-156,20); use=FStar.PCM.fst(156,4-156,20)
       (FStar.PCM.compatible @u2 @x3 @x4 (FStar.Ghost.reveal @u2 @x3 @x5) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6bbdfefda52c3881c15482f697410377 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6bbdfefda52c3881c15482f697410377))
  :named refinement_interpretation_Tm_refine_6bbdfefda52c3881c15482f697410377))
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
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
; refinement_interpretation
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a5ce784562c7a9427e9464e2bd95baf1 @u2 @x3 @x4 @x5 @x6 @x7))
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
         (HasType @x8 (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u2 @x3 @x4 @x6))
         ;; def=FStar.PCM.fst(162,7-163,52); use=FStar.PCM.fst(162,7-163,52)
         (and
          ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
          (Valid
           ;; def=FStar.PCM.fst(162,7-162,27); use=FStar.PCM.fst(162,7-162,27)
           (FStar.PCM.composable @u2 @x3 @x4 @x5 @x8))
          ;; def=FStar.PCM.fst(163,7-163,52); use=FStar.PCM.fst(163,7-163,52)
          (implies
           ;; def=FStar.PCM.fst(163,8-163,25); use=FStar.PCM.fst(163,8-163,25)
           (= (FStar.PCM.op @u2 @x3 @x4 (FStar.Ghost.reveal @u2 @x3 @x6) @x8) @x7)
           ;; def=FStar.PCM.fst(163,30-163,51); use=FStar.PCM.fst(163,30-163,51)
           (= (FStar.PCM.op @u2 @x3 @x4 @x5 @x8) @x1))))
        :pattern ((FStar.PCM.composable @u2 @x3 @x4 (FStar.Ghost.reveal @u2 @x3 @x6) @x8))
        :qid refinement_interpretation_Tm_refine_a5ce784562c7a9427e9464e2bd95baf1.1))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_a5ce784562c7a9427e9464e2bd95baf1 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_a5ce784562c7a9427e9464e2bd95baf1))
  :named refinement_interpretation_Tm_refine_a5ce784562c7a9427e9464e2bd95baf1))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(161,12-161,43); use=FStar.PCM.fst(161,12-161,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_3439c7a38f56491f012144672afb9fd8 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_3439c7a38f56491f012144672afb9fd8))
  :named refinement_kinding_Tm_refine_3439c7a38f56491f012144672afb9fd8))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(154,2-157,3); use=FStar.PCM.fst(154,2-157,3)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6bbdfefda52c3881c15482f697410377 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6bbdfefda52c3881c15482f697410377 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6bbdfefda52c3881c15482f697410377))
  :named refinement_kinding_Tm_refine_6bbdfefda52c3881c15482f697410377))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(179,21-179,64); use=FStar.PCM.fst(179,21-179,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e))
  :named refinement_kinding_Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e))
; refinement kinding
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(158,2-163,54); use=FStar.PCM.fst(158,2-163,54)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_a5ce784562c7a9427e9464e2bd95baf1 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_a5ce784562c7a9427e9464e2bd95baf1 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_a5ce784562c7a9427e9464e2bd95baf1))
  :named refinement_kinding_Tm_refine_a5ce784562c7a9427e9464e2bd95baf1))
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
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(178,4-178,34); use=FStar.PCM.fst(178,4-178,34)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.PCM.pcm @u0 @x1))
      (HasType @x3 (FStar.Ghost.erased @u0 @x1))
      (HasType @x4 (Tm_refine_6c60845c3039ade2ce8ad2c2853cca9e @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.PCM.frame_preserving_val_to_fp_upd @u0 @x1 @x2 @x3 @x4)
      (FStar.PCM.frame_preserving_upd @u0 @x1 @x2 (FStar.Ghost.reveal @u0 @x1 @x3) @x4)))
    :pattern ((FStar.PCM.frame_preserving_val_to_fp_upd @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.PCM.frame_preserving_val_to_fp_upd))
  :named typing_FStar.PCM.frame_preserving_val_to_fp_upd))
; typing_Tm_abs_300fb2cf5cf811c277875e22b3047b69
;;; Fact-ids: Name FStar.PCM.frame_preserving_val_to_fp_upd; Namespace FStar.PCM
(assert
 (! ;; def=FStar.PCM.fst(179,22-179,23); use=FStar.PCM.fst(182,13-182,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_300fb2cf5cf811c277875e22b3047b69 @u0 @x1 @x2 @x3 @x4)
     (Tm_arrow_ddc8eeda4f06b7b45725ffbc0c35e147 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_300fb2cf5cf811c277875e22b3047b69 @u0 @x1 @x2 @x3 @x4))
    :qid typing_Tm_abs_300fb2cf5cf811c277875e22b3047b69))
  :named typing_Tm_abs_300fb2cf5cf811c277875e22b3047b69))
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

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (PulseCore.Preorder.preorder_of_pcm @u0 @x1 @x2)
     (ApplyTT (ApplyTT (PulseCore.Preorder.preorder_of_pcm@tok @u0) @x1) @x2))
    :pattern ((PulseCore.Preorder.preorder_of_pcm @u0 @x1 @x2))
    :qid @kick_partial_app_b409cc925ccca43b4e306b07b609d202))
  :named @kick_partial_app_b409cc925ccca43b4e306b07b609d202))


; Encoding query formula : forall (a: Type) (fact: (_: a -> Prims.prop)) (p: FStar.PCM.pcm a) (v: a) (v0: a) (v1: a).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     FStar.Preorder.stable fact (PulseCore.Preorder.preorder_of_pcm p) /\ p.refine v0 /\ fact v0 /\
;     p.refine v1 /\ FStar.PCM.frame_preserving p v v1 /\ FStar.PCM.compatible p v v0 /\
;     (forall (pure_result: Prims.unit). fact v1 ==> p pure_result) ==>
;     FStar.PCM.frame_preserving p v v1 /\ p.refine v1 /\
;     (forall (any_result: a).
;         v1 == any_result ==>
;         (forall (any_result: FStar.PCM.frame_preserving_upd p v v1).
;             FStar.PCM.frame_preserving_val_to_fp_upd p v v1 == any_result ==>
;             p.refine v0 /\ FStar.PCM.compatible p v v0 /\
;             (forall (any_result: a).
;                 v0 == any_result ==>
;                 (forall (pure_result: Prims.unit).
;                     PulseCore.Preorder.preorder_of_pcm p v0 (any_result v0) ==> p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let stable_compatiblity’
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
       (HasType @x1 (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 a))
       (HasType @x2 (FStar.PCM.pcm a @x0))
       (HasType @x3 @x0)
       (HasType @x4 @x0)
       (HasType @x5 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x6 Term))
       (! (implies
         (and
          (HasType @x6 (Prims.pure_post U_zero Prims.unit))
          ;; def=PulseCore.Preorder.fst(67,6-67,37); use=PulseCore.Preorder.fst(75,3-76,59)
          (Valid
           ;; def=PulseCore.Preorder.fst(67,6-67,37); use=PulseCore.Preorder.fst(75,3-76,59)
           (FStar.Preorder.stable a @x0 @x1 (PulseCore.Preorder.preorder_of_pcm a @x0 @x2)))
          ;; def=PulseCore.Preorder.fst(68,6-68,17); use=PulseCore.Preorder.fst(75,3-76,59)
          (Valid
           ;; def=PulseCore.Preorder.fst(68,6-68,17); use=PulseCore.Preorder.fst(75,3-76,59)
           (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x2) @x4))
          ;; def=PulseCore.Preorder.fst(69,6-69,13); use=PulseCore.Preorder.fst(75,3-76,59)
          (Valid
           ;; def=PulseCore.Preorder.fst(69,6-69,13); use=PulseCore.Preorder.fst(75,3-76,59)
           (ApplyTT @x1 @x4))
          ;; def=PulseCore.Preorder.fst(70,6-70,17); use=PulseCore.Preorder.fst(75,3-76,59)
          (Valid
           ;; def=PulseCore.Preorder.fst(70,6-70,17); use=PulseCore.Preorder.fst(75,3-76,59)
           (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x2) @x5))
          ;; def=PulseCore.Preorder.fst(71,6-71,29); use=PulseCore.Preorder.fst(75,3-76,59)
          (Valid
           ;; def=PulseCore.Preorder.fst(71,6-71,29); use=PulseCore.Preorder.fst(75,3-76,59)
           (FStar.PCM.frame_preserving a @x0 @x2 @x3 @x5))
          ;; def=PulseCore.Preorder.fst(72,6-72,23); use=PulseCore.Preorder.fst(75,3-76,59)
          (Valid
           ;; def=PulseCore.Preorder.fst(72,6-72,23); use=PulseCore.Preorder.fst(75,3-76,59)
           (FStar.PCM.compatible a @x0 @x2 @x3 @x4))
          ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(75,3-76,59)
          (forall ((@x7 Term))
           (! (implies
             (and
              (or label_1 (HasType @x7 Prims.unit))
              ;; def=PulseCore.Preorder.fst(74,6-74,13); use=PulseCore.Preorder.fst(75,3-76,59)
              (or
               label_2
               ;; def=PulseCore.Preorder.fst(74,6-74,13); use=PulseCore.Preorder.fst(75,3-76,59)
               (Valid
                ;; def=PulseCore.Preorder.fst(74,6-74,13); use=PulseCore.Preorder.fst(75,3-76,59)
                (ApplyTT @x1 @x5))))
             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(75,3-76,59)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(75,3-76,59)
              (ApplyTT @x6 @x7)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(75,3-76,59)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(75,3-76,59)
               (ApplyTT @x6 @x7)))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(75,3-76,59)
         (and
          ;; def=FStar.PCM.fst(179,26-179,48); use=PulseCore.Preorder.fst(75,77-75,79)
          (or
           label_3
           ;; def=FStar.PCM.fst(179,26-179,48); use=PulseCore.Preorder.fst(75,77-75,79)
           (Valid
            ;; def=FStar.PCM.fst(179,26-179,48); use=PulseCore.Preorder.fst(75,77-75,79)
            (FStar.PCM.frame_preserving a @x0 @x2 @x3 @x5)))
          ;; def=FStar.PCM.fst(179,52-179,62); use=PulseCore.Preorder.fst(75,77-75,79)
          (or
           label_4
           ;; def=FStar.PCM.fst(179,52-179,62); use=PulseCore.Preorder.fst(75,77-75,79)
           (Valid
            ;; def=FStar.PCM.fst(179,52-179,62); use=PulseCore.Preorder.fst(75,77-75,79)
            (ApplyTT (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x2) @x5)))
          ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(75,3-76,59)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 @x0)
              ;; def=FStar.PCM.fst(179,22-179,23); use=PulseCore.Preorder.fst(75,3-76,59)
              (= @x5 @x7))
             ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(75,3-76,59)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 (FStar.PCM.frame_preserving_upd a @x0 @x2 @x3 @x5))
                 ;; def=PulseCore.Preorder.fst(75,8-75,79); use=PulseCore.Preorder.fst(75,8-75,79)
                 (=
                  (FStar.PCM.frame_preserving_val_to_fp_upd
                   a
                   @x0
                   @x2
                   (FStar.Ghost.hide a @x0 @x3)
                   @x5)
                  @x8))
                ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(75,3-76,59)
                (and
                 ;; def=PulseCore.Preorder.fst(49,11-49,25); use=PulseCore.Preorder.fst(76,57-76,59)
                 (or
                  label_5
                  ;; def=PulseCore.Preorder.fst(49,11-49,25); use=PulseCore.Preorder.fst(76,57-76,59)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(49,11-49,25); use=PulseCore.Preorder.fst(76,57-76,59)
                   (ApplyTT
                    (ApplyTT (ApplyTT (FStar.PCM.__proj__Mkpcm__item__refine@tok a) @x0) @x2)
                    @x4)))
                 ;; def=PulseCore.Preorder.fst(49,29-49,49); use=PulseCore.Preorder.fst(76,57-76,59)
                 (or
                  label_6
                  ;; def=PulseCore.Preorder.fst(49,29-49,49); use=PulseCore.Preorder.fst(76,57-76,59)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(49,29-49,49); use=PulseCore.Preorder.fst(76,57-76,59)
                   (FStar.PCM.compatible a @x0 @x2 @x3 @x4)))
                 ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(75,3-76,59)
                 (forall ((@x9 Term))
                  (! (implies
                    (and
                     (HasType @x9 @x0)
                     ;; def=PulseCore.Preorder.fst(49,3-64,71); use=PulseCore.Preorder.fst(75,3-76,59)
                     (= @x4 @x9))
                    ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(76,4-76,47)
                    (forall ((@x10 Term))
                     (! (implies
                       (and
                        (HasType @x10 Prims.unit)
                        ;; def=PulseCore.Preorder.fst(50,10-50,47); use=PulseCore.Preorder.fst(76,4-76,47)
                        (Valid
                         ;; def=PulseCore.Preorder.fst(50,10-50,47); use=PulseCore.Preorder.fst(76,4-76,47)
                         (ApplyTT
                          (ApplyTT
                           (ApplyTT (ApplyTT (PulseCore.Preorder.preorder_of_pcm@tok a) @x0) @x2)
                           @x4)
                          (ApplyTT @x8 @x4))))
                       ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(76,4-76,47)
                       (Valid
                        ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(76,4-76,47)
                        (ApplyTT @x6 @x10)))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Preorder.stable_compatiblity, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Prims.bool () Term)
(declare-fun Prims.guard_free (Term) Term)
; Constructor
(declare-fun Prims.list (Universe Term) Term)
; token
(declare-fun Prims.list@tok (Universe) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
(declare-fun uu___230 () Universe)
; a : Type (Type)
(declare-fun x_47e2d90374303fe06b678b54e9ee6e13_1 () Term)
; binder_x_47e2d90374303fe06b678b54e9ee6e13_1
;;; Fact-ids: 
(assert
 (! (HasType x_47e2d90374303fe06b678b54e9ee6e13_1 (Tm_type uu___230))
  :named binder_x_47e2d90374303fe06b678b54e9ee6e13_1))
; q : FStar.Preorder.preorder a (FStar.Preorder.preorder a)
(declare-fun x_86ef843f7598450059585b0cbfc0454d_2 () Term)
; binder_x_86ef843f7598450059585b0cbfc0454d_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_86ef843f7598450059585b0cbfc0454d_2
   (FStar.Preorder.preorder uu___230 x_47e2d90374303fe06b678b54e9ee6e13_1))
  :named binder_x_86ef843f7598450059585b0cbfc0454d_2))
; l : Prims.list a (Prims.list a)
(declare-fun x_dc14ce883ac0a75f727e289c2b6a548b_3 () Term)
; binder_x_dc14ce883ac0a75f727e289c2b6a548b_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_dc14ce883ac0a75f727e289c2b6a548b_3
   (Prims.list uu___230 x_47e2d90374303fe06b678b54e9ee6e13_1))
  :named binder_x_dc14ce883ac0a75f727e289c2b6a548b_3))
(declare-fun Tm_refine_ca809090d81b823c36b53c45f1ef6e5a (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,21-91,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_ca809090d81b823c36b53c45f1ef6e5a @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_ca809090d81b823c36b53c45f1ef6e5a @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_ca809090d81b823c36b53c45f1ef6e5a))
  :named refinement_kinding_Tm_refine_ca809090d81b823c36b53c45f1ef6e5a))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,21-91,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ca809090d81b823c36b53c45f1ef6e5a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Prims.list @u2 @x3))
      ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,21-91,45)
      ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,21-91,45)
      (or
       ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(88,2-91,45)
       (Valid
        ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(88,2-91,45)
        (Prims.precedes
         @u2
         @u2
         (FStar.Preorder.preorder @u2 @x3)
         (FStar.Preorder.preorder @u2 x_47e2d90374303fe06b678b54e9ee6e13_1)
         @x4
         x_86ef843f7598450059585b0cbfc0454d_2))
       ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,21-91,45)
       (and
        ;; def=PulseCore.Preorder.fst(87,21-87,22); use=PulseCore.Preorder.fst(87,21-87,22)
        (Valid
         ;; def=PulseCore.Preorder.fst(87,21-87,22); use=PulseCore.Preorder.fst(87,21-87,22)
         (Prims.op_Equals_Equals_Equals
          @u2
          (FStar.Preorder.preorder @u2 @x3)
          (FStar.Preorder.preorder @u2 x_47e2d90374303fe06b678b54e9ee6e13_1)
          @x4
          x_86ef843f7598450059585b0cbfc0454d_2))
        ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(88,2-91,45)
        (Valid
         ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(88,2-91,45)
         (Prims.precedes
          @u2
          @u2
          (Prims.list @u2 @x3)
          (Prims.list @u2 x_47e2d90374303fe06b678b54e9ee6e13_1)
          @x1
          x_dc14ce883ac0a75f727e289c2b6a548b_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ca809090d81b823c36b53c45f1ef6e5a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_ca809090d81b823c36b53c45f1ef6e5a))
  :named refinement_interpretation_Tm_refine_ca809090d81b823c36b53c45f1ef6e5a))
; haseq for Tm_refine_ca809090d81b823c36b53c45f1ef6e5a
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,21-91,45)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_ca809090d81b823c36b53c45f1ef6e5a @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Prims.list @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_ca809090d81b823c36b53c45f1ef6e5a @u0 @x1 @x2))))
    :qid haseqTm_refine_ca809090d81b823c36b53c45f1ef6e5a))
  :named haseqTm_refine_ca809090d81b823c36b53c45f1ef6e5a))
(declare-fun PulseCore.Preorder.qhistory (Universe Term Term Term) Term)

; q: preorder a -> l: list a {q << q \/ q === q /\ l << l} -> prop
(declare-fun Tm_arrow_e02115714ea0d841af8163f21886e5c9 (Universe) Term)
; kinding_Tm_arrow_e02115714ea0d841af8163f21886e5c9
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,18-91,45)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_e02115714ea0d841af8163f21886e5c9 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_e02115714ea0d841af8163f21886e5c9 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_e02115714ea0d841af8163f21886e5c9))
  :named kinding_Tm_arrow_e02115714ea0d841af8163f21886e5c9))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,18-91,45)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e02115714ea0d841af8163f21886e5c9 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e02115714ea0d841af8163f21886e5c9 @u2)))
    :qid PulseCore.Preorder_pre_typing_Tm_arrow_e02115714ea0d841af8163f21886e5c9))
  :named PulseCore.Preorder_pre_typing_Tm_arrow_e02115714ea0d841af8163f21886e5c9))
; interpretation_Tm_arrow_e02115714ea0d841af8163f21886e5c9
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,18-91,45)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e02115714ea0d841af8163f21886e5c9 @u1))
     (and
      ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,18-91,45)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (Tm_refine_ca809090d81b823c36b53c45f1ef6e5a @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_e02115714ea0d841af8163f21886e5c9.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,18-91,45)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_e02115714ea0d841af8163f21886e5c9.2))
      ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(87,18-91,45)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_e02115714ea0d841af8163f21886e5c9.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e02115714ea0d841af8163f21886e5c9 @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_e02115714ea0d841af8163f21886e5c9))
  :named PulseCore.Preorder_interpretation_Tm_arrow_e02115714ea0d841af8163f21886e5c9))
(declare-fun PulseCore.Preorder.qhistory@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Universe))
   (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.qhistory@tok @u0) @x1) @x2) @x3)
       (PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.qhistory@tok @u0) @x1) @x2) @x3))
      :pattern ((PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3))
      :qid token_correspondence_PulseCore.Preorder.qhistory.1))
    :pattern ((PulseCore.Preorder.qhistory@tok @u0))
    :qid token_correspondence_PulseCore.Preorder.qhistory))
  :named token_correspondence_PulseCore.Preorder.qhistory))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Preorder.qhistory@tok @u0) (Tm_arrow_e02115714ea0d841af8163f21886e5c9 @u0))
    :pattern ((PulseCore.Preorder.qhistory@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.qhistory))
  :named function_token_typing_PulseCore.Preorder.qhistory))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(87,8-87,16); use=PulseCore.Preorder.fst(87,8-87,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (Tm_refine_ca809090d81b823c36b53c45f1ef6e5a @u0 @x1 @x2)))
     (HasType (PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((PulseCore.Preorder.qhistory @u0 @x1 @x2 @x3))
    :qid typing_PulseCore.Preorder.qhistory))
  :named typing_PulseCore.Preorder.qhistory))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.prop).
;   (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Nil? l) /\ ~(Cons? l && Nil? l.tl) /\ ~(Cons? l && Cons? l.tl) ==> Prims.l_False) /\
;   (~(Nil? l) ==>
;     ~(Cons? l && Nil? l.tl) ==>
;     (forall (b: a) (b: a) (b: Prims.list a). l == b :: b :: b ==> q b b ==> q << q \/ b :: b << l))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec qhistory’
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
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.prop))
       ;; def=Prims.fst(368,29-368,90); use=PulseCore.Preorder.fst(88,2-91,45)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(88,2-91,45)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(88,2-91,45)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(88,2-91,45)
      (and
       (implies
        ;; def=PulseCore.Preorder.fst(87,36-91,45); use=PulseCore.Preorder.fst(88,2-91,45)
        (and
         ;; def=PulseCore.Preorder.fst(87,36-87,37); use=PulseCore.Preorder.fst(88,8-88,9)
         (not
          ;; def=PulseCore.Preorder.fst(87,36-87,37); use=PulseCore.Preorder.fst(88,8-88,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___230
            x_47e2d90374303fe06b678b54e9ee6e13_1
            x_dc14ce883ac0a75f727e289c2b6a548b_3)))
         ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(88,2-91,45)
         (not
          ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(88,2-91,45)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___230
             x_47e2d90374303fe06b678b54e9ee6e13_1
             x_dc14ce883ac0a75f727e289c2b6a548b_3))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___230
             x_47e2d90374303fe06b678b54e9ee6e13_1
             (Prims.__proj__Cons__item__tl
              uu___230
              x_47e2d90374303fe06b678b54e9ee6e13_1
              x_dc14ce883ac0a75f727e289c2b6a548b_3)))))
         ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(88,2-91,45)
         (not
          ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(88,2-91,45)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___230
             x_47e2d90374303fe06b678b54e9ee6e13_1
             x_dc14ce883ac0a75f727e289c2b6a548b_3))
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___230
             x_47e2d90374303fe06b678b54e9ee6e13_1
             (Prims.__proj__Cons__item__tl
              uu___230
              x_47e2d90374303fe06b678b54e9ee6e13_1
              x_dc14ce883ac0a75f727e289c2b6a548b_3))))))
        label_1)
       (implies
        ;; def=Prims.fst(355,18-355,39); use=PulseCore.Preorder.fst(88,2-91,45)
        (and
         ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(88,2-91,45)
         (not
          ;; def=PulseCore.Preorder.fst(87,36-87,37); use=PulseCore.Preorder.fst(88,8-88,9)
          (BoxBool_proj_0
           (Prims.uu___is_Nil
            uu___230
            x_47e2d90374303fe06b678b54e9ee6e13_1
            x_dc14ce883ac0a75f727e289c2b6a548b_3)))
         ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(88,2-91,45)
         (not
          ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(88,2-91,45)
          (and
           (BoxBool_proj_0
            (Prims.uu___is_Cons
             uu___230
             x_47e2d90374303fe06b678b54e9ee6e13_1
             x_dc14ce883ac0a75f727e289c2b6a548b_3))
           (BoxBool_proj_0
            (Prims.uu___is_Nil
             uu___230
             x_47e2d90374303fe06b678b54e9ee6e13_1
             (Prims.__proj__Cons__item__tl
              uu___230
              x_47e2d90374303fe06b678b54e9ee6e13_1
              x_dc14ce883ac0a75f727e289c2b6a548b_3))))))
        ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(88,2-91,45)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_47e2d90374303fe06b678b54e9ee6e13_1)
           ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(88,2-91,45)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_47e2d90374303fe06b678b54e9ee6e13_1)
              ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(88,2-91,45)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___230 x_47e2d90374303fe06b678b54e9ee6e13_1))
                  ;; def=PulseCore.Preorder.fst(87,36-91,12); use=PulseCore.Preorder.fst(88,8-91,12)
                  (=
                   x_dc14ce883ac0a75f727e289c2b6a548b_3
                   (Prims.Cons
                    uu___230
                    x_47e2d90374303fe06b678b54e9ee6e13_1
                    @x1
                    (Prims.Cons uu___230 x_47e2d90374303fe06b678b54e9ee6e13_1 @x2 @x3)))
                  ;; def=PulseCore.Preorder.fst(91,16-91,23); use=PulseCore.Preorder.fst(91,16-91,23)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(91,16-91,23); use=PulseCore.Preorder.fst(91,16-91,23)
                   (ApplyTT (ApplyTT x_86ef843f7598450059585b0cbfc0454d_2 @x2) @x1)))
                 ;; def=PulseCore.Preorder.fst(87,21-91,45); use=PulseCore.Preorder.fst(91,38-91,45)
                 (or
                  label_2
                  ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(91,38-91,45)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(91,38-91,45)
                   (Prims.precedes
                    uu___230
                    uu___230
                    (FStar.Preorder.preorder uu___230 x_47e2d90374303fe06b678b54e9ee6e13_1)
                    (FStar.Preorder.preorder uu___230 x_47e2d90374303fe06b678b54e9ee6e13_1)
                    x_86ef843f7598450059585b0cbfc0454d_2
                    x_86ef843f7598450059585b0cbfc0454d_2))
                  ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(91,38-91,45)
                  (Valid
                   ;; def=PulseCore.Preorder.fst(88,2-91,45); use=PulseCore.Preorder.fst(91,38-91,45)
                   (Prims.precedes
                    uu___230
                    uu___230
                    (Prims.list uu___230 x_47e2d90374303fe06b678b54e9ee6e13_1)
                    (Prims.list uu___230 x_47e2d90374303fe06b678b54e9ee6e13_1)
                    (Prims.Cons uu___230 x_47e2d90374303fe06b678b54e9ee6e13_1 @x2 @x3)
                    x_dc14ce883ac0a75f727e289c2b6a548b_3))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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

; QUERY ID: (PulseCore.Preorder.qhistory, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Preorder.hist (Universe Term Term) Term)
(declare-fun PulseCore.Preorder.qhistory (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun PulseCore.Preorder.qhistory.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun Tm_refine_f001a15dbb3398df80eb881866d70917 (Universe Term Term) Term)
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
; refinement kinding
;;; Fact-ids: Name PulseCore.Preorder.hist; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(94,41-94,63); use=PulseCore.Preorder.fst(94,41-94,63)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f001a15dbb3398df80eb881866d70917 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f001a15dbb3398df80eb881866d70917))
  :named refinement_kinding_Tm_refine_f001a15dbb3398df80eb881866d70917))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___226 () Universe)
; a : Type (Type)
(declare-fun x_84b7ea8c2d1660067b3213e774a3d405_1 () Term)
; binder_x_84b7ea8c2d1660067b3213e774a3d405_1
;;; Fact-ids: 
(assert
 (! (HasType x_84b7ea8c2d1660067b3213e774a3d405_1 (Tm_type uu___226))
  :named binder_x_84b7ea8c2d1660067b3213e774a3d405_1))
; q : FStar.Preorder.preorder a (FStar.Preorder.preorder a)
(declare-fun x_5e689e9328e863c30968ba5baf872227_2 () Term)
; binder_x_5e689e9328e863c30968ba5baf872227_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_5e689e9328e863c30968ba5baf872227_2
   (FStar.Preorder.preorder uu___226 x_84b7ea8c2d1660067b3213e774a3d405_1))
  :named binder_x_5e689e9328e863c30968ba5baf872227_2))
; h0 : PulseCore.Preorder.hist q (PulseCore.Preorder.hist q)
(declare-fun x_f6232e31e1bb0977528f973eaeca5078_3 () Term)
; binder_x_f6232e31e1bb0977528f973eaeca5078_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_f6232e31e1bb0977528f973eaeca5078_3
   (PulseCore.Preorder.hist
    uu___226
    x_84b7ea8c2d1660067b3213e774a3d405_1
    x_5e689e9328e863c30968ba5baf872227_2))
  :named binder_x_f6232e31e1bb0977528f973eaeca5078_3))
; h1 : PulseCore.Preorder.hist q (PulseCore.Preorder.hist q)
(declare-fun x_f6232e31e1bb0977528f973eaeca5078_4 () Term)
; binder_x_f6232e31e1bb0977528f973eaeca5078_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_f6232e31e1bb0977528f973eaeca5078_4
   (PulseCore.Preorder.hist
    uu___226
    x_84b7ea8c2d1660067b3213e774a3d405_1
    x_5e689e9328e863c30968ba5baf872227_2))
  :named binder_x_f6232e31e1bb0977528f973eaeca5078_4))
(declare-fun Tm_refine_7a86581699bdfe9acdea1ad05dac9478 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(97,34-98,53); use=PulseCore.Preorder.fst(97,34-98,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_7a86581699bdfe9acdea1ad05dac9478 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_7a86581699bdfe9acdea1ad05dac9478 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_7a86581699bdfe9acdea1ad05dac9478))
  :named refinement_kinding_Tm_refine_7a86581699bdfe9acdea1ad05dac9478))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(97,34-98,53); use=PulseCore.Preorder.fst(97,34-98,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a86581699bdfe9acdea1ad05dac9478 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 (PulseCore.Preorder.hist @u2 @x3 @x4))
      ;; def=PulseCore.Preorder.fst(97,34-98,53); use=PulseCore.Preorder.fst(97,34-98,53)
      ;; def=PulseCore.Preorder.fst(97,34-98,53); use=PulseCore.Preorder.fst(97,34-98,53)
      (or
       ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,2-98,53)
       (Valid
        ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,2-98,53)
        (Prims.precedes
         @u2
         @u2
         (FStar.Preorder.preorder @u2 @x3)
         (FStar.Preorder.preorder @u2 x_84b7ea8c2d1660067b3213e774a3d405_1)
         @x4
         x_5e689e9328e863c30968ba5baf872227_2))
       ;; def=PulseCore.Preorder.fst(97,34-98,53); use=PulseCore.Preorder.fst(97,34-98,53)
       (and
        ;; def=PulseCore.Preorder.fst(97,34-97,35); use=PulseCore.Preorder.fst(97,34-97,35)
        (Valid
         ;; def=PulseCore.Preorder.fst(97,34-97,35); use=PulseCore.Preorder.fst(97,34-97,35)
         (Prims.op_Equals_Equals_Equals
          @u2
          (FStar.Preorder.preorder @u2 @x3)
          (FStar.Preorder.preorder @u2 x_84b7ea8c2d1660067b3213e774a3d405_1)
          @x4
          x_5e689e9328e863c30968ba5baf872227_2))
        ;; def=PulseCore.Preorder.fst(97,49-98,53); use=PulseCore.Preorder.fst(97,49-98,53)
        (or
         ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,2-98,53)
         (Valid
          ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,2-98,53)
          (Prims.precedes
           @u2
           @u2
           (PulseCore.Preorder.hist @u2 @x3 @x4)
           (PulseCore.Preorder.hist
            @u2
            x_84b7ea8c2d1660067b3213e774a3d405_1
            x_5e689e9328e863c30968ba5baf872227_2)
           @x5
           x_f6232e31e1bb0977528f973eaeca5078_3))
         ;; def=PulseCore.Preorder.fst(97,49-98,53); use=PulseCore.Preorder.fst(97,49-98,53)
         (and
          ;; def=PulseCore.Preorder.fst(97,49-97,51); use=PulseCore.Preorder.fst(97,49-97,51)
          (Valid
           ;; def=PulseCore.Preorder.fst(97,49-97,51); use=PulseCore.Preorder.fst(97,49-97,51)
           (Prims.op_Equals_Equals_Equals
            @u2
            (PulseCore.Preorder.hist @u2 @x3 @x4)
            (PulseCore.Preorder.hist
             @u2
             x_84b7ea8c2d1660067b3213e774a3d405_1
             x_5e689e9328e863c30968ba5baf872227_2)
            @x5
            x_f6232e31e1bb0977528f973eaeca5078_3))
          ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,2-98,53)
          (Valid
           ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,2-98,53)
           (Prims.precedes
            @u2
            @u2
            (PulseCore.Preorder.hist @u2 @x3 @x4)
            (PulseCore.Preorder.hist
             @u2
             x_84b7ea8c2d1660067b3213e774a3d405_1
             x_5e689e9328e863c30968ba5baf872227_2)
            @x1
            x_f6232e31e1bb0977528f973eaeca5078_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a86581699bdfe9acdea1ad05dac9478 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_7a86581699bdfe9acdea1ad05dac9478))
  :named refinement_interpretation_Tm_refine_7a86581699bdfe9acdea1ad05dac9478))
; haseq for Tm_refine_7a86581699bdfe9acdea1ad05dac9478
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(97,34-98,53); use=PulseCore.Preorder.fst(97,34-98,53)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_7a86581699bdfe9acdea1ad05dac9478 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 (PulseCore.Preorder.hist @u0 @x1 @x2))))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_7a86581699bdfe9acdea1ad05dac9478 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_7a86581699bdfe9acdea1ad05dac9478))
  :named haseqTm_refine_7a86581699bdfe9acdea1ad05dac9478))
(declare-fun PulseCore.Preorder.extends_ (Universe Term Term Term Term) Term)

; h0: hist q -> h1: hist q {q << q \/ q === q /\ (h0 << h0 \/ h0 === h0 /\ h1 << h1)} -> prop
(declare-fun Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc (Universe) Term)
; kinding_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(97,22-98,53); use=PulseCore.Preorder.fst(97,22-98,53)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc))
  :named kinding_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(97,22-98,53); use=PulseCore.Preorder.fst(97,22-98,53)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc @u2)))
    :qid PulseCore.Preorder_pre_typing_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc))
  :named PulseCore.Preorder_pre_typing_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc))
; interpretation_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(97,22-98,53); use=PulseCore.Preorder.fst(97,22-98,53)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc @u1))
     (and
      ;; def=PulseCore.Preorder.fst(97,22-98,53); use=PulseCore.Preorder.fst(97,22-98,53)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3))
          (HasType @x5 (Tm_refine_7a86581699bdfe9acdea1ad05dac9478 @u1 @x2 @x3 @x4)))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc.1))
      (IsTotFun @x0)
      ;; def=PulseCore.Preorder.fst(97,22-98,53); use=PulseCore.Preorder.fst(97,22-98,53)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc.2))
      ;; def=PulseCore.Preorder.fst(97,22-98,53); use=PulseCore.Preorder.fst(97,22-98,53)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (FStar.Preorder.preorder @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc.3))
      ;; def=PulseCore.Preorder.fst(97,22-98,53); use=PulseCore.Preorder.fst(97,22-98,53)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (FStar.Preorder.preorder @u1 @x2))
          (HasType @x4 (PulseCore.Preorder.hist @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid PulseCore.Preorder_interpretation_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc @u1)))
    :qid PulseCore.Preorder_interpretation_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc))
  :named PulseCore.Preorder_interpretation_Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc))
(declare-fun PulseCore.Preorder.extends_@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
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
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Preorder.extends_@tok @u0) (Tm_arrow_afc60a21f49827bcc8fa8199aa3398cc @u0))
    :pattern ((PulseCore.Preorder.extends_@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.extends_))
  :named function_token_typing_PulseCore.Preorder.extends_))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (FStar.Preorder.preorder @u0 @x1))
      (HasType @x3 (PulseCore.Preorder.hist @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_7a86581699bdfe9acdea1ad05dac9478 @u0 @x1 @x2 @x3)))
     (HasType (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4) Prims.prop))
    :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
    :qid typing_PulseCore.Preorder.extends_))
  :named typing_PulseCore.Preorder.extends_))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : ~(h0 == h1) ==>
; Cons? h0 ==>
; (PulseCore.Preorder.qhistory q h0 ==> Cons? h0) /\
; (forall (any_result: PulseCore.Preorder.hist q).
;     h0 == any_result ==>
;     (forall (any_result: Prims.list a).
;         h0.tl == any_result ==>
;         PulseCore.Preorder.qhistory q h0.tl /\
;         (forall (return_val: PulseCore.Preorder.hist q).
;             return_val == h0.tl ==>
;             h0.tl == return_val ==> q << q \/ (h0.tl << h0 \/ h0.tl === h0 /\ h1 << h1))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec extends'’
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
    ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(98,2-98,53)
    (and
     ;; def=PulseCore.Preorder.fst(98,2-98,10); use=PulseCore.Preorder.fst(98,2-98,10)
     (not
      ;; def=PulseCore.Preorder.fst(98,2-98,10); use=PulseCore.Preorder.fst(98,2-98,10)
      (= x_f6232e31e1bb0977528f973eaeca5078_3 x_f6232e31e1bb0977528f973eaeca5078_4))
     ;; def=PulseCore.Preorder.fst(98,15-98,23); use=PulseCore.Preorder.fst(98,15-98,23)
     (BoxBool_proj_0
      (Prims.uu___is_Cons
       uu___226
       x_84b7ea8c2d1660067b3213e774a3d405_1
       x_f6232e31e1bb0977528f973eaeca5078_3)))
    ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(98,14-98,53)
    (and
     (implies
      ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(98,46-98,48)
      (Valid
       ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(98,46-98,48)
       (PulseCore.Preorder.qhistory
        uu___226
        x_84b7ea8c2d1660067b3213e774a3d405_1
        x_5e689e9328e863c30968ba5baf872227_2
        x_f6232e31e1bb0977528f973eaeca5078_3))
      ;; def=Prims.fst(578,4-578,8); use=PulseCore.Preorder.fst(98,46-98,48)
      (or
       label_1
       ;; def=Prims.fst(578,4-578,8); use=PulseCore.Preorder.fst(98,46-98,48)
       (BoxBool_proj_0
        (Prims.uu___is_Cons
         uu___226
         x_84b7ea8c2d1660067b3213e774a3d405_1
         x_f6232e31e1bb0977528f973eaeca5078_3))))
     ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(98,14-98,53)
     (forall ((@x0 Term))
      (! (implies
        (and
         (HasType
          @x0
          (PulseCore.Preorder.hist
           uu___226
           x_84b7ea8c2d1660067b3213e774a3d405_1
           x_5e689e9328e863c30968ba5baf872227_2))
         ;; def=Prims.fst(578,4-578,8); use=PulseCore.Preorder.fst(98,14-98,53)
         (= x_f6232e31e1bb0977528f973eaeca5078_3 @x0))
        ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(98,14-98,53)
        (forall ((@x1 Term))
         (! (implies
           (and
            (HasType @x1 (Prims.list uu___226 x_84b7ea8c2d1660067b3213e774a3d405_1))
            ;; def=PulseCore.Preorder.fst(97,55-98,49); use=PulseCore.Preorder.fst(98,14-98,53)
            (=
             (Prims.__proj__Cons__item__tl
              uu___226
              x_84b7ea8c2d1660067b3213e774a3d405_1
              x_f6232e31e1bb0977528f973eaeca5078_3)
             @x1))
           ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(98,14-98,53)
           (and
            ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(98,36-98,49)
            (or
             label_2
             ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(98,36-98,49)
             (Valid
              ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(98,36-98,49)
              (PulseCore.Preorder.qhistory
               uu___226
               x_84b7ea8c2d1660067b3213e774a3d405_1
               x_5e689e9328e863c30968ba5baf872227_2
               (Prims.__proj__Cons__item__tl
                uu___226
                x_84b7ea8c2d1660067b3213e774a3d405_1
                x_f6232e31e1bb0977528f973eaeca5078_3))))
            ;; def=Prims.fst(322,2-322,58); use=PulseCore.Preorder.fst(98,14-98,53)
            (forall ((@x2 Term))
             (! (implies
               (and
                (HasType
                 @x2
                 (PulseCore.Preorder.hist
                  uu___226
                  x_84b7ea8c2d1660067b3213e774a3d405_1
                  x_5e689e9328e863c30968ba5baf872227_2))
                ;; def=Prims.fst(322,26-322,41); use=PulseCore.Preorder.fst(98,14-98,53)
                (=
                 @x2
                 (Prims.__proj__Cons__item__tl
                  uu___226
                  x_84b7ea8c2d1660067b3213e774a3d405_1
                  x_f6232e31e1bb0977528f973eaeca5078_3))
                ;; def=PulseCore.Preorder.fst(97,49-98,49); use=PulseCore.Preorder.fst(98,14-98,53)
                (=
                 (Prims.__proj__Cons__item__tl
                  uu___226
                  x_84b7ea8c2d1660067b3213e774a3d405_1
                  x_f6232e31e1bb0977528f973eaeca5078_3)
                 @x2))
               ;; def=PulseCore.Preorder.fst(97,34-98,53); use=PulseCore.Preorder.fst(98,50-98,52)
               (or
                label_3
                ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,50-98,52)
                (Valid
                 ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,50-98,52)
                 (Prims.precedes
                  uu___226
                  uu___226
                  (FStar.Preorder.preorder uu___226 x_84b7ea8c2d1660067b3213e774a3d405_1)
                  (FStar.Preorder.preorder uu___226 x_84b7ea8c2d1660067b3213e774a3d405_1)
                  x_5e689e9328e863c30968ba5baf872227_2
                  x_5e689e9328e863c30968ba5baf872227_2))
                ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,50-98,52)
                (Valid
                 ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,50-98,52)
                 (Prims.precedes
                  uu___226
                  uu___226
                  (PulseCore.Preorder.hist
                   uu___226
                   x_84b7ea8c2d1660067b3213e774a3d405_1
                   x_5e689e9328e863c30968ba5baf872227_2)
                  (PulseCore.Preorder.hist
                   uu___226
                   x_84b7ea8c2d1660067b3213e774a3d405_1
                   x_5e689e9328e863c30968ba5baf872227_2)
                  (Prims.__proj__Cons__item__tl
                   uu___226
                   x_84b7ea8c2d1660067b3213e774a3d405_1
                   x_f6232e31e1bb0977528f973eaeca5078_3)
                  x_f6232e31e1bb0977528f973eaeca5078_3))
                ;; def=PulseCore.Preorder.fst(97,49-98,53); use=PulseCore.Preorder.fst(98,50-98,52)
                (and
                 ;; def=PulseCore.Preorder.fst(97,49-97,51); use=PulseCore.Preorder.fst(98,50-98,52)
                 (Valid
                  ;; def=PulseCore.Preorder.fst(97,49-97,51); use=PulseCore.Preorder.fst(98,50-98,52)
                  (Prims.op_Equals_Equals_Equals
                   uu___226
                   (PulseCore.Preorder.hist
                    uu___226
                    x_84b7ea8c2d1660067b3213e774a3d405_1
                    x_5e689e9328e863c30968ba5baf872227_2)
                   (PulseCore.Preorder.hist
                    uu___226
                    x_84b7ea8c2d1660067b3213e774a3d405_1
                    x_5e689e9328e863c30968ba5baf872227_2)
                   (Prims.__proj__Cons__item__tl
                    uu___226
                    x_84b7ea8c2d1660067b3213e774a3d405_1
                    x_f6232e31e1bb0977528f973eaeca5078_3)
                   x_f6232e31e1bb0977528f973eaeca5078_3))
                 ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,50-98,52)
                 (Valid
                  ;; def=PulseCore.Preorder.fst(98,2-98,53); use=PulseCore.Preorder.fst(98,50-98,52)
                  (Prims.precedes
                   uu___226
                   uu___226
                   (PulseCore.Preorder.hist
                    uu___226
                    x_84b7ea8c2d1660067b3213e774a3d405_1
                    x_5e689e9328e863c30968ba5baf872227_2)
                   (PulseCore.Preorder.hist
                    uu___226
                    x_84b7ea8c2d1660067b3213e774a3d405_1
                    x_5e689e9328e863c30968ba5baf872227_2)
                   x_f6232e31e1bb0977528f973eaeca5078_4
                   x_f6232e31e1bb0977528f973eaeca5078_4)))))
              :qid @query.2))))
          :qid @query.1)))
       :qid @query)))))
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

; QUERY ID: (PulseCore.Preorder.extends', 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.l_or (Term Term) Term)
(declare-fun PulseCore.Preorder.extends_ (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun PulseCore.Preorder.extends_.fuel_instrumented (Fuel Universe Term Term Term Term) Term)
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
; \/ interpretation
;;; Fact-ids: Name Prims.l_or; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (or (Valid @x0) (Valid @x1)) (Valid (Prims.l_or @x0 @x1)))
    :pattern ((Prims.l_or @x0 @x1))
    :qid l_or-interp))
  :named l_or-interp))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___634 () Universe)
; a : Type (Type)
(declare-fun x_476d3fd89c9052832075ada80bc9b3e0_1 () Term)
; binder_x_476d3fd89c9052832075ada80bc9b3e0_1
;;; Fact-ids: 
(assert
 (! (HasType x_476d3fd89c9052832075ada80bc9b3e0_1 (Tm_type uu___634))
  :named binder_x_476d3fd89c9052832075ada80bc9b3e0_1))
; q : FStar.Preorder.preorder a (FStar.Preorder.preorder a)
(declare-fun x_e5da78dca8f53c9dc7c7493a5bd418f6_2 () Term)
; binder_x_e5da78dca8f53c9dc7c7493a5bd418f6_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_e5da78dca8f53c9dc7c7493a5bd418f6_2
   (FStar.Preorder.preorder uu___634 x_476d3fd89c9052832075ada80bc9b3e0_1))
  :named binder_x_e5da78dca8f53c9dc7c7493a5bd418f6_2))
; x : PulseCore.Preorder.hist q (PulseCore.Preorder.hist q)
(declare-fun x_eabe4136dd61a419fda6d80ee4819d72_3 () Term)
; binder_x_eabe4136dd61a419fda6d80ee4819d72_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_eabe4136dd61a419fda6d80ee4819d72_3
   (PulseCore.Preorder.hist
    uu___634
    x_476d3fd89c9052832075ada80bc9b3e0_1
    x_e5da78dca8f53c9dc7c7493a5bd418f6_2))
  :named binder_x_eabe4136dd61a419fda6d80ee4819d72_3))
; y : PulseCore.Preorder.hist q (PulseCore.Preorder.hist q)
(declare-fun x_eabe4136dd61a419fda6d80ee4819d72_4 () Term)
; binder_x_eabe4136dd61a419fda6d80ee4819d72_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_eabe4136dd61a419fda6d80ee4819d72_4
   (PulseCore.Preorder.hist
    uu___634
    x_476d3fd89c9052832075ada80bc9b3e0_1
    x_e5da78dca8f53c9dc7c7493a5bd418f6_2))
  :named binder_x_eabe4136dd61a419fda6d80ee4819d72_4))
; z : PulseCore.Preorder.hist q (PulseCore.Preorder.hist q)
(declare-fun x_eabe4136dd61a419fda6d80ee4819d72_5 () Term)
; binder_x_eabe4136dd61a419fda6d80ee4819d72_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_eabe4136dd61a419fda6d80ee4819d72_5
   (PulseCore.Preorder.hist
    uu___634
    x_476d3fd89c9052832075ada80bc9b3e0_1
    x_e5da78dca8f53c9dc7c7493a5bd418f6_2))
  :named binder_x_eabe4136dd61a419fda6d80ee4819d72_5))
; Uninterpreted function symbol for impure function
(declare-fun PulseCore.Preorder.extends_trans (Universe Term Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun PulseCore.Preorder.extends_trans@tok (Universe) Term)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       (PulseCore.Preorder.extends' x y /\ PulseCore.Preorder.extends' y z ==>
;         PulseCore.Preorder.extends' x z) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Nil? x) /\ ~(Cons? x) ==> Prims.l_False) /\
;       (x == [] ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Nil? x) ==>
;         (forall (b: a) (b: Prims.list a).
;             x == b :: b ==>
;             PulseCore.Preorder.qhistory q b /\
;             (forall (any_result: Prims.list a).
;                 b == any_result ==>
;                 (q << q \/ (b << x \/ b === x /\ (y << y \/ z << z))) /\
;                 (forall (any_result: PulseCore.Preorder.hist q).
;                     z == any_result ==>
;                     (forall (pure_result: Prims.unit).
;                         (PulseCore.Preorder.extends' b y /\ PulseCore.Preorder.extends' y z ==>
;                           PulseCore.Preorder.extends' b z) ==>
;                         k pure_result))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec extends_trans’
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
   ;; def=PulseCore.Preorder.fst(105,4-107,35); use=PulseCore.Preorder.fst(105,4-107,35)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(105,4-107,35)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           (implies
            ;; def=PulseCore.Preorder.fst(102,11-102,43); use=PulseCore.Preorder.fst(105,4-107,35)
            (and
             ;; def=PulseCore.Preorder.fst(102,11-102,25); use=PulseCore.Preorder.fst(105,4-107,35)
             (Valid
              ;; def=PulseCore.Preorder.fst(102,11-102,25); use=PulseCore.Preorder.fst(105,4-107,35)
              (PulseCore.Preorder.extends_
               uu___634
               x_476d3fd89c9052832075ada80bc9b3e0_1
               x_e5da78dca8f53c9dc7c7493a5bd418f6_2
               x_eabe4136dd61a419fda6d80ee4819d72_3
               x_eabe4136dd61a419fda6d80ee4819d72_4))
             ;; def=PulseCore.Preorder.fst(102,29-102,43); use=PulseCore.Preorder.fst(105,4-107,35)
             (Valid
              ;; def=PulseCore.Preorder.fst(102,29-102,43); use=PulseCore.Preorder.fst(105,4-107,35)
              (PulseCore.Preorder.extends_
               uu___634
               x_476d3fd89c9052832075ada80bc9b3e0_1
               x_e5da78dca8f53c9dc7c7493a5bd418f6_2
               x_eabe4136dd61a419fda6d80ee4819d72_4
               x_eabe4136dd61a419fda6d80ee4819d72_5)))
            ;; def=PulseCore.Preorder.fst(102,48-102,62); use=PulseCore.Preorder.fst(105,4-107,35)
            (or
             label_2
             ;; def=PulseCore.Preorder.fst(102,48-102,62); use=PulseCore.Preorder.fst(105,4-107,35)
             (Valid
              ;; def=PulseCore.Preorder.fst(102,48-102,62); use=PulseCore.Preorder.fst(105,4-107,35)
              (PulseCore.Preorder.extends_
               uu___634
               x_476d3fd89c9052832075ada80bc9b3e0_1
               x_e5da78dca8f53c9dc7c7493a5bd418f6_2
               x_eabe4136dd61a419fda6d80ee4819d72_3
               x_eabe4136dd61a419fda6d80ee4819d72_5)))))
          ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(105,4-107,35)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(105,4-107,35)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(105,4-107,35)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(105,4-107,35)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=PulseCore.Preorder.fst(105,4-107,35)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=PulseCore.Preorder.fst(105,4-107,35)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=PulseCore.Preorder.fst(105,4-107,35)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=PulseCore.Preorder.fst(105,4-107,35)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(105,4-107,35)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=PulseCore.Preorder.fst(105,4-107,35)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(105,4-107,35)
         (and
          (implies
           ;; def=PulseCore.Preorder.fst(101,42-101,43); use=PulseCore.Preorder.fst(105,10-105,11)
           (and
            ;; def=PulseCore.Preorder.fst(101,42-101,43); use=PulseCore.Preorder.fst(105,10-105,11)
            (not
             ;; def=PulseCore.Preorder.fst(101,42-101,43); use=PulseCore.Preorder.fst(105,10-105,11)
             (BoxBool_proj_0
              (Prims.uu___is_Nil
               uu___634
               x_476d3fd89c9052832075ada80bc9b3e0_1
               x_eabe4136dd61a419fda6d80ee4819d72_3)))
            ;; def=PulseCore.Preorder.fst(101,42-101,43); use=PulseCore.Preorder.fst(105,10-105,11)
            (not
             ;; def=PulseCore.Preorder.fst(101,42-101,43); use=PulseCore.Preorder.fst(105,10-105,11)
             (BoxBool_proj_0
              (Prims.uu___is_Cons
               uu___634
               x_476d3fd89c9052832075ada80bc9b3e0_1
               x_eabe4136dd61a419fda6d80ee4819d72_3))))
           label_3)
          (implies
           ;; def=PulseCore.Preorder.fst(101,42-106,8); use=PulseCore.Preorder.fst(105,10-106,8)
           (=
            x_eabe4136dd61a419fda6d80ee4819d72_3
            (Prims.Nil uu___634 x_476d3fd89c9052832075ada80bc9b3e0_1))
           ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(105,4-107,35)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(105,4-107,35)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=PulseCore.Preorder.fst(105,4-107,35)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=PulseCore.Preorder.fst(105,4-107,35)
           (not
            ;; def=PulseCore.Preorder.fst(101,42-101,43); use=PulseCore.Preorder.fst(105,10-105,11)
            (BoxBool_proj_0
             (Prims.uu___is_Nil
              uu___634
              x_476d3fd89c9052832075ada80bc9b3e0_1
              x_eabe4136dd61a419fda6d80ee4819d72_3)))
           ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(105,4-107,35)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_476d3fd89c9052832075ada80bc9b3e0_1)
              ;; def=Prims.fst(381,28-381,49); use=PulseCore.Preorder.fst(105,4-107,35)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType @x3 (Prims.list uu___634 x_476d3fd89c9052832075ada80bc9b3e0_1))
                  ;; def=PulseCore.Preorder.fst(101,42-107,11); use=PulseCore.Preorder.fst(105,10-107,11)
                  (=
                   x_eabe4136dd61a419fda6d80ee4819d72_3
                   (Prims.Cons uu___634 x_476d3fd89c9052832075ada80bc9b3e0_1 @x2 @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(105,4-107,35)
                 (and
                  ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(107,29-107,31)
                  (or
                   label_4
                   ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(107,29-107,31)
                   (Valid
                    ;; def=PulseCore.Preorder.fst(94,50-94,62); use=PulseCore.Preorder.fst(107,29-107,31)
                    (PulseCore.Preorder.qhistory
                     uu___634
                     x_476d3fd89c9052832075ada80bc9b3e0_1
                     x_e5da78dca8f53c9dc7c7493a5bd418f6_2
                     @x3)))
                  ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(105,4-107,35)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType @x4 (Prims.list uu___634 x_476d3fd89c9052832075ada80bc9b3e0_1))
                      ;; def=PulseCore.Preorder.fst(101,42-107,11); use=PulseCore.Preorder.fst(105,4-107,35)
                      (= @x3 @x4))
                     ;; def=Prims.fst(427,77-427,89); use=PulseCore.Preorder.fst(105,4-107,35)
                     (and
                      ;; def=PulseCore.Preorder.fst(101,27-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                      (or
                       label_5
                       ;; def=PulseCore.Preorder.fst(105,4-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                       (Valid
                        ;; def=PulseCore.Preorder.fst(105,4-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                        (Prims.precedes
                         uu___634
                         uu___634
                         (FStar.Preorder.preorder uu___634 x_476d3fd89c9052832075ada80bc9b3e0_1)
                         (FStar.Preorder.preorder uu___634 x_476d3fd89c9052832075ada80bc9b3e0_1)
                         x_e5da78dca8f53c9dc7c7493a5bd418f6_2
                         x_e5da78dca8f53c9dc7c7493a5bd418f6_2))
                       ;; def=PulseCore.Preorder.fst(105,4-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                       (Valid
                        ;; def=PulseCore.Preorder.fst(105,4-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                        (Prims.precedes
                         uu___634
                         uu___634
                         (PulseCore.Preorder.hist
                          uu___634
                          x_476d3fd89c9052832075ada80bc9b3e0_1
                          x_e5da78dca8f53c9dc7c7493a5bd418f6_2)
                         (PulseCore.Preorder.hist
                          uu___634
                          x_476d3fd89c9052832075ada80bc9b3e0_1
                          x_e5da78dca8f53c9dc7c7493a5bd418f6_2)
                         @x3
                         x_eabe4136dd61a419fda6d80ee4819d72_3))
                       ;; def=PulseCore.Preorder.fst(101,42-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                       (and
                        ;; def=PulseCore.Preorder.fst(101,42-101,43); use=PulseCore.Preorder.fst(107,34-107,35)
                        (Valid
                         ;; def=PulseCore.Preorder.fst(101,42-101,43); use=PulseCore.Preorder.fst(107,34-107,35)
                         (Prims.op_Equals_Equals_Equals
                          uu___634
                          (PulseCore.Preorder.hist
                           uu___634
                           x_476d3fd89c9052832075ada80bc9b3e0_1
                           x_e5da78dca8f53c9dc7c7493a5bd418f6_2)
                          (PulseCore.Preorder.hist
                           uu___634
                           x_476d3fd89c9052832075ada80bc9b3e0_1
                           x_e5da78dca8f53c9dc7c7493a5bd418f6_2)
                          @x3
                          x_eabe4136dd61a419fda6d80ee4819d72_3))
                        ;; def=PulseCore.Preorder.fst(101,44-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                        (or
                         ;; def=PulseCore.Preorder.fst(105,4-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                         (Valid
                          ;; def=PulseCore.Preorder.fst(105,4-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                          (Prims.precedes
                           uu___634
                           uu___634
                           (PulseCore.Preorder.hist
                            uu___634
                            x_476d3fd89c9052832075ada80bc9b3e0_1
                            x_e5da78dca8f53c9dc7c7493a5bd418f6_2)
                           (PulseCore.Preorder.hist
                            uu___634
                            x_476d3fd89c9052832075ada80bc9b3e0_1
                            x_e5da78dca8f53c9dc7c7493a5bd418f6_2)
                           x_eabe4136dd61a419fda6d80ee4819d72_4
                           x_eabe4136dd61a419fda6d80ee4819d72_4))
                         ;; def=PulseCore.Preorder.fst(105,4-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                         (Valid
                          ;; def=PulseCore.Preorder.fst(105,4-107,35); use=PulseCore.Preorder.fst(107,34-107,35)
                          (Prims.precedes
                           uu___634
                           uu___634
                           (PulseCore.Preorder.hist
                            uu___634
                            x_476d3fd89c9052832075ada80bc9b3e0_1
                            x_e5da78dca8f53c9dc7c7493a5bd418f6_2)
                           (PulseCore.Preorder.hist
                            uu___634
                            x_476d3fd89c9052832075ada80bc9b3e0_1
                            x_e5da78dca8f53c9dc7c7493a5bd418f6_2)
                           x_eabe4136dd61a419fda6d80ee4819d72_5
                           x_eabe4136dd61a419fda6d80ee4819d72_5)))))
                      ;; def=Prims.fst(419,66-419,102); use=PulseCore.Preorder.fst(105,4-107,35)
                      (forall ((@x5 Term))
                       (! (implies
                         (and
                          (HasType
                           @x5
                           (PulseCore.Preorder.hist
                            uu___634
                            x_476d3fd89c9052832075ada80bc9b3e0_1
                            x_e5da78dca8f53c9dc7c7493a5bd418f6_2))
                          ;; def=PulseCore.Preorder.fst(101,46-101,47); use=PulseCore.Preorder.fst(105,4-107,35)
                          (= x_eabe4136dd61a419fda6d80ee4819d72_5 @x5))
                         ;; def=Prims.fst(409,36-409,97); use=PulseCore.Preorder.fst(107,15-107,28)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=PulseCore.Preorder.fst(102,10-102,63); use=PulseCore.Preorder.fst(107,15-107,28)
                             (implies
                              ;; def=PulseCore.Preorder.fst(102,11-102,43); use=PulseCore.Preorder.fst(107,15-107,28)
                              (and
                               ;; def=PulseCore.Preorder.fst(102,11-102,25); use=PulseCore.Preorder.fst(107,15-107,28)
                               (Valid
                                ;; def=PulseCore.Preorder.fst(102,11-102,25); use=PulseCore.Preorder.fst(107,15-107,28)
                                (PulseCore.Preorder.extends_
                                 uu___634
                                 x_476d3fd89c9052832075ada80bc9b3e0_1
                                 x_e5da78dca8f53c9dc7c7493a5bd418f6_2
                                 @x3
                                 x_eabe4136dd61a419fda6d80ee4819d72_4))
                               ;; def=PulseCore.Preorder.fst(102,29-102,43); use=PulseCore.Preorder.fst(107,15-107,28)
                               (Valid
                                ;; def=PulseCore.Preorder.fst(102,29-102,43); use=PulseCore.Preorder.fst(107,15-107,28)
                                (PulseCore.Preorder.extends_
                                 uu___634
                                 x_476d3fd89c9052832075ada80bc9b3e0_1
                                 x_e5da78dca8f53c9dc7c7493a5bd418f6_2
                                 x_eabe4136dd61a419fda6d80ee4819d72_4
                                 x_eabe4136dd61a419fda6d80ee4819d72_5)))
                              ;; def=PulseCore.Preorder.fst(102,48-102,62); use=PulseCore.Preorder.fst(107,15-107,28)
                              (Valid
                               ;; def=PulseCore.Preorder.fst(102,48-102,62); use=PulseCore.Preorder.fst(107,15-107,28)
                               (PulseCore.Preorder.extends_
                                uu___634
                                x_476d3fd89c9052832075ada80bc9b3e0_1
                                x_e5da78dca8f53c9dc7c7493a5bd418f6_2
                                @x3
                                x_eabe4136dd61a419fda6d80ee4819d72_5))))
                            ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(107,15-107,28)
                            (Valid
                             ;; def=Prims.fst(409,83-409,96); use=PulseCore.Preorder.fst(107,15-107,28)
                             (ApplyTT @x1 @x6)))
                           :qid @query.9)))
                        :qid @query.8))))
                    :qid @query.7))))
                :qid @query.6)))
             :qid @query.5)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (PulseCore.Preorder.extends_trans, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun PulseCore.Preorder.extends_@tok (Universe) Term)
; h0: hist q -> h1: hist q -> prop
(declare-fun Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 (Universe) Term)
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
; function token typing
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,8-97,16); use=PulseCore.Preorder.fst(97,8-97,16)
  (forall ((@u0 Universe))
   (! (HasType (PulseCore.Preorder.extends_@tok @u0) (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0))
    :pattern ((PulseCore.Preorder.extends_@tok @u0))
    :qid function_token_typing_PulseCore.Preorder.extends_))
  :named function_token_typing_PulseCore.Preorder.extends_))
; kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43
;;; Fact-ids: Name PulseCore.Preorder.extends'; Namespace PulseCore.Preorder
(assert
 (! ;; def=PulseCore.Preorder.fst(97,22-97,61); use=PulseCore.Preorder.fst(97,22-98,26)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
  :named kinding_Tm_arrow_45a72f2f642af9b1ae170d0bbc53ac43))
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
(push) ;; push{1
; universe local constant
(declare-fun a () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4)
     (ApplyTT (ApplyTT (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok @u0) @x1) @x2) @x3) @x4))
    :pattern ((PulseCore.Preorder.extends_ @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_bbf5edc99703ebf38b8c9d0c01a9ce43))
  :named @kick_partial_app_bbf5edc99703ebf38b8c9d0c01a9ce43))
; Encoding query formula : forall (a: Type) (q: FStar.Preorder.preorder a).
;   (* - Could not prove post-condition *) FStar.Preorder.preorder_rel PulseCore.Preorder.extends'
; Context: While encoding a query
; While typechecking the top-level declaration ‘let extends’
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
      (and (HasType @x0 (Tm_type a)) (HasType @x1 (FStar.Preorder.preorder a @x0)))
      ;; def=FStar.Preorder.fst(33,40-33,56); use=PulseCore.Preorder.fst(110,65-110,73)
      (or
       label_1
       ;; def=FStar.Preorder.fst(33,40-33,56); use=PulseCore.Preorder.fst(110,65-110,73)
       (Valid
        ;; def=FStar.Preorder.fst(33,40-33,56); use=PulseCore.Preorder.fst(110,65-110,73)
        (FStar.Preorder.preorder_rel
         a
         (PulseCore.Preorder.hist a @x0 @x1)
         (ApplyTT (ApplyTT (PulseCore.Preorder.extends_@tok a) @x0) @x1)))))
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

; QUERY ID: (PulseCore.Preorder.extends, 1)
; STATUS: unsat
