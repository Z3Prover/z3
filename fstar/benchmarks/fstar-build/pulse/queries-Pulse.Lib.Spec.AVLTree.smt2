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
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
; Constructor
(declare-fun Pulse.Lib.Spec.AVLTree.Leaf (Universe Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Leaf_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Leaf_@a (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Spec.AVLTree.Node (Universe Term Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Node_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Node_@a (Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Node_@data (Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Node_@left (Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Node_@right (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Spec.AVLTree.tree (Universe Term) Term)
; token
(declare-fun Pulse.Lib.Spec.AVLTree.tree@tok (Universe) Term)
; Discriminator definition
(define-fun is-Pulse.Lib.Spec.AVLTree.Leaf ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 127)
  (=
   __@x0
   (Pulse.Lib.Spec.AVLTree.Leaf
    (Pulse.Lib.Spec.AVLTree.Leaf_@0 __@x0)
    (Pulse.Lib.Spec.AVLTree.Leaf_@a __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Spec.AVLTree.Node ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 132)
  (=
   __@x0
   (Pulse.Lib.Spec.AVLTree.Node
    (Pulse.Lib.Spec.AVLTree.Node_@0 __@x0)
    (Pulse.Lib.Spec.AVLTree.Node_@a __@x0)
    (Pulse.Lib.Spec.AVLTree.Node_@data __@x0)
    (Pulse.Lib.Spec.AVLTree.Node_@left __@x0)
    (Pulse.Lib.Spec.AVLTree.Node_@right __@x0)))))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 127 (Term_constr_id (Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1))
    :qid constructor_distinct_Pulse.Lib.Spec.AVLTree.Leaf))
  :named constructor_distinct_Pulse.Lib.Spec.AVLTree.Leaf))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 132 (Term_constr_id (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_Pulse.Lib.Spec.AVLTree.Node))
  :named constructor_distinct_Pulse.Lib.Spec.AVLTree.Node))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9); use=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 120 (Term_constr_id (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
    :qid constructor_distinct_Pulse.Lib.Spec.AVLTree.tree))
  :named constructor_distinct_Pulse.Lib.Spec.AVLTree.tree))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Spec.AVLTree.Leaf @u1 @x2)
      (Pulse.Lib.Spec.AVLTree.tree @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Spec.AVLTree.Leaf @u1 @x2)
       (Pulse.Lib.Spec.AVLTree.tree @u1 @x3)))
    :qid data_elim_Pulse.Lib.Spec.AVLTree.Leaf))
  :named data_elim_Pulse.Lib.Spec.AVLTree.Leaf))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
      (Pulse.Lib.Spec.AVLTree.tree @u1 @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x6)
      (HasTypeFuel @u0 @x4 (Pulse.Lib.Spec.AVLTree.tree @u1 @x6))
      (HasTypeFuel @u0 @x5 (Pulse.Lib.Spec.AVLTree.tree @u1 @x6))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
       (Pulse.Lib.Spec.AVLTree.tree @u1 @x6)))
    :qid data_elim_Pulse.Lib.Spec.AVLTree.Node))
  :named data_elim_Pulse.Lib.Spec.AVLTree.Node))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel @u0 (Pulse.Lib.Spec.AVLTree.Leaf @u1 @x2) (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Lib.Spec.AVLTree.Leaf @u1 @x2) (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
    :qid data_typing_intro_Pulse.Lib.Spec.AVLTree.Leaf@tok))
  :named data_typing_intro_Pulse.Lib.Spec.AVLTree.Leaf@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2))
      (HasTypeFuel @u0 @x5 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
     (HasTypeFuel
      @u0
      (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
      (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
       (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
    :qid data_typing_intro_Pulse.Lib.Spec.AVLTree.Node@tok))
  :named data_typing_intro_Pulse.Lib.Spec.AVLTree.Node@tok))
; fresh token
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! (forall ((@u0 Universe))
   (! (= 121 (Term_constr_id (Pulse.Lib.Spec.AVLTree.tree@tok @u0)))
    :pattern ((Pulse.Lib.Spec.AVLTree.tree@tok @u0))
    :qid fresh_token_Pulse.Lib.Spec.AVLTree.tree@tok))
  :named fresh_token_Pulse.Lib.Spec.AVLTree.tree@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9); use=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (Pulse.Lib.Spec.AVLTree.tree @u2 @x3))
     (or
      (and
       (is-Pulse.Lib.Spec.AVLTree.Leaf @x1)
       (= @u2 (Pulse.Lib.Spec.AVLTree.Leaf_@0 @x1))
       (= @x3 (Pulse.Lib.Spec.AVLTree.Leaf_@a @x1)))
      (and
       (is-Pulse.Lib.Spec.AVLTree.Node @x1)
       (= @u2 (Pulse.Lib.Spec.AVLTree.Node_@0 @x1))
       (= @x3 (Pulse.Lib.Spec.AVLTree.Node_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)))
    :qid fuel_guarded_inversion_Pulse.Lib.Spec.AVLTree.tree))
  :named fuel_guarded_inversion_Pulse.Lib.Spec.AVLTree.tree))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! (and
   ;; def=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9); use=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (Pulse.Lib.Spec.AVLTree.tree@tok @u0))
     :pattern ((Pulse.Lib.Spec.AVLTree.tree@tok @u0))
     :qid kinding_Pulse.Lib.Spec.AVLTree.tree@tok))
   ;; def=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9); use=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (Pulse.Lib.Spec.AVLTree.tree @u0 @x1) (Tm_type @u0)))
     :pattern ((Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
     :qid kinding_Pulse.Lib.Spec.AVLTree.tree@tok.1)))
  :named kinding_Pulse.Lib.Spec.AVLTree.tree@tok))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Leaf_@0 (Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1)) @u0)
    :pattern ((Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Leaf_@0))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Leaf_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Leaf_@a (Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1)) @x1)
    :pattern ((Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Leaf_@a))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Leaf_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Node_@0 (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@0))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Node_@a (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@a))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Node_@data (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@data))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@data))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Node_@left (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@left))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@left))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Node_@right (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)) @x4)
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@right))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@right))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
      (Pulse.Lib.Spec.AVLTree.tree @u1 @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
       (Pulse.Lib.Spec.AVLTree.tree @u1 @x6)))
    :qid subterm_ordering_Pulse.Lib.Spec.AVLTree.Node))
  :named subterm_ordering_Pulse.Lib.Spec.AVLTree.Node))
; name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9); use=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Pulse.Lib.Spec.AVLTree.tree@tok @u0) @x1) (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
    :pattern ((ApplyTT (Pulse.Lib.Spec.AVLTree.tree@tok @u0) @x1))
    :pattern ((Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.tree@tok))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.tree@tok))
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
(push) ;; push{3
; universe local constant
(declare-fun uu___32 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type).
;   Prims.hasEq a /\
;   (forall (a: Type). {:pattern Prims.hasEq (Pulse.Lib.Spec.AVLTree.tree a)}
;       Prims.hasEq a ==> Prims.hasEq (Pulse.Lib.Spec.AVLTree.tree a)) ==>
;   (forall (data: a) (left: Pulse.Lib.Spec.AVLTree.tree a) (right: Pulse.Lib.Spec.AVLTree.tree a).
;       Prims.hasEq a /\ Prims.hasEq (Pulse.Lib.Spec.AVLTree.tree a) /\
;       Prims.hasEq (Pulse.Lib.Spec.AVLTree.tree a))
; Context: While encoding a query
; While typechecking the top-level declaration ‘type Pulse.Lib.Spec.AVLTree.tree’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___32))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
       (Valid
        ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
        (Prims.hasEq uu___32 @x0))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 (Tm_type uu___32))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
           (Valid
            ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
            (Prims.hasEq uu___32 @x1)))
          ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
          (Valid
           ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
           (Prims.hasEq uu___32 (Pulse.Lib.Spec.AVLTree.tree uu___32 @x1))))
         :pattern ((Prims.hasEq uu___32 (Pulse.Lib.Spec.AVLTree.tree uu___32 @x1)))
         :qid @query.1)))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
      (forall ((@x1 Term) (@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x1 @x0)
          (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___32 @x0))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree uu___32 @x0)))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
         (and
          ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(15,16-15,17)
          (or
           label_1
           ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
           (Valid
            ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
            (Prims.hasEq uu___32 @x0)))
          ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(15,27-15,33)
          (or
           label_2
           ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
           (Valid
            ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
            (Prims.hasEq uu___32 (Pulse.Lib.Spec.AVLTree.tree uu___32 @x0))))
          ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(15,44-15,50)
          (or
           label_3
           ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
           (Valid
            ;; def=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60); use=Pulse.Lib.Spec.AVLTree.fst(13,0-15,60)
            (Prims.hasEq uu___32 (Pulse.Lib.Spec.AVLTree.tree uu___32 @x0))))))
        :qid @query.2)))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.tree, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
; Constructor
(declare-fun Pulse.Lib.Spec.AVLTree.Leaf (Universe Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Leaf_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Leaf_@a (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Spec.AVLTree.Node (Universe Term Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Node_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Node_@a (Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Node_@data (Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Node_@left (Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Node_@right (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Spec.AVLTree.tree (Universe Term) Term)
; token
(declare-fun Pulse.Lib.Spec.AVLTree.tree@tok (Universe) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.uu___is_Node (Universe Term Term) Term)
(declare-fun Tm_refine_0fed81a2d20c0801ac680fd185b44ffc (Universe Term) Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-Pulse.Lib.Spec.AVLTree.Leaf ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 143)
  (=
   __@x0
   (Pulse.Lib.Spec.AVLTree.Leaf
    (Pulse.Lib.Spec.AVLTree.Leaf_@0 __@x0)
    (Pulse.Lib.Spec.AVLTree.Leaf_@a __@x0)))))
; Discriminator definition
(define-fun is-Pulse.Lib.Spec.AVLTree.Node ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 148)
  (=
   __@x0
   (Pulse.Lib.Spec.AVLTree.Node
    (Pulse.Lib.Spec.AVLTree.Node_@0 __@x0)
    (Pulse.Lib.Spec.AVLTree.Node_@a __@x0)
    (Pulse.Lib.Spec.AVLTree.Node_@data __@x0)
    (Pulse.Lib.Spec.AVLTree.Node_@left __@x0)
    (Pulse.Lib.Spec.AVLTree.Node_@right __@x0)))))
; Assumption: Pulse.Lib.Spec.AVLTree.tree__uu___haseq
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree__uu___haseq; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! (forall ((@u0 Universe))
   (! (forall ((@x1 Term))
     (! (implies
       (and (HasType @x1 (Tm_type @u0)) (Valid (Prims.hasEq @u0 @x1)))
       (Valid (Prims.hasEq @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))))
      :pattern ((Prims.hasEq @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
      :qid assumption_Pulse.Lib.Spec.AVLTree.tree__uu___haseq.1))
    :qid assumption_Pulse.Lib.Spec.AVLTree.tree__uu___haseq))
  :named assumption_Pulse.Lib.Spec.AVLTree.tree__uu___haseq))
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
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 143 (Term_constr_id (Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1))
    :qid constructor_distinct_Pulse.Lib.Spec.AVLTree.Leaf))
  :named constructor_distinct_Pulse.Lib.Spec.AVLTree.Leaf))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= 148 (Term_constr_id (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)))
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid constructor_distinct_Pulse.Lib.Spec.AVLTree.Node))
  :named constructor_distinct_Pulse.Lib.Spec.AVLTree.Node))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9); use=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 136 (Term_constr_id (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
    :qid constructor_distinct_Pulse.Lib.Spec.AVLTree.tree))
  :named constructor_distinct_Pulse.Lib.Spec.AVLTree.tree))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Spec.AVLTree.Leaf @u1 @x2)
      (Pulse.Lib.Spec.AVLTree.tree @u1 @x3))
     (HasTypeFuel @u0 @x3 (Tm_type @u1)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Spec.AVLTree.Leaf @u1 @x2)
       (Pulse.Lib.Spec.AVLTree.tree @u1 @x3)))
    :qid data_elim_Pulse.Lib.Spec.AVLTree.Leaf))
  :named data_elim_Pulse.Lib.Spec.AVLTree.Leaf))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
      (Pulse.Lib.Spec.AVLTree.tree @u1 @x6))
     (and
      (HasTypeFuel @u0 @x6 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x6)
      (HasTypeFuel @u0 @x4 (Pulse.Lib.Spec.AVLTree.tree @u1 @x6))
      (HasTypeFuel @u0 @x5 (Pulse.Lib.Spec.AVLTree.tree @u1 @x6))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
       (Pulse.Lib.Spec.AVLTree.tree @u1 @x6)))
    :qid data_elim_Pulse.Lib.Spec.AVLTree.Node))
  :named data_elim_Pulse.Lib.Spec.AVLTree.Node))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 (Tm_type @u1))
     (HasTypeFuel @u0 (Pulse.Lib.Spec.AVLTree.Leaf @u1 @x2) (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
    :pattern
     ((HasTypeFuel @u0 (Pulse.Lib.Spec.AVLTree.Leaf @u1 @x2) (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
    :qid data_typing_intro_Pulse.Lib.Spec.AVLTree.Leaf@tok))
  :named data_typing_intro_Pulse.Lib.Spec.AVLTree.Leaf@tok))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2))
      (HasTypeFuel @u0 @x5 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
     (HasTypeFuel
      @u0
      (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
      (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
       (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
    :qid data_typing_intro_Pulse.Lib.Spec.AVLTree.Node@tok))
  :named data_typing_intro_Pulse.Lib.Spec.AVLTree.Node@tok))
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.uu___is_Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.uu___is_Node @u0 @x1 @x2)
     (BoxBool (is-Pulse.Lib.Spec.AVLTree.Node @x2)))
    :pattern ((Pulse.Lib.Spec.AVLTree.uu___is_Node @u0 @x1 @x2))
    :qid disc_equation_Pulse.Lib.Spec.AVLTree.Node))
  :named disc_equation_Pulse.Lib.Spec.AVLTree.Node))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; fresh token
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! (forall ((@u0 Universe))
   (! (= 137 (Term_constr_id (Pulse.Lib.Spec.AVLTree.tree@tok @u0)))
    :pattern ((Pulse.Lib.Spec.AVLTree.tree@tok @u0))
    :qid fresh_token_Pulse.Lib.Spec.AVLTree.tree@tok))
  :named fresh_token_Pulse.Lib.Spec.AVLTree.tree@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9); use=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (Pulse.Lib.Spec.AVLTree.tree @u2 @x3))
     (or
      (and
       (is-Pulse.Lib.Spec.AVLTree.Leaf @x1)
       (= @u2 (Pulse.Lib.Spec.AVLTree.Leaf_@0 @x1))
       (= @x3 (Pulse.Lib.Spec.AVLTree.Leaf_@a @x1)))
      (and
       (is-Pulse.Lib.Spec.AVLTree.Node @x1)
       (= @u2 (Pulse.Lib.Spec.AVLTree.Node_@0 @x1))
       (= @x3 (Pulse.Lib.Spec.AVLTree.Node_@a @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)))
    :qid fuel_guarded_inversion_Pulse.Lib.Spec.AVLTree.tree))
  :named fuel_guarded_inversion_Pulse.Lib.Spec.AVLTree.tree))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
; function token typing
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Prims.eqtype (Tm_type (U_succ U_zero))) :named function_token_typing_Prims.eqtype))
; function token typing
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named function_token_typing_Prims.prop))
; haseq for Tm_refine_0fed81a2d20c0801ac680fd185b44ffc
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.__proj__Node__item__data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc @u0 @x1))))
    :qid haseqTm_refine_0fed81a2d20c0801ac680fd185b44ffc))
  :named haseqTm_refine_0fed81a2d20c0801ac680fd185b44ffc))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! (and
   ;; def=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9); use=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9)
   (forall ((@u0 Universe))
    (! (IsTotFun (Pulse.Lib.Spec.AVLTree.tree@tok @u0))
     :pattern ((Pulse.Lib.Spec.AVLTree.tree@tok @u0))
     :qid kinding_Pulse.Lib.Spec.AVLTree.tree@tok))
   ;; def=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9); use=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9)
   (forall ((@u0 Universe) (@x1 Term))
    (! (implies
      (HasType @x1 (Tm_type @u0))
      (HasType (Pulse.Lib.Spec.AVLTree.tree @u0 @x1) (Tm_type @u0)))
     :pattern ((Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
     :qid kinding_Pulse.Lib.Spec.AVLTree.tree@tok.1)))
  :named kinding_Pulse.Lib.Spec.AVLTree.tree@tok))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Leaf_@0 (Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1)) @u0)
    :pattern ((Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Leaf_@0))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Leaf_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Leaf_@a (Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1)) @x1)
    :pattern ((Pulse.Lib.Spec.AVLTree.Leaf @u0 @x1))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Leaf_@a))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Leaf_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Node_@0 (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)) @u0)
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@0))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Node_@a (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)) @x1)
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@a))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Node_@data (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)) @x2)
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@data))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@data))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Node_@left (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)) @x3)
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@left))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@left))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.Node_@right (Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4)) @x4)
    :pattern ((Pulse.Lib.Spec.AVLTree.Node @u0 @x1 @x2 @x3 @x4))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@right))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Node_@right))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.__proj__Node__item__data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Spec.AVLTree.tree @u2 @x3))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
      (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0fed81a2d20c0801ac680fd185b44ffc))
  :named refinement_interpretation_Tm_refine_0fed81a2d20c0801ac680fd185b44ffc))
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
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.__proj__Node__item__data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0fed81a2d20c0801ac680fd185b44ffc))
  :named refinement_kinding_Tm_refine_0fed81a2d20c0801ac680fd185b44ffc))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
      (Pulse.Lib.Spec.AVLTree.tree @u1 @x6))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Spec.AVLTree.Node @u1 @x2 @x3 @x4 @x5)
       (Pulse.Lib.Spec.AVLTree.tree @u1 @x6)))
    :qid subterm_ordering_Pulse.Lib.Spec.AVLTree.Node))
  :named subterm_ordering_Pulse.Lib.Spec.AVLTree.Node))
; name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.tree; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Leaf; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9); use=Pulse.Lib.Spec.AVLTree.fst(13,5-13,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (ApplyTT (Pulse.Lib.Spec.AVLTree.tree@tok @u0) @x1) (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
    :pattern ((ApplyTT (Pulse.Lib.Spec.AVLTree.tree@tok @u0) @x1))
    :pattern ((Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.tree@tok))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.tree@tok))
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
;;; Fact-ids: Name Prims.prop; Namespace Prims
(assert
 (! (HasType Prims.prop (Tm_type U_zero)) :named typing_Prims.prop))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.uu___is_Node; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
     (HasType (Pulse.Lib.Spec.AVLTree.uu___is_Node @u0 @x1 @x2) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.uu___is_Node @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.uu___is_Node))
  :named typing_Pulse.Lib.Spec.AVLTree.uu___is_Node))
(push) ;; push{1
; universe local constant
(declare-fun uu___32 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (projectee: _: Pulse.Lib.Spec.AVLTree.tree a {Node? _}).
;   (* - Could not prove post-condition *) ~(Node? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Node__item__data’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___32))
       (HasType @x1 (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc uu___32 @x0))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,10-15,14)
       (not
        ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,10-15,14)
        (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___32 @x0 @x1))))
      label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.__proj__Node__item__data, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___32 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (projectee: _: Pulse.Lib.Spec.AVLTree.tree a {Node? _}).
;   (* - Could not prove post-condition *) ~(Node? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Node__item__left’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___32))
       (HasType @x1 (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc uu___32 @x0))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,21-15,25)
       (not
        ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,21-15,25)
        (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___32 @x0 @x1))))
      label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___32 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (a: Type) (projectee: _: Pulse.Lib.Spec.AVLTree.tree a {Node? _}).
;   (* - Could not prove post-condition *) ~(Node? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Node__item__right’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___32))
       (HasType @x1 (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc uu___32 @x0))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,37-15,42)
       (not
        ;; def=Pulse.Lib.Spec.AVLTree.fst(15,4-15,8); use=Pulse.Lib.Spec.AVLTree.fst(15,37-15,42)
        (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___32 @x0 @x1))))
      label_1)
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
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
(push) ;; push{2
; Constructor
(declare-fun Pulse.Lib.Spec.AVLTree.Mknode_data (Universe Universe Term Term Term Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Mknode_data_@0 (Term) Universe)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Mknode_data_@1 (Term) Universe)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Mknode_data_@a (Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Mknode_data_@b (Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Mknode_data_@key (Term) Term)
; Projector
(declare-fun Pulse.Lib.Spec.AVLTree.Mknode_data_@payload (Term) Term)
; Constructor
(declare-fun Pulse.Lib.Spec.AVLTree.node_data (Universe Universe Term Term) Term)
; token
(declare-fun Pulse.Lib.Spec.AVLTree.node_data@tok (Universe Universe) Term)
; Discriminator definition
(define-fun is-Pulse.Lib.Spec.AVLTree.Mknode_data ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 189)
  (=
   __@x0
   (Pulse.Lib.Spec.AVLTree.Mknode_data
    (Pulse.Lib.Spec.AVLTree.Mknode_data_@0 __@x0)
    (Pulse.Lib.Spec.AVLTree.Mknode_data_@1 __@x0)
    (Pulse.Lib.Spec.AVLTree.Mknode_data_@a __@x0)
    (Pulse.Lib.Spec.AVLTree.Mknode_data_@b __@x0)
    (Pulse.Lib.Spec.AVLTree.Mknode_data_@key __@x0)
    (Pulse.Lib.Spec.AVLTree.Mknode_data_@payload __@x0)))))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (= 189 (Term_constr_id (Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5)))
    :pattern ((Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
    :qid constructor_distinct_Pulse.Lib.Spec.AVLTree.Mknode_data))
  :named constructor_distinct_Pulse.Lib.Spec.AVLTree.Mknode_data))
; Constructor distinct
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (= 182 (Term_constr_id (Pulse.Lib.Spec.AVLTree.node_data @u0 @u1 @x2 @x3)))
    :pattern ((Pulse.Lib.Spec.AVLTree.node_data @u0 @u1 @x2 @x3))
    :qid constructor_distinct_Pulse.Lib.Spec.AVLTree.node_data))
  :named constructor_distinct_Pulse.Lib.Spec.AVLTree.node_data))
; data constructor typing elim
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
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
      (Pulse.Lib.Spec.AVLTree.Mknode_data @u1 @u2 @x3 @x4 @x5 @x6)
      (Pulse.Lib.Spec.AVLTree.node_data @u1 @u2 @x7 @x8))
     (and
      (HasTypeFuel @u0 @x7 (Tm_type @u1))
      (HasTypeFuel @u0 @x8 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x7)
      (HasTypeFuel @u0 @x6 @x8)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Spec.AVLTree.Mknode_data @u1 @u2 @x3 @x4 @x5 @x6)
       (Pulse.Lib.Spec.AVLTree.node_data @u1 @u2 @x7 @x8)))
    :qid data_elim_Pulse.Lib.Spec.AVLTree.Mknode_data))
  :named data_elim_Pulse.Lib.Spec.AVLTree.Mknode_data))
; data constructor typing intro
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x3 (Tm_type @u1))
      (HasTypeFuel @u0 @x4 (Tm_type @u2))
      (HasTypeFuel @u0 @x5 @x3)
      (HasTypeFuel @u0 @x6 @x4))
     (HasTypeFuel
      @u0
      (Pulse.Lib.Spec.AVLTree.Mknode_data @u1 @u2 @x3 @x4 @x5 @x6)
      (Pulse.Lib.Spec.AVLTree.node_data @u1 @u2 @x3 @x4)))
    :pattern
     ((HasTypeFuel
       @u0
       (Pulse.Lib.Spec.AVLTree.Mknode_data @u1 @u2 @x3 @x4 @x5 @x6)
       (Pulse.Lib.Spec.AVLTree.node_data @u1 @u2 @x3 @x4)))
    :qid data_typing_intro_Pulse.Lib.Spec.AVLTree.Mknode_data@tok))
  :named data_typing_intro_Pulse.Lib.Spec.AVLTree.Mknode_data@tok))
; fresh token
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! (forall ((@u0 Universe) (@u1 Universe))
   (! (= 183 (Term_constr_id (Pulse.Lib.Spec.AVLTree.node_data@tok @u0 @u1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.node_data@tok @u0 @u1))
    :qid fresh_token_Pulse.Lib.Spec.AVLTree.node_data@tok))
  :named fresh_token_Pulse.Lib.Spec.AVLTree.node_data@tok))
; inversion axiom
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Pulse.Lib.Spec.AVLTree.node_data @u2 @u3 @x4 @x5))
     (and
      (is-Pulse.Lib.Spec.AVLTree.Mknode_data @x1)
      (= @u2 (Pulse.Lib.Spec.AVLTree.Mknode_data_@0 @x1))
      (= @u3 (Pulse.Lib.Spec.AVLTree.Mknode_data_@1 @x1))
      (= @x4 (Pulse.Lib.Spec.AVLTree.Mknode_data_@a @x1))
      (= @x5 (Pulse.Lib.Spec.AVLTree.Mknode_data_@b @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Pulse.Lib.Spec.AVLTree.node_data @u2 @u3 @x4 @x5)))
    :qid fuel_guarded_inversion_Pulse.Lib.Spec.AVLTree.node_data))
  :named fuel_guarded_inversion_Pulse.Lib.Spec.AVLTree.node_data))
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! (and
   ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
   (forall ((@u0 Universe) (@u1 Universe))
    (! (IsTotFun (Pulse.Lib.Spec.AVLTree.node_data@tok @u0 @u1))
     :pattern ((Pulse.Lib.Spec.AVLTree.node_data@tok @u0 @u1))
     :qid kinding_Pulse.Lib.Spec.AVLTree.node_data@tok))
   ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term))
    (! (IsTotFun (ApplyTT (Pulse.Lib.Spec.AVLTree.node_data@tok @u0 @u1) @x2))
     :pattern ((ApplyTT (Pulse.Lib.Spec.AVLTree.node_data@tok @u0 @u1) @x2))
     :qid kinding_Pulse.Lib.Spec.AVLTree.node_data@tok.1))
   ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
   (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
    (! (implies
      (and (HasType @x2 (Tm_type @u0)) (HasType @x3 (Tm_type @u1)))
      (HasType (Pulse.Lib.Spec.AVLTree.node_data @u0 @u1 @x2 @x3) (Tm_type (U_max @u0 @u1))))
     :pattern ((Pulse.Lib.Spec.AVLTree.node_data @u0 @u1 @x2 @x3))
     :qid kinding_Pulse.Lib.Spec.AVLTree.node_data@tok.2)))
  :named kinding_Pulse.Lib.Spec.AVLTree.node_data@tok))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.Mknode_data_@0
      (Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
     @u0)
    :pattern ((Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@0))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@0))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.Mknode_data_@1
      (Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
     @u1)
    :pattern ((Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@1))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@1))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.Mknode_data_@a
      (Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
     @x2)
    :pattern ((Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@a))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@a))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.Mknode_data_@b
      (Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
     @x3)
    :pattern ((Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@b))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@b))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.Mknode_data_@key
      (Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
     @x4)
    :pattern ((Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@key))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@key))
; Projection inverse
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.Mknode_data_@payload
      (Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
     @x5)
    :pattern ((Pulse.Lib.Spec.AVLTree.Mknode_data @u0 @u1 @x2 @x3 @x4 @x5))
    :qid projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@payload))
  :named projection_inverse_Pulse.Lib.Spec.AVLTree.Mknode_data_@payload))
; subterm ordering
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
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
      (Pulse.Lib.Spec.AVLTree.Mknode_data @u1 @u2 @x3 @x4 @x5 @x6)
      (Pulse.Lib.Spec.AVLTree.node_data @u1 @u2 @x7 @x8))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x5
        (Pulse.Lib.Spec.AVLTree.Mknode_data @u1 @u2 @x3 @x4 @x5 @x6)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x6
        (Pulse.Lib.Spec.AVLTree.Mknode_data @u1 @u2 @x3 @x4 @x5 @x6)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (Pulse.Lib.Spec.AVLTree.Mknode_data @u1 @u2 @x3 @x4 @x5 @x6)
       (Pulse.Lib.Spec.AVLTree.node_data @u1 @u2 @x7 @x8)))
    :qid subterm_ordering_Pulse.Lib.Spec.AVLTree.Mknode_data))
  :named subterm_ordering_Pulse.Lib.Spec.AVLTree.Mknode_data))
; name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.node_data; Namespace Pulse.Lib.Spec.AVLTree; Name Pulse.Lib.Spec.AVLTree.Mknode_data; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14); use=Pulse.Lib.Spec.AVLTree.fst(19,5-19,14)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.node_data@tok @u0 @u1) @x2) @x3)
     (Pulse.Lib.Spec.AVLTree.node_data @u0 @u1 @x2 @x3))
    :pattern ((ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.node_data@tok @u0 @u1) @x2) @x3))
    :pattern ((Pulse.Lib.Spec.AVLTree.node_data @u0 @u1 @x2 @x3))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.node_data@tok))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.node_data@tok))
(push) ;; push{3
; universe local constant
(declare-fun uu___25 () Universe)
; universe local constant
(declare-fun uu___26 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (b: Type).
;   Prims.hasEq a /\ Prims.hasEq b /\
;   (forall (a: Type) (b: Type). {:pattern Prims.hasEq (Pulse.Lib.Spec.AVLTree.node_data a b)}
;       Prims.hasEq a /\ Prims.hasEq b ==> Prims.hasEq (Pulse.Lib.Spec.AVLTree.node_data a b)) ==>
;   (forall (key: a) (payload: b). Prims.hasEq a /\ Prims.hasEq b)
; Context: While encoding a query
; While typechecking the top-level declaration ‘type Pulse.Lib.Spec.AVLTree.node_data’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___25))
       (HasType @x1 (Tm_type uu___26))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
       (Valid
        ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
        (Prims.hasEq uu___25 @x0))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
       (Valid
        ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
        (Prims.hasEq uu___26 @x1))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
       (forall ((@x2 Term) (@x3 Term))
        (! (implies
          (and
           (HasType @x2 (Tm_type uu___25))
           (HasType @x3 (Tm_type uu___26))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
           (Valid
            ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
            (Prims.hasEq uu___25 @x2))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
           (Valid
            ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
            (Prims.hasEq uu___26 @x3)))
          ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
          (Valid
           ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
           (Prims.hasEq
            (U_max uu___25 uu___26)
            (Pulse.Lib.Spec.AVLTree.node_data uu___25 uu___26 @x2 @x3))))
         :pattern
          ((Prims.hasEq
            (U_max uu___25 uu___26)
            (Pulse.Lib.Spec.AVLTree.node_data uu___25 uu___26 @x2 @x3)))
         :qid @query.1)))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 @x0) (HasType @x3 @x1))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
         (and
          ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(20,7-20,8)
          (or
           label_1
           ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
           (Valid
            ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
            (Prims.hasEq uu___25 @x0)))
          ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(21,11-21,12)
          (or
           label_2
           ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
           (Valid
            ;; def=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1); use=Pulse.Lib.Spec.AVLTree.fst(19,0-22,1)
            (Prims.hasEq uu___26 @x1)))))
        :qid @query.2)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.node_data, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 3}pop
(pop) ;; 2}pop
(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.uu___is_Leaf (Universe Term Term) Term)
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
; Discriminator equation
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.uu___is_Leaf; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.uu___is_Leaf @u0 @x1 @x2)
     (BoxBool (is-Pulse.Lib.Spec.AVLTree.Leaf @x2)))
    :pattern ((Pulse.Lib.Spec.AVLTree.uu___is_Leaf @u0 @x1 @x2))
    :qid disc_equation_Pulse.Lib.Spec.AVLTree.Leaf))
  :named disc_equation_Pulse.Lib.Spec.AVLTree.Leaf))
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
; kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19
;;; Fact-ids: Name Prims.pure_post'; Namespace Prims
(assert
 (! ;; def=Prims.fst(281,39-281,56); use=Prims.fst(281,39-281,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_eed220cc6714c2e2d27bc073c82dad19 @u0 @x1 @x2) (Tm_type @u0)))
    :qid kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
  :named kinding_Tm_arrow_eed220cc6714c2e2d27bc073c82dad19))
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
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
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
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.uu___is_Leaf; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8); use=Pulse.Lib.Spec.AVLTree.fst(14,4-14,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
     (HasType (Pulse.Lib.Spec.AVLTree.uu___is_Leaf @u0 @x1 @x2) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.uu___is_Leaf @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.uu___is_Leaf))
  :named typing_Pulse.Lib.Spec.AVLTree.uu___is_Leaf))
(push) ;; push{1
; universe local constant
(declare-fun uu___202 () Universe)
; a : Type (Type)
(declare-fun x_d5d7a8d0587615215a0ce55e20c05182_1 () Term)
; binder_x_d5d7a8d0587615215a0ce55e20c05182_1
;;; Fact-ids: 
(assert
 (! (HasType x_d5d7a8d0587615215a0ce55e20c05182_1 (Tm_type uu___202))
  :named binder_x_d5d7a8d0587615215a0ce55e20c05182_1))
; t : Pulse.Lib.Spec.AVLTree.tree a (Pulse.Lib.Spec.AVLTree.tree a)
(declare-fun x_94ed9d5a9de93fab378ea1cf0802a27b_2 () Term)
; binder_x_94ed9d5a9de93fab378ea1cf0802a27b_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_94ed9d5a9de93fab378ea1cf0802a27b_2
   (Pulse.Lib.Spec.AVLTree.tree uu___202 x_d5d7a8d0587615215a0ce55e20c05182_1))
  :named binder_x_94ed9d5a9de93fab378ea1cf0802a27b_2))
; cond : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_de9d7f8a6a0cbb6fd3b44939c1043844_3 () Term)
; _: a -> bool
(declare-fun Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c (Universe) Term)
; kinding_Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c))
  :named kinding_Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c))
; interpretation_Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_d5d7a8d0587615215a0ce55e20c05182_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c))
; binder_x_de9d7f8a6a0cbb6fd3b44939c1043844_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_de9d7f8a6a0cbb6fd3b44939c1043844_3
   (Tm_arrow_7eb4241bbb5f7976aa3f0f33b76ab03c uu___202))
  :named binder_x_de9d7f8a6a0cbb6fd3b44939c1043844_3))
; _: a -> bool
(declare-fun Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 (Term Universe) Term)
; kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@u3 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u3))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u3)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
; interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.bool))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
(declare-fun Tm_refine_8252e60f9bc63709011170431ef172a3 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,44-36,64); use=Pulse.Lib.Spec.AVLTree.fst(32,44-36,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_8252e60f9bc63709011170431ef172a3 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_8252e60f9bc63709011170431ef172a3 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_8252e60f9bc63709011170431ef172a3))
  :named refinement_kinding_Tm_refine_8252e60f9bc63709011170431ef172a3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,44-36,64); use=Pulse.Lib.Spec.AVLTree.fst(32,44-36,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8252e60f9bc63709011170431ef172a3 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x3 @u2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
      (Valid
       ;; def=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
       (Prims.precedes
        @u2
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.tree @u2 x_d5d7a8d0587615215a0ce55e20c05182_1)
        @x4
        x_94ed9d5a9de93fab378ea1cf0802a27b_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8252e60f9bc63709011170431ef172a3 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_8252e60f9bc63709011170431ef172a3))
  :named refinement_interpretation_Tm_refine_8252e60f9bc63709011170431ef172a3))
; haseq for Tm_refine_8252e60f9bc63709011170431ef172a3
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,44-36,64); use=Pulse.Lib.Spec.AVLTree.fst(32,44-36,64)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_8252e60f9bc63709011170431ef172a3 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_8252e60f9bc63709011170431ef172a3 @u0 @x1 @x2))))
    :qid haseqTm_refine_8252e60f9bc63709011170431ef172a3))
  :named haseqTm_refine_8252e60f9bc63709011170431ef172a3))
(declare-fun Pulse.Lib.Spec.AVLTree.forall_keys (Universe Term Term Term) Term)


; t: tree a -> cond: (_: a -> bool){t << t} -> bool
(declare-fun Tm_arrow_c09f214c226e50976bcd0af924d446e8 (Universe) Term)
; kinding_Tm_arrow_c09f214c226e50976bcd0af924d446e8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64); use=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_c09f214c226e50976bcd0af924d446e8 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_c09f214c226e50976bcd0af924d446e8 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_c09f214c226e50976bcd0af924d446e8))
  :named kinding_Tm_arrow_c09f214c226e50976bcd0af924d446e8))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64); use=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_c09f214c226e50976bcd0af924d446e8 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_c09f214c226e50976bcd0af924d446e8 @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_c09f214c226e50976bcd0af924d446e8))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_c09f214c226e50976bcd0af924d446e8))
; interpretation_Tm_arrow_c09f214c226e50976bcd0af924d446e8
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64); use=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_c09f214c226e50976bcd0af924d446e8 @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64); use=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2))
          (HasType @x4 (Tm_refine_8252e60f9bc63709011170431ef172a3 @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_c09f214c226e50976bcd0af924d446e8.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64); use=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_c09f214c226e50976bcd0af924d446e8.2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64); use=Pulse.Lib.Spec.AVLTree.fst(32,25-36,64)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_c09f214c226e50976bcd0af924d446e8.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_c09f214c226e50976bcd0af924d446e8 @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_c09f214c226e50976bcd0af924d446e8))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_c09f214c226e50976bcd0af924d446e8))
(declare-fun Pulse.Lib.Spec.AVLTree.forall_keys@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19); use=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19); use=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.forall_keys@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.Spec.AVLTree.forall_keys @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.forall_keys@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.Spec.AVLTree.forall_keys @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.forall_keys.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.forall_keys@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.forall_keys))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.forall_keys))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19); use=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Spec.AVLTree.forall_keys@tok @u0)
     (Tm_arrow_c09f214c226e50976bcd0af924d446e8 @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.forall_keys@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.forall_keys))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.forall_keys))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19); use=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
      (HasType @x3 (Tm_refine_8252e60f9bc63709011170431ef172a3 @u0 @x1 @x2)))
     (HasType (Pulse.Lib.Spec.AVLTree.forall_keys @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.forall_keys @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Spec.AVLTree.forall_keys))
  :named typing_Pulse.Lib.Spec.AVLTree.forall_keys))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Leaf? t) /\ ~(Node? t) ==> Prims.l_False) /\
;   (~(Leaf? t) ==>
;     (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;         t == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;         (cond b ==> b << t) /\ (cond b && Pulse.Lib.Spec.AVLTree.forall_keys b cond ==> b << t)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec forall_keys’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.bool))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
      (and
       (implies
        ;; def=Pulse.Lib.Spec.AVLTree.fst(32,32-32,33); use=Pulse.Lib.Spec.AVLTree.fst(33,8-33,9)
        (and
         ;; def=Pulse.Lib.Spec.AVLTree.fst(32,32-32,33); use=Pulse.Lib.Spec.AVLTree.fst(33,8-33,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(32,32-32,33); use=Pulse.Lib.Spec.AVLTree.fst(33,8-33,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
            uu___202
            x_d5d7a8d0587615215a0ce55e20c05182_1
            x_94ed9d5a9de93fab378ea1cf0802a27b_2)))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(32,32-32,33); use=Pulse.Lib.Spec.AVLTree.fst(33,8-33,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(32,32-32,33); use=Pulse.Lib.Spec.AVLTree.fst(33,8-33,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Node
            uu___202
            x_d5d7a8d0587615215a0ce55e20c05182_1
            x_94ed9d5a9de93fab378ea1cf0802a27b_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
        (not
         ;; def=Pulse.Lib.Spec.AVLTree.fst(32,32-32,33); use=Pulse.Lib.Spec.AVLTree.fst(33,8-33,9)
         (BoxBool_proj_0
          (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
           uu___202
           x_d5d7a8d0587615215a0ce55e20c05182_1
           x_94ed9d5a9de93fab378ea1cf0802a27b_2)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_d5d7a8d0587615215a0ce55e20c05182_1)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (Pulse.Lib.Spec.AVLTree.tree uu___202 x_d5d7a8d0587615215a0ce55e20c05182_1))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Pulse.Lib.Spec.AVLTree.tree uu___202 x_d5d7a8d0587615215a0ce55e20c05182_1))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(32,32-35,24); use=Pulse.Lib.Spec.AVLTree.fst(33,8-35,24)
                  (=
                   x_94ed9d5a9de93fab378ea1cf0802a27b_2
                   (Pulse.Lib.Spec.AVLTree.Node
                    uu___202
                    x_d5d7a8d0587615215a0ce55e20c05182_1
                    @x1
                    @x2
                    @x3)))
                 ;; def=Pulse.Lib.Spec.AVLTree.fst(32,44-36,38); use=Pulse.Lib.Spec.AVLTree.fst(36,4-36,64)
                 (and
                  (implies
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(36,4-36,13); use=Pulse.Lib.Spec.AVLTree.fst(36,4-36,13)
                   (BoxBool_proj_0 (ApplyTT x_de9d7f8a6a0cbb6fd3b44939c1043844_3 @x1))
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64); use=Pulse.Lib.Spec.AVLTree.fst(36,34-36,38)
                   (or
                    label_2
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64); use=Pulse.Lib.Spec.AVLTree.fst(36,34-36,38)
                    (Valid
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64); use=Pulse.Lib.Spec.AVLTree.fst(36,34-36,38)
                     (Prims.precedes
                      uu___202
                      uu___202
                      (Pulse.Lib.Spec.AVLTree.tree uu___202 x_d5d7a8d0587615215a0ce55e20c05182_1)
                      (Pulse.Lib.Spec.AVLTree.tree uu___202 x_d5d7a8d0587615215a0ce55e20c05182_1)
                      @x2
                      x_94ed9d5a9de93fab378ea1cf0802a27b_2))))
                  (implies
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(36,4-36,38); use=Pulse.Lib.Spec.AVLTree.fst(36,4-36,38)
                   (and
                    (BoxBool_proj_0 (ApplyTT x_de9d7f8a6a0cbb6fd3b44939c1043844_3 @x1))
                    (BoxBool_proj_0
                     (Pulse.Lib.Spec.AVLTree.forall_keys
                      uu___202
                      x_d5d7a8d0587615215a0ce55e20c05182_1
                      @x2
                      x_de9d7f8a6a0cbb6fd3b44939c1043844_3)))
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64); use=Pulse.Lib.Spec.AVLTree.fst(36,60-36,64)
                   (or
                    label_3
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64); use=Pulse.Lib.Spec.AVLTree.fst(36,60-36,64)
                    (Valid
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(33,2-36,64); use=Pulse.Lib.Spec.AVLTree.fst(36,60-36,64)
                     (Prims.precedes
                      uu___202
                      uu___202
                      (Pulse.Lib.Spec.AVLTree.tree uu___202 x_d5d7a8d0587615215a0ce55e20c05182_1)
                      (Pulse.Lib.Spec.AVLTree.tree uu___202 x_d5d7a8d0587615215a0ce55e20c05182_1)
                      @x3
                      x_94ed9d5a9de93fab378ea1cf0802a27b_2))))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.forall_keys, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_and (Term Term) Term)
(declare-fun Prims.op_Equals_Equals_Equals (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.cmp (Universe Term) Term)
; _: a -> _: a -> int
(declare-fun Tm_arrow_8f815847576b06a4541db89ea75d8ba6 (Term Universe) Term)
(declare-fun Tm_refine_24754188516dd03cc421968b007e4348 (Universe Term) Term)
; interpretation_Tm_arrow_8f815847576b06a4541db89ea75d8ba6
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.cmp; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(26,10-26,44); use=Pulse.Lib.Spec.AVLTree.fst(26,31-26,44)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x1 @u2))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(26,10-26,44); use=Pulse.Lib.Spec.AVLTree.fst(26,31-26,44)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) Prims.int))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_8f815847576b06a4541db89ea75d8ba6.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(26,10-26,44); use=Pulse.Lib.Spec.AVLTree.fst(26,31-26,44)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_8f815847576b06a4541db89ea75d8ba6.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x1 @u2)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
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
; Equation for Pulse.Lib.Spec.AVLTree.cmp
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.cmp; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(26,5-26,8); use=Pulse.Lib.Spec.AVLTree.fst(26,5-26,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (Pulse.Lib.Spec.AVLTree.cmp @u0 @x1) (Tm_refine_24754188516dd03cc421968b007e4348 @u0 @x1))
    :pattern ((Pulse.Lib.Spec.AVLTree.cmp @u0 @x1))
    :qid equation_Pulse.Lib.Spec.AVLTree.cmp))
  :named equation_Pulse.Lib.Spec.AVLTree.cmp))
; function token typing
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named function_token_typing_Prims.int))
; haseq for Tm_refine_24754188516dd03cc421968b007e4348
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.cmp; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(26,21-30,1); use=Pulse.Lib.Spec.AVLTree.fst(26,21-30,1)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_24754188516dd03cc421968b007e4348 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_24754188516dd03cc421968b007e4348 @u0 @x1))))
    :qid haseqTm_refine_24754188516dd03cc421968b007e4348))
  :named haseqTm_refine_24754188516dd03cc421968b007e4348))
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
; kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.cmp; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(26,10-26,44); use=Pulse.Lib.Spec.AVLTree.fst(26,31-26,44)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
  :named kinding_Tm_arrow_8f815847576b06a4541db89ea75d8ba6))
; /\ interpretation
;;; Fact-ids: Name Prims.l_and; Namespace Prims
(assert
 (! (forall ((@x0 Term) (@x1 Term))
   (! (iff (and (Valid @x0) (Valid @x1)) (Valid (Prims.l_and @x0 @x1)))
    :pattern ((Prims.l_and @x0 @x1))
    :qid l_and-interp))
  :named l_and-interp))
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.cmp; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(26,21-30,1); use=Pulse.Lib.Spec.AVLTree.fst(26,21-30,1)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_24754188516dd03cc421968b007e4348 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_8f815847576b06a4541db89ea75d8ba6 @x3 @u2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(27,2-27,30); use=Pulse.Lib.Spec.AVLTree.fst(27,2-27,30)
      (forall ((@x4 Term))
       (! (implies
         (HasType @x4 @x3)
         ;; def=Pulse.Lib.Spec.AVLTree.fst(27,13-27,29); use=Pulse.Lib.Spec.AVLTree.fst(27,13-27,29)
         (= (ApplyTT (ApplyTT @x1 @x4) @x4) (BoxInt 0)))
        :qid refinement_interpretation_Tm_refine_24754188516dd03cc421968b007e4348.1))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(28,2-28,52); use=Pulse.Lib.Spec.AVLTree.fst(28,2-28,52)
      (forall ((@x4 Term) (@x5 Term))
       (! (implies
         (and (HasType @x4 @x3) (HasType @x5 @x3))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(28,15-28,51); use=Pulse.Lib.Spec.AVLTree.fst(28,15-28,51)
         (iff
          ;; def=Pulse.Lib.Spec.AVLTree.fst(28,15-28,30); use=Pulse.Lib.Spec.AVLTree.fst(28,15-28,30)
          (> (BoxInt_proj_0 (ApplyTT (ApplyTT @x1 @x4) @x5)) (BoxInt_proj_0 (BoxInt 0)))
          ;; def=Pulse.Lib.Spec.AVLTree.fst(28,36-28,51); use=Pulse.Lib.Spec.AVLTree.fst(28,36-28,51)
          (< (BoxInt_proj_0 (ApplyTT (ApplyTT @x1 @x5) @x4)) (BoxInt_proj_0 (BoxInt 0)))))
        :qid refinement_interpretation_Tm_refine_24754188516dd03cc421968b007e4348.2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(29,2-29,75); use=Pulse.Lib.Spec.AVLTree.fst(29,2-29,75)
      (forall ((@x4 Term) (@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x4 @x3)
          (HasType @x5 @x3)
          (HasType @x6 @x3)
          ;; def=Pulse.Lib.Spec.AVLTree.fst(29,17-29,33); use=Pulse.Lib.Spec.AVLTree.fst(29,17-29,33)
          (>= (BoxInt_proj_0 (ApplyTT (ApplyTT @x1 @x4) @x5)) (BoxInt_proj_0 (BoxInt 0)))
          ;; def=Pulse.Lib.Spec.AVLTree.fst(29,37-29,53); use=Pulse.Lib.Spec.AVLTree.fst(29,37-29,53)
          (>= (BoxInt_proj_0 (ApplyTT (ApplyTT @x1 @x5) @x6)) (BoxInt_proj_0 (BoxInt 0))))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(29,58-29,74); use=Pulse.Lib.Spec.AVLTree.fst(29,58-29,74)
         (>= (BoxInt_proj_0 (ApplyTT (ApplyTT @x1 @x4) @x6)) (BoxInt_proj_0 (BoxInt 0))))
        :qid refinement_interpretation_Tm_refine_24754188516dd03cc421968b007e4348.3))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_24754188516dd03cc421968b007e4348 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_24754188516dd03cc421968b007e4348))
  :named refinement_interpretation_Tm_refine_24754188516dd03cc421968b007e4348))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.cmp; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(26,21-30,1); use=Pulse.Lib.Spec.AVLTree.fst(26,21-30,1)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_24754188516dd03cc421968b007e4348 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_24754188516dd03cc421968b007e4348 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_24754188516dd03cc421968b007e4348))
  :named refinement_kinding_Tm_refine_24754188516dd03cc421968b007e4348))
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
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (HasType Prims.int Prims.eqtype) :named typing_Prims.int))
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
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.cmp; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(26,5-26,8); use=Pulse.Lib.Spec.AVLTree.fst(26,5-26,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_type @u0))
     (HasType (Pulse.Lib.Spec.AVLTree.cmp @u0 @x1) (Tm_type @u0)))
    :pattern ((Pulse.Lib.Spec.AVLTree.cmp @u0 @x1))
    :qid typing_Pulse.Lib.Spec.AVLTree.cmp))
  :named typing_Pulse.Lib.Spec.AVLTree.cmp))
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
(declare-fun uu___293 () Universe)
; a : Type (Type)
(declare-fun x_33dc612b3d777bfe82c6ec71da99eded_1 () Term)
; binder_x_33dc612b3d777bfe82c6ec71da99eded_1
;;; Fact-ids: 
(assert
 (! (HasType x_33dc612b3d777bfe82c6ec71da99eded_1 (Tm_type uu___293))
  :named binder_x_33dc612b3d777bfe82c6ec71da99eded_1))
; compare : Pulse.Lib.Spec.AVLTree.cmp a (Pulse.Lib.Spec.AVLTree.cmp a)
(declare-fun x_6d191ff230597fa6d79e2efc56d04509_2 () Term)
; binder_x_6d191ff230597fa6d79e2efc56d04509_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_6d191ff230597fa6d79e2efc56d04509_2
   (Pulse.Lib.Spec.AVLTree.cmp uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1))
  :named binder_x_6d191ff230597fa6d79e2efc56d04509_2))
; x : Pulse.Lib.Spec.AVLTree.tree a (Pulse.Lib.Spec.AVLTree.tree a)
(declare-fun x_a023344b9a47ae30f6d35ab6b6e875aa_3 () Term)
; binder_x_a023344b9a47ae30f6d35ab6b6e875aa_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_a023344b9a47ae30f6d35ab6b6e875aa_3
   (Pulse.Lib.Spec.AVLTree.tree uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1))
  :named binder_x_a023344b9a47ae30f6d35ab6b6e875aa_3))
(declare-fun Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b))
  :named refinement_kinding_Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Spec.AVLTree.tree @u2 @x3))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46)
      (or
       ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
       (Valid
        ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
        (Prims.precedes
         @u2
         @u2
         (Pulse.Lib.Spec.AVLTree.cmp @u2 @x3)
         (Pulse.Lib.Spec.AVLTree.cmp @u2 x_33dc612b3d777bfe82c6ec71da99eded_1)
         @x4
         x_6d191ff230597fa6d79e2efc56d04509_2))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46)
       (and
        ;; def=Pulse.Lib.Spec.AVLTree.fst(44,27-44,34); use=Pulse.Lib.Spec.AVLTree.fst(44,27-44,34)
        (Valid
         ;; def=Pulse.Lib.Spec.AVLTree.fst(44,27-44,34); use=Pulse.Lib.Spec.AVLTree.fst(44,27-44,34)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Pulse.Lib.Spec.AVLTree.cmp @u2 @x3)
          (Pulse.Lib.Spec.AVLTree.cmp @u2 x_33dc612b3d777bfe82c6ec71da99eded_1)
          @x4
          x_6d191ff230597fa6d79e2efc56d04509_2))
        ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
        (Valid
         ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
         (Prims.precedes
          @u2
          @u2
          (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
          (Pulse.Lib.Spec.AVLTree.tree @u2 x_33dc612b3d777bfe82c6ec71da99eded_1)
          @x1
          x_a023344b9a47ae30f6d35ab6b6e875aa_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b))
  :named refinement_interpretation_Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b))
; haseq for Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b @u0 @x1 @x2))))
    :qid haseqTm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b))
  :named haseqTm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b))
(declare-fun Pulse.Lib.Spec.AVLTree.is_bst (Universe Term Term Term) Term)

; compare: cmp a -> x: tree a {compare << compare \/ compare === compare /\ x << x} -> bool
(declare-fun Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f (Universe) Term)
; kinding_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f))
  :named kinding_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f))
; interpretation_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
          (HasType @x4 (Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f.2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46); use=Pulse.Lib.Spec.AVLTree.fst(44,20-50,46)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f))
(declare-fun Pulse.Lib.Spec.AVLTree.is_bst@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14); use=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14); use=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.is_bst@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.Spec.AVLTree.is_bst @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.is_bst@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.Spec.AVLTree.is_bst @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.is_bst.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_bst@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.is_bst))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.is_bst))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14); use=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Spec.AVLTree.is_bst@tok @u0)
     (Tm_arrow_f49a6a5aed873891ee79a1cc0050ab3f @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_bst@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.is_bst))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.is_bst))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14); use=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.cmp @u0 @x1))
      (HasType @x3 (Tm_refine_37c9b20a0ab0fa73c3e5e52a3c5bf14b @u0 @x1 @x2)))
     (HasType (Pulse.Lib.Spec.AVLTree.is_bst @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_bst @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Spec.AVLTree.is_bst))
  :named typing_Pulse.Lib.Spec.AVLTree.is_bst))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Leaf? x) /\ ~(Node? x) ==> Prims.l_False) /\
;   (~(Leaf? x) ==>
;     (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;         x == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;         (compare << compare \/ b << x) /\
;         (Pulse.Lib.Spec.AVLTree.is_bst compare b ==> compare << compare \/ b << x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec is_bst’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.bool))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
      (and
       (implies
        ;; def=Pulse.Lib.Spec.AVLTree.fst(44,45-44,46); use=Pulse.Lib.Spec.AVLTree.fst(45,8-45,9)
        (and
         ;; def=Pulse.Lib.Spec.AVLTree.fst(44,45-44,46); use=Pulse.Lib.Spec.AVLTree.fst(45,8-45,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(44,45-44,46); use=Pulse.Lib.Spec.AVLTree.fst(45,8-45,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
            uu___293
            x_33dc612b3d777bfe82c6ec71da99eded_1
            x_a023344b9a47ae30f6d35ab6b6e875aa_3)))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(44,45-44,46); use=Pulse.Lib.Spec.AVLTree.fst(45,8-45,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(44,45-44,46); use=Pulse.Lib.Spec.AVLTree.fst(45,8-45,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Node
            uu___293
            x_33dc612b3d777bfe82c6ec71da99eded_1
            x_a023344b9a47ae30f6d35ab6b6e875aa_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
        (not
         ;; def=Pulse.Lib.Spec.AVLTree.fst(44,45-44,46); use=Pulse.Lib.Spec.AVLTree.fst(45,8-45,9)
         (BoxBool_proj_0
          (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
           uu___293
           x_33dc612b3d777bfe82c6ec71da99eded_1
           x_a023344b9a47ae30f6d35ab6b6e875aa_3)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_33dc612b3d777bfe82c6ec71da99eded_1)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (Pulse.Lib.Spec.AVLTree.tree uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Pulse.Lib.Spec.AVLTree.tree uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(44,45-47,24); use=Pulse.Lib.Spec.AVLTree.fst(45,8-47,24)
                  (=
                   x_a023344b9a47ae30f6d35ab6b6e875aa_3
                   (Pulse.Lib.Spec.AVLTree.Node
                    uu___293
                    x_33dc612b3d777bfe82c6ec71da99eded_1
                    @x1
                    @x2
                    @x3)))
                 ;; def=Pulse.Lib.Spec.AVLTree.fst(47,14-48,23); use=Pulse.Lib.Spec.AVLTree.fst(48,4-48,47)
                 (and
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46); use=Pulse.Lib.Spec.AVLTree.fst(48,19-48,23)
                  (or
                   label_2
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(48,19-48,23)
                   (Valid
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(48,19-48,23)
                    (Prims.precedes
                     uu___293
                     uu___293
                     (Pulse.Lib.Spec.AVLTree.cmp uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1)
                     (Pulse.Lib.Spec.AVLTree.cmp uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1)
                     x_6d191ff230597fa6d79e2efc56d04509_2
                     x_6d191ff230597fa6d79e2efc56d04509_2))
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(48,19-48,23)
                   (Valid
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(48,19-48,23)
                    (Prims.precedes
                     uu___293
                     uu___293
                     (Pulse.Lib.Spec.AVLTree.tree uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1)
                     (Pulse.Lib.Spec.AVLTree.tree uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1)
                     @x2
                     x_a023344b9a47ae30f6d35ab6b6e875aa_3)))
                  (implies
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(48,4-48,23); use=Pulse.Lib.Spec.AVLTree.fst(48,4-48,23)
                   (BoxBool_proj_0
                    (Pulse.Lib.Spec.AVLTree.is_bst
                     uu___293
                     x_33dc612b3d777bfe82c6ec71da99eded_1
                     x_6d191ff230597fa6d79e2efc56d04509_2
                     @x2))
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(44,27-50,46); use=Pulse.Lib.Spec.AVLTree.fst(48,42-48,47)
                   (or
                    label_3
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(48,42-48,47)
                    (Valid
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(48,42-48,47)
                     (Prims.precedes
                      uu___293
                      uu___293
                      (Pulse.Lib.Spec.AVLTree.cmp uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1)
                      (Pulse.Lib.Spec.AVLTree.cmp uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1)
                      x_6d191ff230597fa6d79e2efc56d04509_2
                      x_6d191ff230597fa6d79e2efc56d04509_2))
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(48,42-48,47)
                    (Valid
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(45,2-50,46); use=Pulse.Lib.Spec.AVLTree.fst(48,42-48,47)
                     (Prims.precedes
                      uu___293
                      uu___293
                      (Pulse.Lib.Spec.AVLTree.tree uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1)
                      (Pulse.Lib.Spec.AVLTree.tree uu___293 x_33dc612b3d777bfe82c6ec71da99eded_1)
                      @x3
                      x_a023344b9a47ae30f6d35ab6b6e875aa_3))))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.is_bst, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___80 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_954bf18a187de315606562e1ed49c9c5 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(57,38-57,70); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_954bf18a187de315606562e1ed49c9c5 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_954bf18a187de315606562e1ed49c9c5 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_954bf18a187de315606562e1ed49c9c5))
  :named refinement_kinding_Tm_refine_954bf18a187de315606562e1ed49c9c5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(57,38-57,70); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_954bf18a187de315606562e1ed49c9c5 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 Prims.bool)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(57,45-57,69); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
      (iff
       ;; def=Pulse.Lib.Spec.AVLTree.fst(57,45-57,54); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
       (= @x1 (BoxBool true))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(57,60-57,69); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
       (= @x3 (Pulse.Lib.Spec.AVLTree.Leaf @u2 @x4)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_954bf18a187de315606562e1ed49c9c5 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_954bf18a187de315606562e1ed49c9c5))
  :named refinement_interpretation_Tm_refine_954bf18a187de315606562e1ed49c9c5))
; haseq for Tm_refine_954bf18a187de315606562e1ed49c9c5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(57,38-57,70); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_954bf18a187de315606562e1ed49c9c5 @u0 @x1 @x2)))
     (Valid (Prims.hasEq U_zero Prims.bool)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_954bf18a187de315606562e1ed49c9c5 @u0 @x1 @x2))))
    :qid haseqTm_refine_954bf18a187de315606562e1ed49c9c5))
  :named haseqTm_refine_954bf18a187de315606562e1ed49c9c5))

; Encoding query formula : forall (a: Type) (r: Pulse.Lib.Spec.AVLTree.tree a).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (b: Prims.bool{b == true <==> r == Pulse.Lib.Spec.AVLTree.Leaf})).
;     (forall (x: b: Prims.bool{b == true <==> r == Pulse.Lib.Spec.AVLTree.Leaf}).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (r == Pulse.Lib.Spec.AVLTree.Leaf ==> r == Pulse.Lib.Spec.AVLTree.Leaf) /\
;     (~(Leaf? r) ==>
;       (forall (b: Pulse.Lib.Spec.AVLTree.tree a). r == b ==> ~(r == Pulse.Lib.Spec.AVLTree.Leaf)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let is_empty’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type uu___80)) (HasType @x1 (Pulse.Lib.Spec.AVLTree.tree uu___80 @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType
           @x2
           (Prims.pure_post U_zero (Tm_refine_954bf18a187de315606562e1ed49c9c5 uu___80 @x1 @x0)))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2)))
         ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
         (and
          (implies
           ;; def=Pulse.Lib.Spec.AVLTree.fst(57,25-59,7); use=Pulse.Lib.Spec.AVLTree.fst(58,7-59,7)
           (= @x1 (Pulse.Lib.Spec.AVLTree.Leaf uu___80 @x0))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(57,60-57,69); use=Pulse.Lib.Spec.AVLTree.fst(59,11-59,15)
           (or
            label_1
            ;; def=Pulse.Lib.Spec.AVLTree.fst(57,60-57,69); use=Pulse.Lib.Spec.AVLTree.fst(59,11-59,15)
            (= @x1 (Pulse.Lib.Spec.AVLTree.Leaf uu___80 @x0))))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
           (not
            ;; def=Pulse.Lib.Spec.AVLTree.fst(57,25-57,26); use=Pulse.Lib.Spec.AVLTree.fst(58,7-58,8)
            (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Leaf uu___80 @x0 @x1)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(58,1-60,13)
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree uu___80 @x0))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(57,25-60,4); use=Pulse.Lib.Spec.AVLTree.fst(58,7-60,4)
               (= @x1 @x3))
              ;; def=Pulse.Lib.Spec.AVLTree.fst(57,60-57,69); use=Pulse.Lib.Spec.AVLTree.fst(60,8-60,13)
              (or
               label_2
               ;; def=Pulse.Lib.Spec.AVLTree.fst(57,60-57,69); use=Pulse.Lib.Spec.AVLTree.fst(60,8-60,13)
               (not
                ;; def=Pulse.Lib.Spec.AVLTree.fst(57,60-57,69); use=Pulse.Lib.Spec.AVLTree.fst(60,8-60,13)
                (= @x1 (Pulse.Lib.Spec.AVLTree.Leaf uu___80 @x0)))))
             :qid @query.3)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.is_empty, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___198 () Universe)
; a : Type (Type)
(declare-fun x_cc3e19e731381d28437f8dd929303fb2_1 () Term)
; binder_x_cc3e19e731381d28437f8dd929303fb2_1
;;; Fact-ids: 
(assert
 (! (HasType x_cc3e19e731381d28437f8dd929303fb2_1 (Tm_type uu___198))
  :named binder_x_cc3e19e731381d28437f8dd929303fb2_1))
; r : Pulse.Lib.Spec.AVLTree.tree a (Pulse.Lib.Spec.AVLTree.tree a)
(declare-fun x_1b9ccae7ce46240f663058b3f8610b84_2 () Term)
; binder_x_1b9ccae7ce46240f663058b3f8610b84_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_1b9ccae7ce46240f663058b3f8610b84_2
   (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1))
  :named binder_x_1b9ccae7ce46240f663058b3f8610b84_2))
; x : a (a)
(declare-fun x_877b8276a707a0d7305290853caed4af_3 () Term)
; binder_x_877b8276a707a0d7305290853caed4af_3
;;; Fact-ids: 
(assert
 (! (HasType x_877b8276a707a0d7305290853caed4af_3 x_cc3e19e731381d28437f8dd929303fb2_1)
  :named binder_x_877b8276a707a0d7305290853caed4af_3))
(declare-fun Tm_refine_bb97eab597e6899d1a305cc050dc3a30 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_bb97eab597e6899d1a305cc050dc3a30 @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_bb97eab597e6899d1a305cc050dc3a30 @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_bb97eab597e6899d1a305cc050dc3a30))
  :named refinement_kinding_Tm_refine_bb97eab597e6899d1a305cc050dc3a30))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bb97eab597e6899d1a305cc050dc3a30 @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46)
      (or
       ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
       (Valid
        ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
        (Prims.precedes
         @u2
         @u2
         (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
         (Pulse.Lib.Spec.AVLTree.tree @u2 x_cc3e19e731381d28437f8dd929303fb2_1)
         @x4
         x_1b9ccae7ce46240f663058b3f8610b84_2))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46)
       (and
        ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25)
        (Valid
         ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
          (Pulse.Lib.Spec.AVLTree.tree @u2 x_cc3e19e731381d28437f8dd929303fb2_1)
          @x4
          x_1b9ccae7ce46240f663058b3f8610b84_2))
        ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
        (Valid
         ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
         (Prims.precedes
          @u2
          @u2
          @x3
          x_cc3e19e731381d28437f8dd929303fb2_1
          @x1
          x_877b8276a707a0d7305290853caed4af_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bb97eab597e6899d1a305cc050dc3a30 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_bb97eab597e6899d1a305cc050dc3a30))
  :named refinement_interpretation_Tm_refine_bb97eab597e6899d1a305cc050dc3a30))
; haseq for Tm_refine_bb97eab597e6899d1a305cc050dc3a30
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_bb97eab597e6899d1a305cc050dc3a30 @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_bb97eab597e6899d1a305cc050dc3a30 @u0 @x1 @x2))))
    :qid haseqTm_refine_bb97eab597e6899d1a305cc050dc3a30))
  :named haseqTm_refine_bb97eab597e6899d1a305cc050dc3a30))
(declare-fun Pulse.Lib.Spec.AVLTree.mem (Universe Term Term Term) Term)

; r: tree a -> x: a{r << r \/ r === r /\ x << x} -> prop
(declare-fun Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f (Universe) Term)
; kinding_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f))
  :named kinding_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f))
; interpretation_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2))
          (HasType @x4 (Tm_refine_bb97eab597e6899d1a305cc050dc3a30 @u1 @x2 @x3)))
         (HasType (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) Prims.prop))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f.2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46); use=Pulse.Lib.Spec.AVLTree.fst(64,17-68,46)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f))
(declare-fun Pulse.Lib.Spec.AVLTree.mem@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(64,8-64,11); use=Pulse.Lib.Spec.AVLTree.fst(64,8-64,11)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(64,8-64,11); use=Pulse.Lib.Spec.AVLTree.fst(64,8-64,11)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.mem@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.Spec.AVLTree.mem @u0 @x1 @x2 @x3))
      :pattern ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.mem@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.Spec.AVLTree.mem @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.mem.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.mem@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.mem))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.mem))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(64,8-64,11); use=Pulse.Lib.Spec.AVLTree.fst(64,8-64,11)
  (forall ((@u0 Universe))
   (! (HasType (Pulse.Lib.Spec.AVLTree.mem@tok @u0) (Tm_arrow_a2700a631b821e4b24aff2cc9e18b82f @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.mem@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.mem))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.mem))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(64,8-64,11); use=Pulse.Lib.Spec.AVLTree.fst(64,8-64,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
      (HasType @x3 (Tm_refine_bb97eab597e6899d1a305cc050dc3a30 @u0 @x1 @x2)))
     (HasType (Pulse.Lib.Spec.AVLTree.mem @u0 @x1 @x2 @x3) Prims.prop))
    :pattern ((Pulse.Lib.Spec.AVLTree.mem @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Spec.AVLTree.mem))
  :named typing_Pulse.Lib.Spec.AVLTree.mem))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.prop).
;   (forall (x: Prims.prop). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Leaf? r) /\ ~(Node? r) ==> Prims.l_False) /\
;   (~(Leaf? r) ==>
;     (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;         r == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;         (~(b == x) ==> b << r \/ b === r /\ x << x) /\
;         (~(b == x \/ Pulse.Lib.Spec.AVLTree.mem b x) ==> b << r \/ b === r /\ x << x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec mem’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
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
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
      (and
       (implies
        ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(65,8-65,9)
        (and
         ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(65,8-65,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(65,8-65,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
            uu___198
            x_cc3e19e731381d28437f8dd929303fb2_1
            x_1b9ccae7ce46240f663058b3f8610b84_2)))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(65,8-65,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(65,8-65,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Node
            uu___198
            x_cc3e19e731381d28437f8dd929303fb2_1
            x_1b9ccae7ce46240f663058b3f8610b84_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
        (not
         ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(65,8-65,9)
         (BoxBool_proj_0
          (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
           uu___198
           x_cc3e19e731381d28437f8dd929303fb2_1
           x_1b9ccae7ce46240f663058b3f8610b84_2)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_cc3e19e731381d28437f8dd929303fb2_1)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-67,24); use=Pulse.Lib.Spec.AVLTree.fst(65,8-67,24)
                  (=
                   x_1b9ccae7ce46240f663058b3f8610b84_2
                   (Pulse.Lib.Spec.AVLTree.Node
                    uu___198
                    x_cc3e19e731381d28437f8dd929303fb2_1
                    @x1
                    @x2
                    @x3)))
                 ;; def=Pulse.Lib.Spec.AVLTree.fst(64,36-68,32); use=Pulse.Lib.Spec.AVLTree.fst(68,4-68,46)
                 (and
                  (implies
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(68,4-68,15); use=Pulse.Lib.Spec.AVLTree.fst(68,4-68,15)
                   (not
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(68,4-68,15); use=Pulse.Lib.Spec.AVLTree.fst(68,4-68,15)
                    (= @x1 x_877b8276a707a0d7305290853caed4af_3))
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,30-68,31)
                   (or
                    label_2
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,30-68,31)
                    (Valid
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,30-68,31)
                     (Prims.precedes
                      uu___198
                      uu___198
                      (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1)
                      (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1)
                      @x3
                      x_1b9ccae7ce46240f663058b3f8610b84_2))
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,30-68,31)
                    (and
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(68,30-68,31)
                     (Valid
                      ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(68,30-68,31)
                      (Prims.op_Equals_Equals_Equals
                       uu___198
                       (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1)
                       (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1)
                       @x3
                       x_1b9ccae7ce46240f663058b3f8610b84_2))
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,30-68,31)
                     (Valid
                      ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,30-68,31)
                      (Prims.precedes
                       uu___198
                       uu___198
                       x_cc3e19e731381d28437f8dd929303fb2_1
                       x_cc3e19e731381d28437f8dd929303fb2_1
                       x_877b8276a707a0d7305290853caed4af_3
                       x_877b8276a707a0d7305290853caed4af_3)))))
                  (implies
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(68,4-68,32); use=Pulse.Lib.Spec.AVLTree.fst(68,4-68,32)
                   (not
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(68,4-68,32); use=Pulse.Lib.Spec.AVLTree.fst(68,4-68,32)
                    (or
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(68,4-68,15); use=Pulse.Lib.Spec.AVLTree.fst(68,4-68,15)
                     (= @x1 x_877b8276a707a0d7305290853caed4af_3)
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(68,19-68,32); use=Pulse.Lib.Spec.AVLTree.fst(68,19-68,32)
                     (Valid
                      ;; def=Pulse.Lib.Spec.AVLTree.fst(68,19-68,32); use=Pulse.Lib.Spec.AVLTree.fst(68,19-68,32)
                      (Pulse.Lib.Spec.AVLTree.mem
                       uu___198
                       x_cc3e19e731381d28437f8dd929303fb2_1
                       @x3
                       x_877b8276a707a0d7305290853caed4af_3))))
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,45-68,46)
                   (or
                    label_3
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,45-68,46)
                    (Valid
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,45-68,46)
                     (Prims.precedes
                      uu___198
                      uu___198
                      (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1)
                      (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1)
                      @x2
                      x_1b9ccae7ce46240f663058b3f8610b84_2))
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,45-68,46)
                    (and
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(68,45-68,46)
                     (Valid
                      ;; def=Pulse.Lib.Spec.AVLTree.fst(64,24-64,25); use=Pulse.Lib.Spec.AVLTree.fst(68,45-68,46)
                      (Prims.op_Equals_Equals_Equals
                       uu___198
                       (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1)
                       (Pulse.Lib.Spec.AVLTree.tree uu___198 x_cc3e19e731381d28437f8dd929303fb2_1)
                       @x2
                       x_1b9ccae7ce46240f663058b3f8610b84_2))
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,45-68,46)
                     (Valid
                      ;; def=Pulse.Lib.Spec.AVLTree.fst(65,2-68,46); use=Pulse.Lib.Spec.AVLTree.fst(68,45-68,46)
                      (Prims.precedes
                       uu___198
                       uu___198
                       x_cc3e19e731381d28437f8dd929303fb2_1
                       x_cc3e19e731381d28437f8dd929303fb2_1
                       x_877b8276a707a0d7305290853caed4af_3
                       x_877b8276a707a0d7305290853caed4af_3)))))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.mem, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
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
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_GreaterThan (Term Term) Term)
(declare-fun Prims.op_GreaterThanOrEqual (Term Term) Term)
(declare-fun Prims.op_LessThan (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.unit () Term)
(declare-fun Pulse.Lib.Spec.AVLTree.bst (Universe Term Term) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.forall_keys (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented
 (Fuel Universe Term Term Term)
 Term)
(declare-fun Pulse.Lib.Spec.AVLTree.is_bst (Universe Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented (Fuel Universe Term Term Term) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.key_left (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.key_left@tok (Universe) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.key_right (Universe Term Term Term Term) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.key_right@tok (Universe) Term)
; compare: cmp a -> root: a -> key: a -> bool
(declare-fun Tm_arrow_d99643d12d2838232ab3af044599988a (Universe) Term)
; _: a -> bool
(declare-fun Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 (Term Universe) Term)
(declare-fun Tm_refine_7a950a2f63adb0f0f76fafba9db7662a (Universe Term Term) Term)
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
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.forall_keys; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19); use=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.forall_keys @u0 @x1 @x2 @x3)
     (Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Spec.AVLTree.forall_keys @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented))
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14); use=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.is_bst @u0 @x1 @x2 @x3)
     (Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_bst @u0 @x1 @x2 @x3))
    :qid @fuel_correspondence_Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.forall_keys; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19); use=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14); use=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
     (Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented ZFuel @u1 @x2 @x3 @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid @fuel_irrelevance_Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_783cca4cda6f8dc2fc558362a897dfa4))
  :named @kick_partial_app_783cca4cda6f8dc2fc558362a897dfa4))
; kick_partial_app
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_ea4d4f4068d59ea6167912617747c0f9))
  :named @kick_partial_app_ea4d4f4068d59ea6167912617747c0f9))
; interpretation_Tm_arrow_d99643d12d2838232ab3af044599988a
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.key_left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(38,15-38,38); use=Pulse.Lib.Spec.AVLTree.fst(38,18-39,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d99643d12d2838232ab3af044599988a @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(38,15-38,38); use=Pulse.Lib.Spec.AVLTree.fst(38,18-39,21)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
          (HasType @x4 @x2)
          (HasType @x5 @x2))
         (HasType (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5) Prims.bool))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_d99643d12d2838232ab3af044599988a.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(38,15-38,38); use=Pulse.Lib.Spec.AVLTree.fst(38,18-39,21)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_d99643d12d2838232ab3af044599988a.2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(38,15-38,38); use=Pulse.Lib.Spec.AVLTree.fst(38,18-39,21)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_d99643d12d2838232ab3af044599988a.3))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(38,15-38,38); use=Pulse.Lib.Spec.AVLTree.fst(38,18-39,21)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
          (HasType @x4 @x2))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_d99643d12d2838232ab3af044599988a.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d99643d12d2838232ab3af044599988a @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_d99643d12d2838232ab3af044599988a))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_d99643d12d2838232ab3af044599988a))
; interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.forall_keys; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (HasType (ApplyTT @x0 @x3) Prims.bool))
        :pattern ((ApplyTT @x0 @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u2)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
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
; Equation for Pulse.Lib.Spec.AVLTree.bst
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(52,4-52,7); use=Pulse.Lib.Spec.AVLTree.fst(52,4-52,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.bst @u0 @x1 @x2)
     (Tm_refine_7a950a2f63adb0f0f76fafba9db7662a @u0 @x1 @x2))
    :pattern ((Pulse.Lib.Spec.AVLTree.bst @u0 @x1 @x2))
    :qid equation_Pulse.Lib.Spec.AVLTree.bst))
  :named equation_Pulse.Lib.Spec.AVLTree.bst))
; Equation for Pulse.Lib.Spec.AVLTree.key_left
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.key_left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(38,4-38,12); use=Pulse.Lib.Spec.AVLTree.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4)
     (Prims.op_GreaterThanOrEqual (ApplyTT (ApplyTT @x2 @x3) @x4) (BoxInt 0)))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.Spec.AVLTree.key_left))
  :named equation_Pulse.Lib.Spec.AVLTree.key_left))
; Equation for Pulse.Lib.Spec.AVLTree.key_right
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.key_right; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(41,4-41,13); use=Pulse.Lib.Spec.AVLTree.fst(41,4-41,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4)
     (Prims.op_LessThanOrEqual (ApplyTT (ApplyTT @x2 @x3) @x4) (BoxInt 0)))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid equation_Pulse.Lib.Spec.AVLTree.key_right))
  :named equation_Pulse.Lib.Spec.AVLTree.key_right))
; Equation for fuel-instrumented recursive function: Pulse.Lib.Spec.AVLTree.forall_keys
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.forall_keys; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19); use=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2))
      (HasType @x4 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1)))
     (=
      (Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x3))
       (ite
        (is-Pulse.Lib.Spec.AVLTree.Leaf @lb5)
        (BoxBool true)
        (ite
         (is-Pulse.Lib.Spec.AVLTree.Node @lb5)
         (Prims.op_AmpAmp
          (Prims.op_AmpAmp
           (ApplyTT @x4 (Pulse.Lib.Spec.AVLTree.Node_@data @lb5))
           (Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented
            @u0
            @u1
            @x2
            (Pulse.Lib.Spec.AVLTree.Node_@left @lb5)
            @x4))
          (Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented
           @u0
           @u1
           @x2
           (Pulse.Lib.Spec.AVLTree.Node_@right @lb5)
           @x4))
         Tm_unit)))))
    :weight 0
    :pattern ((Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented))
; Equation for fuel-instrumented recursive function: Pulse.Lib.Spec.AVLTree.is_bst
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14); use=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
      (HasType @x4 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
     (=
      (Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4)
      (let ((@lb5 @x4))
       (ite
        (is-Pulse.Lib.Spec.AVLTree.Leaf @lb5)
        (BoxBool true)
        (ite
         (is-Pulse.Lib.Spec.AVLTree.Node @lb5)
         (Prims.op_AmpAmp
          (Prims.op_AmpAmp
           (Prims.op_AmpAmp
            (Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented
             @u0
             @u1
             @x2
             @x3
             (Pulse.Lib.Spec.AVLTree.Node_@left @lb5))
            (Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented
             @u0
             @u1
             @x2
             @x3
             (Pulse.Lib.Spec.AVLTree.Node_@right @lb5)))
           (Pulse.Lib.Spec.AVLTree.forall_keys
            @u1
            @x2
            (Pulse.Lib.Spec.AVLTree.Node_@left @lb5)
            (ApplyTT
             (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u1) @x2) @x3)
             (Pulse.Lib.Spec.AVLTree.Node_@data @lb5))))
          (Pulse.Lib.Spec.AVLTree.forall_keys
           @u1
           @x2
           (Pulse.Lib.Spec.AVLTree.Node_@right @lb5)
           (ApplyTT
            (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u1) @x2) @x3)
            (Pulse.Lib.Spec.AVLTree.Node_@data @lb5))))
         Tm_unit)))))
    :weight 0
    :pattern ((Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4))
    :qid equation_with_fuel_Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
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
; function token typing
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named function_token_typing_Prims.unit))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.key_left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(38,4-38,12); use=Pulse.Lib.Spec.AVLTree.fst(38,4-38,12)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Spec.AVLTree.key_left@tok @u0)
     (Tm_arrow_d99643d12d2838232ab3af044599988a @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.key_left))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.key_left))
; function token typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.key_right; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(41,4-41,13); use=Pulse.Lib.Spec.AVLTree.fst(41,4-41,13)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Spec.AVLTree.key_right@tok @u0)
     (Tm_arrow_d99643d12d2838232ab3af044599988a @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.key_right))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.key_right))
; haseq for Tm_refine_7a950a2f63adb0f0f76fafba9db7662a
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(52,32-52,55); use=Pulse.Lib.Spec.AVLTree.fst(52,32-52,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_7a950a2f63adb0f0f76fafba9db7662a @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_7a950a2f63adb0f0f76fafba9db7662a @u0 @x1 @x2))))
    :qid haseqTm_refine_7a950a2f63adb0f0f76fafba9db7662a))
  :named haseqTm_refine_7a950a2f63adb0f0f76fafba9db7662a))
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
; kinding_Tm_arrow_d99643d12d2838232ab3af044599988a
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.key_left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(38,15-38,38); use=Pulse.Lib.Spec.AVLTree.fst(38,18-39,21)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d99643d12d2838232ab3af044599988a @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d99643d12d2838232ab3af044599988a @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d99643d12d2838232ab3af044599988a))
  :named kinding_Tm_arrow_d99643d12d2838232ab3af044599988a))
; kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.forall_keys; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,22-32,59); use=Pulse.Lib.Spec.AVLTree.fst(32,50-32,59)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
  :named kinding_Tm_arrow_e9947a073f7ba71fb58337fb93d0f966))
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
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_GreaterThan @x0 @x1) (BoxBool (> (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid primitive_Prims.op_GreaterThan))
  :named primitive_Prims.op_GreaterThan))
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
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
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
; refinement_interpretation
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(52,32-52,55); use=Pulse.Lib.Spec.AVLTree.fst(52,32-52,55)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7a950a2f63adb0f0f76fafba9db7662a @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Spec.AVLTree.tree @u2 @x3))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54)
      (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.is_bst @u2 @x3 @x4 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_7a950a2f63adb0f0f76fafba9db7662a @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_7a950a2f63adb0f0f76fafba9db7662a))
  :named refinement_interpretation_Tm_refine_7a950a2f63adb0f0f76fafba9db7662a))
; refinement kinding
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(52,32-52,55); use=Pulse.Lib.Spec.AVLTree.fst(52,32-52,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_7a950a2f63adb0f0f76fafba9db7662a @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_7a950a2f63adb0f0f76fafba9db7662a @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_7a950a2f63adb0f0f76fafba9db7662a))
  :named refinement_kinding_Tm_refine_7a950a2f63adb0f0f76fafba9db7662a))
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
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.forall_keys; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19); use=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2))
      (HasType @x4 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x2 @u1)))
     (HasType (Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.forall_keys.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14); use=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
      (HasType @x4 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
     (HasType (Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented @u0 @u1 @x2 @x3 @x4) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented @u0 @u1 @x2 @x3 @x4))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.is_bst.fuel_instrumented))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.key_left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(38,4-38,12); use=Pulse.Lib.Spec.AVLTree.fst(38,4-38,12)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(38,4-38,12); use=Pulse.Lib.Spec.AVLTree.fst(38,4-38,12)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
        @x4)
       (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.key_left.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.key_left))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.key_left))
; Name-token correspondence
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.key_right; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(41,4-41,13); use=Pulse.Lib.Spec.AVLTree.fst(41,4-41,13)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(41,4-41,13); use=Pulse.Lib.Spec.AVLTree.fst(41,4-41,13)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
        @x4)
       (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.key_right.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.key_right))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.key_right))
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
;;; Fact-ids: Name Prims.op_GreaterThan; Namespace Prims
(assert
 (! ;; def=Prims.fst(538,4-538,18); use=Prims.fst(538,4-538,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_GreaterThan @x0 @x1) Prims.bool))
    :pattern ((Prims.op_GreaterThan @x0 @x1))
    :qid typing_Prims.op_GreaterThan))
  :named typing_Prims.op_GreaterThan))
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
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (HasType Prims.unit Prims.eqtype) :named typing_Prims.unit))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(52,4-52,7); use=Pulse.Lib.Spec.AVLTree.fst(52,4-52,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Spec.AVLTree.cmp @u0 @x1)))
     (HasType (Pulse.Lib.Spec.AVLTree.bst @u0 @x1 @x2) (Tm_type @u0)))
    :pattern ((Pulse.Lib.Spec.AVLTree.bst @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.bst))
  :named typing_Pulse.Lib.Spec.AVLTree.bst))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.forall_keys; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19); use=Pulse.Lib.Spec.AVLTree.fst(32,8-32,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
      (HasType @x3 (Tm_arrow_e9947a073f7ba71fb58337fb93d0f966 @x1 @u0)))
     (HasType (Pulse.Lib.Spec.AVLTree.forall_keys @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.forall_keys @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Spec.AVLTree.forall_keys))
  :named typing_Pulse.Lib.Spec.AVLTree.forall_keys))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14); use=Pulse.Lib.Spec.AVLTree.fst(44,8-44,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.cmp @u0 @x1))
      (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
     (HasType (Pulse.Lib.Spec.AVLTree.is_bst @u0 @x1 @x2 @x3) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_bst @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Spec.AVLTree.is_bst))
  :named typing_Pulse.Lib.Spec.AVLTree.is_bst))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.key_left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(38,4-38,12); use=Pulse.Lib.Spec.AVLTree.fst(38,4-38,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.cmp @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Spec.AVLTree.key_left))
  :named typing_Pulse.Lib.Spec.AVLTree.key_left))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.key_right; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(41,4-41,13); use=Pulse.Lib.Spec.AVLTree.fst(41,4-41,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.cmp @u0 @x1))
      (HasType @x3 @x1)
      (HasType @x4 @x1))
     (HasType (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Spec.AVLTree.key_right))
  :named typing_Pulse.Lib.Spec.AVLTree.key_right))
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
(declare-fun uu___416 () Universe)
; a : Type (Type)
(declare-fun x_fb38e5e235dd4041a828e48252e40d2f_1 () Term)
; binder_x_fb38e5e235dd4041a828e48252e40d2f_1
;;; Fact-ids: 
(assert
 (! (HasType x_fb38e5e235dd4041a828e48252e40d2f_1 (Tm_type uu___416))
  :named binder_x_fb38e5e235dd4041a828e48252e40d2f_1))
; cmp : Pulse.Lib.Spec.AVLTree.cmp a (Pulse.Lib.Spec.AVLTree.cmp a)
(declare-fun x_490304403bc30774c44fcbc2aaa81933_2 () Term)
; binder_x_490304403bc30774c44fcbc2aaa81933_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_490304403bc30774c44fcbc2aaa81933_2
   (Pulse.Lib.Spec.AVLTree.cmp uu___416 x_fb38e5e235dd4041a828e48252e40d2f_1))
  :named binder_x_490304403bc30774c44fcbc2aaa81933_2))
; x : Pulse.Lib.Spec.AVLTree.bst a cmp (Pulse.Lib.Spec.AVLTree.bst a cmp)
(declare-fun x_f21a24d69bdb5aecdfda86b51ab8da45_3 () Term)
; binder_x_f21a24d69bdb5aecdfda86b51ab8da45_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_f21a24d69bdb5aecdfda86b51ab8da45_3
   (Pulse.Lib.Spec.AVLTree.bst
    uu___416
    x_fb38e5e235dd4041a828e48252e40d2f_1
    x_490304403bc30774c44fcbc2aaa81933_2))
  :named binder_x_f21a24d69bdb5aecdfda86b51ab8da45_3))
; key : a (a)
(declare-fun x_742d0e0c3cabc941eb597adff34908ba_4 () Term)
; binder_x_742d0e0c3cabc941eb597adff34908ba_4
;;; Fact-ids: 
(assert
 (! (HasType x_742d0e0c3cabc941eb597adff34908ba_4 x_fb38e5e235dd4041a828e48252e40d2f_1)
  :named binder_x_742d0e0c3cabc941eb597adff34908ba_4))
(declare-fun Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6))
  :named refinement_kinding_Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13)
      (or
       ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
       (Valid
        ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
        (Prims.precedes
         @u2
         @u2
         (Pulse.Lib.Spec.AVLTree.cmp @u2 @x3)
         (Pulse.Lib.Spec.AVLTree.cmp @u2 x_fb38e5e235dd4041a828e48252e40d2f_1)
         @x4
         x_490304403bc30774c44fcbc2aaa81933_2))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13)
       (and
        ;; def=Pulse.Lib.Spec.AVLTree.fst(70,31-70,34); use=Pulse.Lib.Spec.AVLTree.fst(70,31-70,34)
        (Valid
         ;; def=Pulse.Lib.Spec.AVLTree.fst(70,31-70,34); use=Pulse.Lib.Spec.AVLTree.fst(70,31-70,34)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Pulse.Lib.Spec.AVLTree.cmp @u2 @x3)
          (Pulse.Lib.Spec.AVLTree.cmp @u2 x_fb38e5e235dd4041a828e48252e40d2f_1)
          @x4
          x_490304403bc30774c44fcbc2aaa81933_2))
        ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,43-77,13)
        (or
         ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
         (Valid
          ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
          (Prims.precedes
           @u2
           @u2
           (Pulse.Lib.Spec.AVLTree.bst @u2 @x3 @x4)
           (Pulse.Lib.Spec.AVLTree.bst
            @u2
            x_fb38e5e235dd4041a828e48252e40d2f_1
            x_490304403bc30774c44fcbc2aaa81933_2)
           @x5
           x_f21a24d69bdb5aecdfda86b51ab8da45_3))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,43-77,13)
         (and
          ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44)
          (Valid
           ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44)
           (Prims.op_Equals_Equals_Equals
            @u2
            (Pulse.Lib.Spec.AVLTree.bst @u2 @x3 @x4)
            (Pulse.Lib.Spec.AVLTree.bst
             @u2
             x_fb38e5e235dd4041a828e48252e40d2f_1
             x_490304403bc30774c44fcbc2aaa81933_2)
            @x5
            x_f21a24d69bdb5aecdfda86b51ab8da45_3))
          ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
          (Valid
           ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
           (Prims.precedes
            @u2
            @u2
            @x3
            x_fb38e5e235dd4041a828e48252e40d2f_1
            @x1
            x_742d0e0c3cabc941eb597adff34908ba_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6))
  :named refinement_interpretation_Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6))
; haseq for Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_f5cd41eb2693f34b1d862353c9ea67d6))
  :named haseqTm_refine_f5cd41eb2693f34b1d862353c9ea67d6))
(declare-fun Pulse.Lib.Spec.AVLTree.bst_search (Universe Term Term Term Term) Term)

; cmp: cmp a -> x: bst a cmp -> key: a{cmp << cmp \/ cmp === cmp /\ (x << x \/ x === x /\ key << key)}   -> option a
(declare-fun Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e (Universe) Term)
; kinding_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e))
  :named kinding_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e))
; interpretation_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
          (HasType @x4 (Pulse.Lib.Spec.AVLTree.bst @u1 @x2 @x3))
          (HasType @x5 (Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6 @u1 @x2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (FStar.Pervasives.Native.option @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e.2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e.3))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13); use=Pulse.Lib.Spec.AVLTree.fst(70,24-77,13)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
          (HasType @x4 (Pulse.Lib.Spec.AVLTree.bst @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e))
(declare-fun Pulse.Lib.Spec.AVLTree.bst_search@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(70,8-70,18); use=Pulse.Lib.Spec.AVLTree.fst(70,8-70,18)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(70,8-70,18); use=Pulse.Lib.Spec.AVLTree.fst(70,8-70,18)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.bst_search@tok @u0) @x1) @x2) @x3)
        @x4)
       (Pulse.Lib.Spec.AVLTree.bst_search @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.bst_search@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((Pulse.Lib.Spec.AVLTree.bst_search @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.bst_search.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.bst_search@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.bst_search))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.bst_search))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(70,8-70,18); use=Pulse.Lib.Spec.AVLTree.fst(70,8-70,18)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Spec.AVLTree.bst_search@tok @u0)
     (Tm_arrow_932925f67a6e02c30a92c8a68b0adc1e @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.bst_search@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.bst_search))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.bst_search))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(70,8-70,18); use=Pulse.Lib.Spec.AVLTree.fst(70,8-70,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.cmp @u0 @x1))
      (HasType @x3 (Pulse.Lib.Spec.AVLTree.bst @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_f5cd41eb2693f34b1d862353c9ea67d6 @u0 @x1 @x2 @x3)))
     (HasType
      (Pulse.Lib.Spec.AVLTree.bst_search @u0 @x1 @x2 @x3 @x4)
      (FStar.Pervasives.Native.option @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.bst_search @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Spec.AVLTree.bst_search))
  :named typing_Pulse.Lib.Spec.AVLTree.bst_search))
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (FStar.Pervasives.Native.option a)).
;   (forall (x: FStar.Pervasives.Native.option a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Leaf? x) /\ ~(Node? x) ==> Prims.l_False) /\
;   (~(Leaf? x) ==>
;     (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;         x == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;         (forall (b: Prims.int).
;             cmp b key == b ==>
;             (forall (k: Prims.pure_post (FStar.Pervasives.Native.option a)).
;                 (forall (x: FStar.Pervasives.Native.option a). {:pattern Prims.guard_free (k x)} k x
;                 ) ==>
;                 (b < 0 == true ==>
;                   Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                   (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                       b == any_result ==> cmp << cmp \/ (b << x \/ b === x /\ key << key))) /\
;                 (~(b < 0 = true) ==>
;                   (forall (b: Prims.bool).
;                       b < 0 == b ==>
;                       (forall (k: Prims.pure_post (FStar.Pervasives.Native.option a)).
;                           (forall (x: FStar.Pervasives.Native.option a).
;                               {:pattern Prims.guard_free (k x)}
;                               k x) ==>
;                           b > 0 == true ==>
;                           Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                           (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                               b == any_result ==> cmp << cmp \/ (b << x \/ b === x /\ key << key))))
;                 )))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec bst_search’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post
         uu___416
         (FStar.Pervasives.Native.option uu___416 x_fb38e5e235dd4041a828e48252e40d2f_1)))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
      (and
       (implies
        ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(71,8-71,9)
        (and
         ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(71,8-71,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(71,8-71,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
            uu___416
            x_fb38e5e235dd4041a828e48252e40d2f_1
            x_f21a24d69bdb5aecdfda86b51ab8da45_3)))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(71,8-71,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(71,8-71,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Node
            uu___416
            x_fb38e5e235dd4041a828e48252e40d2f_1
            x_f21a24d69bdb5aecdfda86b51ab8da45_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
        (not
         ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(71,8-71,9)
         (BoxBool_proj_0
          (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
           uu___416
           x_fb38e5e235dd4041a828e48252e40d2f_1
           x_f21a24d69bdb5aecdfda86b51ab8da45_3)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_fb38e5e235dd4041a828e48252e40d2f_1)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (Pulse.Lib.Spec.AVLTree.tree uu___416 x_fb38e5e235dd4041a828e48252e40d2f_1))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Pulse.Lib.Spec.AVLTree.tree uu___416 x_fb38e5e235dd4041a828e48252e40d2f_1))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-73,24); use=Pulse.Lib.Spec.AVLTree.fst(71,8-73,24)
                  (=
                   x_f21a24d69bdb5aecdfda86b51ab8da45_3
                   (Pulse.Lib.Spec.AVLTree.Node
                    uu___416
                    x_fb38e5e235dd4041a828e48252e40d2f_1
                    @x1
                    @x2
                    @x3)))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.int)
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(74,8-74,28); use=Pulse.Lib.Spec.AVLTree.fst(74,8-74,28)
                     (=
                      (ApplyTT
                       (ApplyTT x_490304403bc30774c44fcbc2aaa81933_2 @x1)
                       x_742d0e0c3cabc941eb597adff34908ba_4)
                      @x4))
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (Prims.pure_post
                          uu___416
                          (FStar.Pervasives.Native.option
                           uu___416
                           x_fb38e5e235dd4041a828e48252e40d2f_1)))
                        ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                        (forall ((@x6 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                           (ApplyTT @x5 @x6))
                          :pattern ((ApplyTT @x5 @x6))
                          :qid @query.7)))
                       ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                       (and
                        (implies
                         ;; def=Pulse.Lib.Spec.AVLTree.fst(75,7-75,16); use=Pulse.Lib.Spec.AVLTree.fst(75,7-75,16)
                         (= (Prims.op_LessThan @x4 (BoxInt 0)) (BoxBool true))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                         (and
                          ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(75,37-75,42)
                          (or
                           label_2
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(75,37-75,42)
                           (BoxBool_proj_0
                            (Pulse.Lib.Spec.AVLTree.is_bst
                             uu___416
                             x_fb38e5e235dd4041a828e48252e40d2f_1
                             x_490304403bc30774c44fcbc2aaa81933_2
                             @x3)))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType
                               @x6
                               (Pulse.Lib.Spec.AVLTree.tree
                                uu___416
                                x_fb38e5e235dd4041a828e48252e40d2f_1))
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-73,24); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                              (= @x3 @x6))
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13); use=Pulse.Lib.Spec.AVLTree.fst(75,43-75,46)
                             (or
                              label_3
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(75,43-75,46)
                              (Valid
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(75,43-75,46)
                               (Prims.precedes
                                uu___416
                                uu___416
                                (Pulse.Lib.Spec.AVLTree.cmp
                                 uu___416
                                 x_fb38e5e235dd4041a828e48252e40d2f_1)
                                (Pulse.Lib.Spec.AVLTree.cmp
                                 uu___416
                                 x_fb38e5e235dd4041a828e48252e40d2f_1)
                                x_490304403bc30774c44fcbc2aaa81933_2
                                x_490304403bc30774c44fcbc2aaa81933_2))
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(75,43-75,46)
                              (Valid
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(75,43-75,46)
                               (Prims.precedes
                                uu___416
                                uu___416
                                (Pulse.Lib.Spec.AVLTree.bst
                                 uu___416
                                 x_fb38e5e235dd4041a828e48252e40d2f_1
                                 x_490304403bc30774c44fcbc2aaa81933_2)
                                (Pulse.Lib.Spec.AVLTree.bst
                                 uu___416
                                 x_fb38e5e235dd4041a828e48252e40d2f_1
                                 x_490304403bc30774c44fcbc2aaa81933_2)
                                @x3
                                x_f21a24d69bdb5aecdfda86b51ab8da45_3))
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-77,13); use=Pulse.Lib.Spec.AVLTree.fst(75,43-75,46)
                              (and
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(75,43-75,46)
                               (Valid
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(75,43-75,46)
                                (Prims.op_Equals_Equals_Equals
                                 uu___416
                                 (Pulse.Lib.Spec.AVLTree.bst
                                  uu___416
                                  x_fb38e5e235dd4041a828e48252e40d2f_1
                                  x_490304403bc30774c44fcbc2aaa81933_2)
                                 (Pulse.Lib.Spec.AVLTree.bst
                                  uu___416
                                  x_fb38e5e235dd4041a828e48252e40d2f_1
                                  x_490304403bc30774c44fcbc2aaa81933_2)
                                 @x3
                                 x_f21a24d69bdb5aecdfda86b51ab8da45_3))
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(75,43-75,46)
                               (Valid
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(75,43-75,46)
                                (Prims.precedes
                                 uu___416
                                 uu___416
                                 x_fb38e5e235dd4041a828e48252e40d2f_1
                                 x_fb38e5e235dd4041a828e48252e40d2f_1
                                 x_742d0e0c3cabc941eb597adff34908ba_4
                                 x_742d0e0c3cabc941eb597adff34908ba_4)))))
                            :qid @query.8))))
                        (implies
                         ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                         (not
                          ;; def=Pulse.Lib.Spec.AVLTree.fst(75,7-75,16); use=Pulse.Lib.Spec.AVLTree.fst(75,7-75,16)
                          (= (Prims.op_LessThan @x4 (BoxInt 0)) (BoxBool true)))
                         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.bool)
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(75,7-77,13); use=Pulse.Lib.Spec.AVLTree.fst(75,7-77,13)
                             (= (Prims.op_LessThan @x4 (BoxInt 0)) @x6))
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (Prims.pure_post
                                  uu___416
                                  (FStar.Pervasives.Native.option
                                   uu___416
                                   x_fb38e5e235dd4041a828e48252e40d2f_1)))
                                ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                                (forall ((@x8 Term))
                                 (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                                  (Valid
                                   ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                                   (ApplyTT @x7 @x8))
                                  :pattern ((ApplyTT @x7 @x8))
                                  :qid @query.11))
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(76,7-76,16); use=Pulse.Lib.Spec.AVLTree.fst(76,7-76,16)
                                (= (Prims.op_GreaterThan @x4 (BoxInt 0)) (BoxBool true)))
                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                               (and
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(76,37-76,41)
                                (or
                                 label_4
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(76,37-76,41)
                                 (BoxBool_proj_0
                                  (Pulse.Lib.Spec.AVLTree.is_bst
                                   uu___416
                                   x_fb38e5e235dd4041a828e48252e40d2f_1
                                   x_490304403bc30774c44fcbc2aaa81933_2
                                   @x2)))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x8
                                     (Pulse.Lib.Spec.AVLTree.tree
                                      uu___416
                                      x_fb38e5e235dd4041a828e48252e40d2f_1))
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-73,18); use=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13)
                                    (= @x2 @x8))
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(70,31-77,13); use=Pulse.Lib.Spec.AVLTree.fst(76,42-76,45)
                                   (or
                                    label_5
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(76,42-76,45)
                                    (Valid
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(76,42-76,45)
                                     (Prims.precedes
                                      uu___416
                                      uu___416
                                      (Pulse.Lib.Spec.AVLTree.cmp
                                       uu___416
                                       x_fb38e5e235dd4041a828e48252e40d2f_1)
                                      (Pulse.Lib.Spec.AVLTree.cmp
                                       uu___416
                                       x_fb38e5e235dd4041a828e48252e40d2f_1)
                                      x_490304403bc30774c44fcbc2aaa81933_2
                                      x_490304403bc30774c44fcbc2aaa81933_2))
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(76,42-76,45)
                                    (Valid
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(76,42-76,45)
                                     (Prims.precedes
                                      uu___416
                                      uu___416
                                      (Pulse.Lib.Spec.AVLTree.bst
                                       uu___416
                                       x_fb38e5e235dd4041a828e48252e40d2f_1
                                       x_490304403bc30774c44fcbc2aaa81933_2)
                                      (Pulse.Lib.Spec.AVLTree.bst
                                       uu___416
                                       x_fb38e5e235dd4041a828e48252e40d2f_1
                                       x_490304403bc30774c44fcbc2aaa81933_2)
                                      @x2
                                      x_f21a24d69bdb5aecdfda86b51ab8da45_3))
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-77,13); use=Pulse.Lib.Spec.AVLTree.fst(76,42-76,45)
                                    (and
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(76,42-76,45)
                                     (Valid
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(70,43-70,44); use=Pulse.Lib.Spec.AVLTree.fst(76,42-76,45)
                                      (Prims.op_Equals_Equals_Equals
                                       uu___416
                                       (Pulse.Lib.Spec.AVLTree.bst
                                        uu___416
                                        x_fb38e5e235dd4041a828e48252e40d2f_1
                                        x_490304403bc30774c44fcbc2aaa81933_2)
                                       (Pulse.Lib.Spec.AVLTree.bst
                                        uu___416
                                        x_fb38e5e235dd4041a828e48252e40d2f_1
                                        x_490304403bc30774c44fcbc2aaa81933_2)
                                       @x2
                                       x_f21a24d69bdb5aecdfda86b51ab8da45_3))
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(76,42-76,45)
                                     (Valid
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(71,2-77,13); use=Pulse.Lib.Spec.AVLTree.fst(76,42-76,45)
                                      (Prims.precedes
                                       uu___416
                                       uu___416
                                       x_fb38e5e235dd4041a828e48252e40d2f_1
                                       x_fb38e5e235dd4041a828e48252e40d2f_1
                                       x_742d0e0c3cabc941eb597adff34908ba_4
                                       x_742d0e0c3cabc941eb597adff34908ba_4)))))
                                  :qid @query.12))))
                              :qid @query.10)))
                           :qid @query.9)))))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.bst_search, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_Addition (Term Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; function token typing
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Prims.nat (Tm_type U_zero)) :named function_token_typing_Prims.nat))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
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
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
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
(push) ;; push{1
; universe local constant
(declare-fun uu___189 () Universe)
; a : Type (Type)
(declare-fun x_d3739b466a891c3d736f2b61703575e2_1 () Term)
; binder_x_d3739b466a891c3d736f2b61703575e2_1
;;; Fact-ids: 
(assert
 (! (HasType x_d3739b466a891c3d736f2b61703575e2_1 (Tm_type uu___189))
  :named binder_x_d3739b466a891c3d736f2b61703575e2_1))
; x : Pulse.Lib.Spec.AVLTree.tree a (Pulse.Lib.Spec.AVLTree.tree a)
(declare-fun x_cc9b87437eb7d8240e7ba456bbb50c8d_2 () Term)
; binder_x_cc9b87437eb7d8240e7ba456bbb50c8d_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_cc9b87437eb7d8240e7ba456bbb50c8d_2
   (Pulse.Lib.Spec.AVLTree.tree uu___189 x_d3739b466a891c3d736f2b61703575e2_1))
  :named binder_x_cc9b87437eb7d8240e7ba456bbb50c8d_2))
(declare-fun Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24 (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-86,27); use=Pulse.Lib.Spec.AVLTree.fst(81,27-86,27)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24))
  :named refinement_kinding_Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-86,27); use=Pulse.Lib.Spec.AVLTree.fst(81,27-86,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Spec.AVLTree.tree @u2 @x3))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
      (Valid
       ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
       (Prims.precedes
        @u2
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.tree @u2 x_d3739b466a891c3d736f2b61703575e2_1)
        @x1
        x_cc9b87437eb7d8240e7ba456bbb50c8d_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24))
  :named refinement_interpretation_Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24))
; haseq for Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-86,27); use=Pulse.Lib.Spec.AVLTree.fst(81,27-86,27)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24 @u0 @x1))))
    :qid haseqTm_refine_c10a20d7d859a48e2483c6f90e3b1f24))
  :named haseqTm_refine_c10a20d7d859a48e2483c6f90e3b1f24))
(declare-fun Pulse.Lib.Spec.AVLTree.height (Universe Term Term) Term)

; x: tree a {x << x} -> nat
(declare-fun Tm_arrow_d777bc6e12c730f404cadae324454611 (Universe) Term)
; kinding_Tm_arrow_d777bc6e12c730f404cadae324454611
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,20-86,27); use=Pulse.Lib.Spec.AVLTree.fst(81,20-86,27)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_d777bc6e12c730f404cadae324454611 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_d777bc6e12c730f404cadae324454611 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_d777bc6e12c730f404cadae324454611))
  :named kinding_Tm_arrow_d777bc6e12c730f404cadae324454611))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,20-86,27); use=Pulse.Lib.Spec.AVLTree.fst(81,20-86,27)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_d777bc6e12c730f404cadae324454611 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_d777bc6e12c730f404cadae324454611 @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_d777bc6e12c730f404cadae324454611))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_d777bc6e12c730f404cadae324454611))
; interpretation_Tm_arrow_d777bc6e12c730f404cadae324454611
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,20-86,27); use=Pulse.Lib.Spec.AVLTree.fst(81,20-86,27)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d777bc6e12c730f404cadae324454611 @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(81,20-86,27); use=Pulse.Lib.Spec.AVLTree.fst(81,20-86,27)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24 @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.nat))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_d777bc6e12c730f404cadae324454611.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(81,20-86,27); use=Pulse.Lib.Spec.AVLTree.fst(81,20-86,27)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_d777bc6e12c730f404cadae324454611.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d777bc6e12c730f404cadae324454611 @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_d777bc6e12c730f404cadae324454611))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_d777bc6e12c730f404cadae324454611))
(declare-fun Pulse.Lib.Spec.AVLTree.height@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14); use=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14); use=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.height@tok @u0) @x1) @x2)
       (Pulse.Lib.Spec.AVLTree.height @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.height@tok @u0) @x1) @x2))
      :pattern ((Pulse.Lib.Spec.AVLTree.height @u0 @x1 @x2))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.height.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.height@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.height))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.height))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14); use=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Spec.AVLTree.height@tok @u0)
     (Tm_arrow_d777bc6e12c730f404cadae324454611 @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.height@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.height))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.height))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14); use=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_c10a20d7d859a48e2483c6f90e3b1f24 @u0 @x1)))
     (HasType (Pulse.Lib.Spec.AVLTree.height @u0 @x1 @x2) Prims.nat))
    :pattern ((Pulse.Lib.Spec.AVLTree.height @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.height))
  :named typing_Pulse.Lib.Spec.AVLTree.height))
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.nat).
;   (forall (x: Prims.nat). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Leaf? x) /\ ~(Node? x) ==> Prims.l_False) /\
;   (~(Leaf? x) ==>
;     (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;         x == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;         b << x /\
;         (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;             b == any_result ==>
;             (forall (any_result: Prims.nat).
;                 Pulse.Lib.Spec.AVLTree.height b == any_result ==>
;                 (forall (return_val: Prims.nat).
;                     return_val == Pulse.Lib.Spec.AVLTree.height b ==>
;                     Pulse.Lib.Spec.AVLTree.height b == return_val ==>
;                     b << x /\
;                     (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                         b == any_result ==>
;                         (forall (any_result: Prims.nat).
;                             Pulse.Lib.Spec.AVLTree.height b == any_result ==>
;                             (forall (return_val: Prims.nat).
;                                 return_val == Pulse.Lib.Spec.AVLTree.height b ==>
;                                 Pulse.Lib.Spec.AVLTree.height b == return_val ==>
;                                 (forall (any_result: Prims.bool).
;                                     Pulse.Lib.Spec.AVLTree.height b >
;                                     Pulse.Lib.Spec.AVLTree.height b ==
;                                     any_result ==>
;                                     (forall (k: Prims.pure_post Prims.nat).
;                                         (forall (x: Prims.nat). {:pattern Prims.guard_free (k x)}
;                                             k x) ==>
;                                         (Pulse.Lib.Spec.AVLTree.height b >
;                                           Pulse.Lib.Spec.AVLTree.height b ==
;                                           true ==>
;                                           b << x /\
;                                           (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                                               b == any_result ==>
;                                               (forall (any_result: Prims.nat).
;                                                   Pulse.Lib.Spec.AVLTree.height b == any_result ==>
;                                                   (forall (return_val: Prims.nat).
;                                                       return_val == Pulse.Lib.Spec.AVLTree.height b ==>
;                                                       Pulse.Lib.Spec.AVLTree.height b == return_val ==>
;                                                       (forall (any_result: Prims.int).
;                                                           Pulse.Lib.Spec.AVLTree.height b + 1 ==
;                                                           any_result ==>
;                                                           Pulse.Lib.Spec.AVLTree.height b + 1 >= 0))
;                                               ))) /\
;                                         (~(Pulse.Lib.Spec.AVLTree.height b >
;                                             Pulse.Lib.Spec.AVLTree.height b =
;                                             true) ==>
;                                           (forall (b: Prims.bool).
;                                               Pulse.Lib.Spec.AVLTree.height b >
;                                               Pulse.Lib.Spec.AVLTree.height b ==
;                                               b ==>
;                                               b << x /\
;                                               (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                                                   b == any_result ==>
;                                                   (forall (any_result: Prims.nat).
;                                                       Pulse.Lib.Spec.AVLTree.height b == any_result ==>
;                                                       (forall (return_val: Prims.nat).
;                                                           return_val ==
;                                                           Pulse.Lib.Spec.AVLTree.height b ==>
;                                                           Pulse.Lib.Spec.AVLTree.height b ==
;                                                           return_val ==>
;                                                           (forall (any_result: Prims.int).
;                                                               Pulse.Lib.Spec.AVLTree.height b + 1 ==
;                                                               any_result ==>
;                                                               Pulse.Lib.Spec.AVLTree.height b + 1 >=
;                                                               0))))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec height’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.nat))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
      (and
       (implies
        ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-81,28); use=Pulse.Lib.Spec.AVLTree.fst(82,8-82,9)
        (and
         ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-81,28); use=Pulse.Lib.Spec.AVLTree.fst(82,8-82,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-81,28); use=Pulse.Lib.Spec.AVLTree.fst(82,8-82,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
            uu___189
            x_d3739b466a891c3d736f2b61703575e2_1
            x_cc9b87437eb7d8240e7ba456bbb50c8d_2)))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-81,28); use=Pulse.Lib.Spec.AVLTree.fst(82,8-82,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-81,28); use=Pulse.Lib.Spec.AVLTree.fst(82,8-82,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Node
            uu___189
            x_d3739b466a891c3d736f2b61703575e2_1
            x_cc9b87437eb7d8240e7ba456bbb50c8d_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
        (not
         ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-81,28); use=Pulse.Lib.Spec.AVLTree.fst(82,8-82,9)
         (BoxBool_proj_0
          (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
           uu___189
           x_d3739b466a891c3d736f2b61703575e2_1
           x_cc9b87437eb7d8240e7ba456bbb50c8d_2)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_d3739b466a891c3d736f2b61703575e2_1)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (Pulse.Lib.Spec.AVLTree.tree uu___189 x_d3739b466a891c3d736f2b61703575e2_1))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Pulse.Lib.Spec.AVLTree.tree uu___189 x_d3739b466a891c3d736f2b61703575e2_1))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-84,24); use=Pulse.Lib.Spec.AVLTree.fst(82,8-84,24)
                  (=
                   x_cc9b87437eb7d8240e7ba456bbb50c8d_2
                   (Pulse.Lib.Spec.AVLTree.Node
                    uu___189
                    x_d3739b466a891c3d736f2b61703575e2_1
                    @x1
                    @x2
                    @x3)))
                 ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                 (and
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(85,14-85,18)
                  (or
                   label_2
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(85,14-85,18)
                   (Valid
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(85,14-85,18)
                    (Prims.precedes
                     uu___189
                     uu___189
                     (Pulse.Lib.Spec.AVLTree.tree uu___189 x_d3739b466a891c3d736f2b61703575e2_1)
                     (Pulse.Lib.Spec.AVLTree.tree uu___189 x_d3739b466a891c3d736f2b61703575e2_1)
                     @x2
                     x_cc9b87437eb7d8240e7ba456bbb50c8d_2)))
                  ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                  (forall ((@x4 Term))
                   (! (implies
                     (and
                      (HasType
                       @x4
                       (Pulse.Lib.Spec.AVLTree.tree uu___189 x_d3739b466a891c3d736f2b61703575e2_1))
                      ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-84,18); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                      (= @x2 @x4))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 Prims.nat)
                         ;; def=Pulse.Lib.Spec.AVLTree.fst(81,40-85,18); use=Pulse.Lib.Spec.AVLTree.fst(85,7-85,18)
                         (=
                          (Pulse.Lib.Spec.AVLTree.height
                           uu___189
                           x_d3739b466a891c3d736f2b61703575e2_1
                           @x2)
                          @x5))
                        ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                        (forall ((@x6 Term))
                         (! (implies
                           (and
                            (HasType @x6 Prims.nat)
                            ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                            (=
                             @x6
                             (Pulse.Lib.Spec.AVLTree.height
                              uu___189
                              x_d3739b466a891c3d736f2b61703575e2_1
                              @x2))
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                            (=
                             (Pulse.Lib.Spec.AVLTree.height
                              uu___189
                              x_d3739b466a891c3d736f2b61703575e2_1
                              @x2)
                             @x6))
                           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                           (and
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(85,28-85,33)
                            (or
                             label_3
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(85,28-85,33)
                             (Valid
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(85,28-85,33)
                              (Prims.precedes
                               uu___189
                               uu___189
                               (Pulse.Lib.Spec.AVLTree.tree
                                uu___189
                                x_d3739b466a891c3d736f2b61703575e2_1)
                               (Pulse.Lib.Spec.AVLTree.tree
                                uu___189
                                x_d3739b466a891c3d736f2b61703575e2_1)
                               @x3
                               x_cc9b87437eb7d8240e7ba456bbb50c8d_2)))
                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType
                                 @x7
                                 (Pulse.Lib.Spec.AVLTree.tree
                                  uu___189
                                  x_d3739b466a891c3d736f2b61703575e2_1))
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-84,24); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                (= @x3 @x7))
                               ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                               (forall ((@x8 Term))
                                (! (implies
                                  (and
                                   (HasType @x8 Prims.nat)
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(81,40-85,33); use=Pulse.Lib.Spec.AVLTree.fst(85,21-85,33)
                                   (=
                                    (Pulse.Lib.Spec.AVLTree.height
                                     uu___189
                                     x_d3739b466a891c3d736f2b61703575e2_1
                                     @x3)
                                    @x8))
                                  ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                  (forall ((@x9 Term))
                                   (! (implies
                                     (and
                                      (HasType @x9 Prims.nat)
                                      ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                      (=
                                       @x9
                                       (Pulse.Lib.Spec.AVLTree.height
                                        uu___189
                                        x_d3739b466a891c3d736f2b61703575e2_1
                                        @x3))
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                      (=
                                       (Pulse.Lib.Spec.AVLTree.height
                                        uu___189
                                        x_d3739b466a891c3d736f2b61703575e2_1
                                        @x3)
                                       @x9))
                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                     (forall ((@x10 Term))
                                      (! (implies
                                        (and
                                         (HasType @x10 Prims.bool)
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(85,7-85,33); use=Pulse.Lib.Spec.AVLTree.fst(85,7-85,33)
                                         (=
                                          (Prims.op_GreaterThan
                                           (Pulse.Lib.Spec.AVLTree.height
                                            uu___189
                                            x_d3739b466a891c3d736f2b61703575e2_1
                                            @x2)
                                           (Pulse.Lib.Spec.AVLTree.height
                                            uu___189
                                            x_d3739b466a891c3d736f2b61703575e2_1
                                            @x3))
                                          @x10))
                                        (forall ((@x11 Term))
                                         (! (implies
                                           (and
                                            (HasType @x11 (Prims.pure_post U_zero Prims.nat))
                                            ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                            (forall ((@x12 Term))
                                             (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                              (Valid
                                               ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                               (ApplyTT @x11 @x12))
                                              :pattern ((ApplyTT @x11 @x12))
                                              :qid @query.13)))
                                           ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                           (and
                                            (implies
                                             ;; def=Pulse.Lib.Spec.AVLTree.fst(85,7-85,33); use=Pulse.Lib.Spec.AVLTree.fst(85,7-85,33)
                                             (=
                                              (Prims.op_GreaterThan
                                               (Pulse.Lib.Spec.AVLTree.height
                                                uu___189
                                                x_d3739b466a891c3d736f2b61703575e2_1
                                                @x2)
                                               (Pulse.Lib.Spec.AVLTree.height
                                                uu___189
                                                x_d3739b466a891c3d736f2b61703575e2_1
                                                @x3))
                                              (BoxBool true))
                                             ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                             (and
                                              ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(85,47-85,51)
                                              (or
                                               label_4
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(85,47-85,51)
                                               (Valid
                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(85,47-85,51)
                                                (Prims.precedes
                                                 uu___189
                                                 uu___189
                                                 (Pulse.Lib.Spec.AVLTree.tree
                                                  uu___189
                                                  x_d3739b466a891c3d736f2b61703575e2_1)
                                                 (Pulse.Lib.Spec.AVLTree.tree
                                                  uu___189
                                                  x_d3739b466a891c3d736f2b61703575e2_1)
                                                 @x2
                                                 x_cc9b87437eb7d8240e7ba456bbb50c8d_2)))
                                              ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                              (forall ((@x12 Term))
                                               (! (implies
                                                 (and
                                                  (HasType
                                                   @x12
                                                   (Pulse.Lib.Spec.AVLTree.tree
                                                    uu___189
                                                    x_d3739b466a891c3d736f2b61703575e2_1))
                                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-84,18); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                  (= @x2 @x12))
                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                 (forall ((@x13 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType @x13 Prims.nat)
                                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(81,40-85,52); use=Pulse.Lib.Spec.AVLTree.fst(85,39-85,52)
                                                     (=
                                                      (Pulse.Lib.Spec.AVLTree.height
                                                       uu___189
                                                       x_d3739b466a891c3d736f2b61703575e2_1
                                                       @x2)
                                                      @x13))
                                                    ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                    (forall ((@x14 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x14 Prims.nat)
                                                        ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                        (=
                                                         @x14
                                                         (Pulse.Lib.Spec.AVLTree.height
                                                          uu___189
                                                          x_d3739b466a891c3d736f2b61703575e2_1
                                                          @x2))
                                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                        (=
                                                         (Pulse.Lib.Spec.AVLTree.height
                                                          uu___189
                                                          x_d3739b466a891c3d736f2b61703575e2_1
                                                          @x2)
                                                         @x14))
                                                       ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                       (forall ((@x15 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x15 Prims.int)
                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(81,40-85,56); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                           (=
                                                            (Prims.op_Addition
                                                             (Pulse.Lib.Spec.AVLTree.height
                                                              uu___189
                                                              x_d3739b466a891c3d736f2b61703575e2_1
                                                              @x2)
                                                             (BoxInt 1))
                                                            @x15))
                                                          ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Spec.AVLTree.fst(85,39-85,56)
                                                          (or
                                                           label_5
                                                           ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Spec.AVLTree.fst(85,39-85,56)
                                                           (>=
                                                            (BoxInt_proj_0
                                                             (Prims.op_Addition
                                                              (Pulse.Lib.Spec.AVLTree.height
                                                               uu___189
                                                               x_d3739b466a891c3d736f2b61703575e2_1
                                                               @x2)
                                                              (BoxInt 1)))
                                                            (BoxInt_proj_0 (BoxInt 0)))))
                                                         :qid @query.17)))
                                                      :qid @query.16)))
                                                   :qid @query.15)))
                                                :qid @query.14))))
                                            (implies
                                             ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                             (not
                                              ;; def=Pulse.Lib.Spec.AVLTree.fst(85,7-85,33); use=Pulse.Lib.Spec.AVLTree.fst(85,7-85,33)
                                              (=
                                               (Prims.op_GreaterThan
                                                (Pulse.Lib.Spec.AVLTree.height
                                                 uu___189
                                                 x_d3739b466a891c3d736f2b61703575e2_1
                                                 @x2)
                                                (Pulse.Lib.Spec.AVLTree.height
                                                 uu___189
                                                 x_d3739b466a891c3d736f2b61703575e2_1
                                                 @x3))
                                               (BoxBool true)))
                                             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                             (forall ((@x12 Term))
                                              (! (implies
                                                (and
                                                 (HasType @x12 Prims.bool)
                                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(85,7-86,27); use=Pulse.Lib.Spec.AVLTree.fst(85,7-86,27)
                                                 (=
                                                  (Prims.op_GreaterThan
                                                   (Pulse.Lib.Spec.AVLTree.height
                                                    uu___189
                                                    x_d3739b466a891c3d736f2b61703575e2_1
                                                    @x2)
                                                   (Pulse.Lib.Spec.AVLTree.height
                                                    uu___189
                                                    x_d3739b466a891c3d736f2b61703575e2_1
                                                    @x3))
                                                  @x12))
                                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                (and
                                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(86,17-86,22)
                                                 (or
                                                  label_6
                                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(86,17-86,22)
                                                  (Valid
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(86,17-86,22)
                                                   (Prims.precedes
                                                    uu___189
                                                    uu___189
                                                    (Pulse.Lib.Spec.AVLTree.tree
                                                     uu___189
                                                     x_d3739b466a891c3d736f2b61703575e2_1)
                                                    (Pulse.Lib.Spec.AVLTree.tree
                                                     uu___189
                                                     x_d3739b466a891c3d736f2b61703575e2_1)
                                                    @x3
                                                    x_cc9b87437eb7d8240e7ba456bbb50c8d_2)))
                                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                 (forall ((@x13 Term))
                                                  (! (implies
                                                    (and
                                                     (HasType
                                                      @x13
                                                      (Pulse.Lib.Spec.AVLTree.tree
                                                       uu___189
                                                       x_d3739b466a891c3d736f2b61703575e2_1))
                                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(81,27-84,24); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                     (= @x3 @x13))
                                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                    (forall ((@x14 Term))
                                                     (! (implies
                                                       (and
                                                        (HasType @x14 Prims.nat)
                                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(81,40-86,23); use=Pulse.Lib.Spec.AVLTree.fst(86,9-86,23)
                                                        (=
                                                         (Pulse.Lib.Spec.AVLTree.height
                                                          uu___189
                                                          x_d3739b466a891c3d736f2b61703575e2_1
                                                          @x3)
                                                         @x14))
                                                       ;; def=Prims.fst(322,2-322,58); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                       (forall ((@x15 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x15 Prims.nat)
                                                           ;; def=Prims.fst(322,26-322,41); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                           (=
                                                            @x15
                                                            (Pulse.Lib.Spec.AVLTree.height
                                                             uu___189
                                                             x_d3739b466a891c3d736f2b61703575e2_1
                                                             @x3))
                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                           (=
                                                            (Pulse.Lib.Spec.AVLTree.height
                                                             uu___189
                                                             x_d3739b466a891c3d736f2b61703575e2_1
                                                             @x3)
                                                            @x15))
                                                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                          (forall ((@x16 Term))
                                                           (! (implies
                                                             (and
                                                              (HasType @x16 Prims.int)
                                                              ;; def=Pulse.Lib.Spec.AVLTree.fst(81,40-86,27); use=Pulse.Lib.Spec.AVLTree.fst(82,2-86,27)
                                                              (=
                                                               (Prims.op_Addition
                                                                (Pulse.Lib.Spec.AVLTree.height
                                                                 uu___189
                                                                 x_d3739b466a891c3d736f2b61703575e2_1
                                                                 @x3)
                                                                (BoxInt 1))
                                                               @x16))
                                                             ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Spec.AVLTree.fst(86,9-86,27)
                                                             (or
                                                              label_7
                                                              ;; def=Prims.fst(642,18-642,24); use=Pulse.Lib.Spec.AVLTree.fst(86,9-86,27)
                                                              (>=
                                                               (BoxInt_proj_0
                                                                (Prims.op_Addition
                                                                 (Pulse.Lib.Spec.AVLTree.height
                                                                  uu___189
                                                                  x_d3739b466a891c3d736f2b61703575e2_1
                                                                  @x3)
                                                                 (BoxInt 1)))
                                                               (BoxInt_proj_0 (BoxInt 0)))))
                                                            :qid @query.22)))
                                                         :qid @query.21)))
                                                      :qid @query.20)))
                                                   :qid @query.19))))
                                               :qid @query.18)))))
                                          :qid @query.12)))
                                       :qid @query.11)))
                                    :qid @query.10)))
                                 :qid @query.9)))
                              :qid @query.8))))
                          :qid @query.7)))
                       :qid @query.6)))
                    :qid @query.5))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.height, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___211 () Universe)
; a : Type (Type)
(declare-fun x_efa300c5fbf1ae6d43db2cc2f807aafa_1 () Term)
; binder_x_efa300c5fbf1ae6d43db2cc2f807aafa_1
;;; Fact-ids: 
(assert
 (! (HasType x_efa300c5fbf1ae6d43db2cc2f807aafa_1 (Tm_type uu___211))
  :named binder_x_efa300c5fbf1ae6d43db2cc2f807aafa_1))
; x : Pulse.Lib.Spec.AVLTree.tree a (Pulse.Lib.Spec.AVLTree.tree a)
(declare-fun x_e132965f12f75f707969a5c7eabe2e88_2 () Term)
; binder_x_e132965f12f75f707969a5c7eabe2e88_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_e132965f12f75f707969a5c7eabe2e88_2
   (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1))
  :named binder_x_e132965f12f75f707969a5c7eabe2e88_2))
; v : a (a)
(declare-fun x_b4e9f0b4be34a9b00bc9a88329c9b80b_3 () Term)
; binder_x_b4e9f0b4be34a9b00bc9a88329c9b80b_3
;;; Fact-ids: 
(assert
 (! (HasType x_b4e9f0b4be34a9b00bc9a88329c9b80b_3 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
  :named binder_x_b4e9f0b4be34a9b00bc9a88329c9b80b_3))
(declare-fun Tm_refine_16fa03e6f2c97a7777e042160558a0ec (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_16fa03e6f2c97a7777e042160558a0ec))
  :named refinement_kinding_Tm_refine_16fa03e6f2c97a7777e042160558a0ec))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58)
      (or
       ;; def=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
       (Valid
        ;; def=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
        (Prims.precedes
         @u2
         @u2
         (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
         (Pulse.Lib.Spec.AVLTree.tree @u2 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
         @x4
         x_e132965f12f75f707969a5c7eabe2e88_2))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58)
       (and
        ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33); use=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33)
        (Valid
         ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33); use=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
          (Pulse.Lib.Spec.AVLTree.tree @u2 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
          @x4
          x_e132965f12f75f707969a5c7eabe2e88_2))
        ;; def=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
        (Valid
         ;; def=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
         (Prims.precedes
          @u2
          @u2
          @x3
          x_efa300c5fbf1ae6d43db2cc2f807aafa_1
          @x1
          x_b4e9f0b4be34a9b00bc9a88329c9b80b_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_16fa03e6f2c97a7777e042160558a0ec))
  :named refinement_interpretation_Tm_refine_16fa03e6f2c97a7777e042160558a0ec))
; haseq for Tm_refine_16fa03e6f2c97a7777e042160558a0ec
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u0 @x1 @x2))))
    :qid haseqTm_refine_16fa03e6f2c97a7777e042160558a0ec))
  :named haseqTm_refine_16fa03e6f2c97a7777e042160558a0ec))
(declare-fun Pulse.Lib.Spec.AVLTree.append_left (Universe Term Term Term) Term)

; x: tree a -> v: a{x << x \/ x === x /\ v << v} -> tree a
(declare-fun Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 (Universe) Term)
; kinding_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
  :named kinding_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
; interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2))
          (HasType @x4 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5.2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58); use=Pulse.Lib.Spec.AVLTree.fst(90,25-93,58)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
(declare-fun Pulse.Lib.Spec.AVLTree.append_left@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(90,8-90,19); use=Pulse.Lib.Spec.AVLTree.fst(90,8-90,19)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(90,8-90,19); use=Pulse.Lib.Spec.AVLTree.fst(90,8-90,19)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.append_left@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.Spec.AVLTree.append_left @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.append_left@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.Spec.AVLTree.append_left @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.append_left.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.append_left@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.append_left))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.append_left))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(90,8-90,19); use=Pulse.Lib.Spec.AVLTree.fst(90,8-90,19)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Spec.AVLTree.append_left@tok @u0)
     (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.append_left@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.append_left))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.append_left))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(90,8-90,19); use=Pulse.Lib.Spec.AVLTree.fst(90,8-90,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
      (HasType @x3 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u0 @x1 @x2)))
     (HasType
      (Pulse.Lib.Spec.AVLTree.append_left @u0 @x1 @x2 @x3)
      (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.append_left @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Spec.AVLTree.append_left))
  :named typing_Pulse.Lib.Spec.AVLTree.append_left))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Pulse.Lib.Spec.AVLTree.tree a)).
;   (forall (x: Pulse.Lib.Spec.AVLTree.tree a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Leaf? x) /\ ~(Node? x) ==> Prims.l_False) /\
;   (~(Leaf? x) ==>
;     (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;         x == Pulse.Lib.Spec.AVLTree.Node b b b ==> b << x \/ b === x /\ v << v))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec append_left’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post
         uu___211
         (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
      (and
       (implies
        ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33); use=Pulse.Lib.Spec.AVLTree.fst(91,8-91,9)
        (and
         ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33); use=Pulse.Lib.Spec.AVLTree.fst(91,8-91,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33); use=Pulse.Lib.Spec.AVLTree.fst(91,8-91,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
            uu___211
            x_efa300c5fbf1ae6d43db2cc2f807aafa_1
            x_e132965f12f75f707969a5c7eabe2e88_2)))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33); use=Pulse.Lib.Spec.AVLTree.fst(91,8-91,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33); use=Pulse.Lib.Spec.AVLTree.fst(91,8-91,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Node
            uu___211
            x_efa300c5fbf1ae6d43db2cc2f807aafa_1
            x_e132965f12f75f707969a5c7eabe2e88_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
        (not
         ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33); use=Pulse.Lib.Spec.AVLTree.fst(91,8-91,9)
         (BoxBool_proj_0
          (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
           uu___211
           x_efa300c5fbf1ae6d43db2cc2f807aafa_1
           x_e132965f12f75f707969a5c7eabe2e88_2)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-93,21); use=Pulse.Lib.Spec.AVLTree.fst(91,8-93,21)
                  (=
                   x_e132965f12f75f707969a5c7eabe2e88_2
                   (Pulse.Lib.Spec.AVLTree.Node
                    uu___211
                    x_efa300c5fbf1ae6d43db2cc2f807aafa_1
                    @x1
                    @x2
                    @x3)))
                 ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58); use=Pulse.Lib.Spec.AVLTree.fst(93,50-93,51)
                 (or
                  label_2
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58); use=Pulse.Lib.Spec.AVLTree.fst(93,50-93,51)
                  (Valid
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58); use=Pulse.Lib.Spec.AVLTree.fst(93,50-93,51)
                   (Prims.precedes
                    uu___211
                    uu___211
                    (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
                    (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
                    @x2
                    x_e132965f12f75f707969a5c7eabe2e88_2))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-93,58); use=Pulse.Lib.Spec.AVLTree.fst(93,50-93,51)
                  (and
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33); use=Pulse.Lib.Spec.AVLTree.fst(93,50-93,51)
                   (Valid
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(90,32-90,33); use=Pulse.Lib.Spec.AVLTree.fst(93,50-93,51)
                    (Prims.op_Equals_Equals_Equals
                     uu___211
                     (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
                     (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
                     @x2
                     x_e132965f12f75f707969a5c7eabe2e88_2))
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58); use=Pulse.Lib.Spec.AVLTree.fst(93,50-93,51)
                   (Valid
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(91,2-93,58); use=Pulse.Lib.Spec.AVLTree.fst(93,50-93,51)
                    (Prims.precedes
                     uu___211
                     uu___211
                     x_efa300c5fbf1ae6d43db2cc2f807aafa_1
                     x_efa300c5fbf1ae6d43db2cc2f807aafa_1
                     x_b4e9f0b4be34a9b00bc9a88329c9b80b_3
                     x_b4e9f0b4be34a9b00bc9a88329c9b80b_3)))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.append_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___211 () Universe)
; a : Type (Type)
(declare-fun x_efa300c5fbf1ae6d43db2cc2f807aafa_1 () Term)
; binder_x_efa300c5fbf1ae6d43db2cc2f807aafa_1
;;; Fact-ids: 
(assert
 (! (HasType x_efa300c5fbf1ae6d43db2cc2f807aafa_1 (Tm_type uu___211))
  :named binder_x_efa300c5fbf1ae6d43db2cc2f807aafa_1))
; x : Pulse.Lib.Spec.AVLTree.tree a (Pulse.Lib.Spec.AVLTree.tree a)
(declare-fun x_e132965f12f75f707969a5c7eabe2e88_2 () Term)
; binder_x_e132965f12f75f707969a5c7eabe2e88_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_e132965f12f75f707969a5c7eabe2e88_2
   (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1))
  :named binder_x_e132965f12f75f707969a5c7eabe2e88_2))
; v : a (a)
(declare-fun x_b4e9f0b4be34a9b00bc9a88329c9b80b_3 () Term)
; binder_x_b4e9f0b4be34a9b00bc9a88329c9b80b_3
;;; Fact-ids: 
(assert
 (! (HasType x_b4e9f0b4be34a9b00bc9a88329c9b80b_3 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
  :named binder_x_b4e9f0b4be34a9b00bc9a88329c9b80b_3))
(declare-fun Tm_refine_16fa03e6f2c97a7777e042160558a0ec (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u0 @x1 @x2) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u0 @x1 @x2) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_16fa03e6f2c97a7777e042160558a0ec))
  :named refinement_kinding_Tm_refine_16fa03e6f2c97a7777e042160558a0ec))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u2 @x3 @x4))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59)
      (or
       ;; def=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
       (Valid
        ;; def=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
        (Prims.precedes
         @u2
         @u2
         (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
         (Pulse.Lib.Spec.AVLTree.tree @u2 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
         @x4
         x_e132965f12f75f707969a5c7eabe2e88_2))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59)
       (and
        ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34); use=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34)
        (Valid
         ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34); use=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
          (Pulse.Lib.Spec.AVLTree.tree @u2 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
          @x4
          x_e132965f12f75f707969a5c7eabe2e88_2))
        ;; def=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
        (Valid
         ;; def=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
         (Prims.precedes
          @u2
          @u2
          @x3
          x_efa300c5fbf1ae6d43db2cc2f807aafa_1
          @x1
          x_b4e9f0b4be34a9b00bc9a88329c9b80b_3))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_16fa03e6f2c97a7777e042160558a0ec))
  :named refinement_interpretation_Tm_refine_16fa03e6f2c97a7777e042160558a0ec))
; haseq for Tm_refine_16fa03e6f2c97a7777e042160558a0ec
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u0 @x1 @x2)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u0 @x1 @x2))))
    :qid haseqTm_refine_16fa03e6f2c97a7777e042160558a0ec))
  :named haseqTm_refine_16fa03e6f2c97a7777e042160558a0ec))
(declare-fun Pulse.Lib.Spec.AVLTree.append_right (Universe Term Term Term) Term)

; x: tree a -> v: a{x << x \/ x === x /\ v << v} -> tree a
(declare-fun Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 (Universe) Term)
; kinding_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
  :named kinding_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
; interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2))
          (HasType @x4 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u1 @x2 @x3)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)
          (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5.2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59); use=Pulse.Lib.Spec.AVLTree.fst(95,26-98,59)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5.3))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5))
(declare-fun Pulse.Lib.Spec.AVLTree.append_right@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(95,8-95,20); use=Pulse.Lib.Spec.AVLTree.fst(95,8-95,20)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(95,8-95,20); use=Pulse.Lib.Spec.AVLTree.fst(95,8-95,20)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term))
     (! (=
       (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.append_right@tok @u0) @x1) @x2) @x3)
       (Pulse.Lib.Spec.AVLTree.append_right @u0 @x1 @x2 @x3))
      :pattern
       ((ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.append_right@tok @u0) @x1) @x2) @x3))
      :pattern ((Pulse.Lib.Spec.AVLTree.append_right @u0 @x1 @x2 @x3))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.append_right.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.append_right@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.append_right))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.append_right))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(95,8-95,20); use=Pulse.Lib.Spec.AVLTree.fst(95,8-95,20)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Spec.AVLTree.append_right@tok @u0)
     (Tm_arrow_65ccb25b49cbf54aa5a8860cfcb0f3d5 @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.append_right@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.append_right))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.append_right))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(95,8-95,20); use=Pulse.Lib.Spec.AVLTree.fst(95,8-95,20)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))
      (HasType @x3 (Tm_refine_16fa03e6f2c97a7777e042160558a0ec @u0 @x1 @x2)))
     (HasType
      (Pulse.Lib.Spec.AVLTree.append_right @u0 @x1 @x2 @x3)
      (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.append_right @u0 @x1 @x2 @x3))
    :qid typing_Pulse.Lib.Spec.AVLTree.append_right))
  :named typing_Pulse.Lib.Spec.AVLTree.append_right))
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Pulse.Lib.Spec.AVLTree.tree a)).
;   (forall (x: Pulse.Lib.Spec.AVLTree.tree a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Leaf? x) /\ ~(Node? x) ==> Prims.l_False) /\
;   (~(Leaf? x) ==>
;     (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;         x == Pulse.Lib.Spec.AVLTree.Node b b b ==> b << x \/ b === x /\ v << v))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec append_right’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post
         uu___211
         (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
      (and
       (implies
        ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34); use=Pulse.Lib.Spec.AVLTree.fst(96,8-96,9)
        (and
         ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34); use=Pulse.Lib.Spec.AVLTree.fst(96,8-96,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34); use=Pulse.Lib.Spec.AVLTree.fst(96,8-96,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
            uu___211
            x_efa300c5fbf1ae6d43db2cc2f807aafa_1
            x_e132965f12f75f707969a5c7eabe2e88_2)))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34); use=Pulse.Lib.Spec.AVLTree.fst(96,8-96,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34); use=Pulse.Lib.Spec.AVLTree.fst(96,8-96,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Node
            uu___211
            x_efa300c5fbf1ae6d43db2cc2f807aafa_1
            x_e132965f12f75f707969a5c7eabe2e88_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
        (not
         ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34); use=Pulse.Lib.Spec.AVLTree.fst(96,8-96,9)
         (BoxBool_proj_0
          (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
           uu___211
           x_efa300c5fbf1ae6d43db2cc2f807aafa_1
           x_e132965f12f75f707969a5c7eabe2e88_2)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-98,21); use=Pulse.Lib.Spec.AVLTree.fst(96,8-98,21)
                  (=
                   x_e132965f12f75f707969a5c7eabe2e88_2
                   (Pulse.Lib.Spec.AVLTree.Node
                    uu___211
                    x_efa300c5fbf1ae6d43db2cc2f807aafa_1
                    @x1
                    @x2
                    @x3)))
                 ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59); use=Pulse.Lib.Spec.AVLTree.fst(98,57-98,58)
                 (or
                  label_2
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59); use=Pulse.Lib.Spec.AVLTree.fst(98,57-98,58)
                  (Valid
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59); use=Pulse.Lib.Spec.AVLTree.fst(98,57-98,58)
                   (Prims.precedes
                    uu___211
                    uu___211
                    (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
                    (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
                    @x3
                    x_e132965f12f75f707969a5c7eabe2e88_2))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-98,59); use=Pulse.Lib.Spec.AVLTree.fst(98,57-98,58)
                  (and
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34); use=Pulse.Lib.Spec.AVLTree.fst(98,57-98,58)
                   (Valid
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(95,33-95,34); use=Pulse.Lib.Spec.AVLTree.fst(98,57-98,58)
                    (Prims.op_Equals_Equals_Equals
                     uu___211
                     (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
                     (Pulse.Lib.Spec.AVLTree.tree uu___211 x_efa300c5fbf1ae6d43db2cc2f807aafa_1)
                     @x3
                     x_e132965f12f75f707969a5c7eabe2e88_2))
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59); use=Pulse.Lib.Spec.AVLTree.fst(98,57-98,58)
                   (Valid
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(96,2-98,59); use=Pulse.Lib.Spec.AVLTree.fst(98,57-98,58)
                    (Prims.precedes
                     uu___211
                     uu___211
                     x_efa300c5fbf1ae6d43db2cc2f807aafa_1
                     x_efa300c5fbf1ae6d43db2cc2f807aafa_1
                     x_b4e9f0b4be34a9b00bc9a88329c9b80b_3
                     x_b4e9f0b4be34a9b00bc9a88329c9b80b_3)))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.append_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___426 () Universe)
; a : Type (Type)
(declare-fun x_5ee953440c8f66d292f6f11d79146b00_1 () Term)
; binder_x_5ee953440c8f66d292f6f11d79146b00_1
;;; Fact-ids: 
(assert
 (! (HasType x_5ee953440c8f66d292f6f11d79146b00_1 (Tm_type uu___426))
  :named binder_x_5ee953440c8f66d292f6f11d79146b00_1))
; cmp : Pulse.Lib.Spec.AVLTree.cmp a (Pulse.Lib.Spec.AVLTree.cmp a)
(declare-fun x_f3ff481b558a0365c99dd09eba7fabe5_2 () Term)
; binder_x_f3ff481b558a0365c99dd09eba7fabe5_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_f3ff481b558a0365c99dd09eba7fabe5_2
   (Pulse.Lib.Spec.AVLTree.cmp uu___426 x_5ee953440c8f66d292f6f11d79146b00_1))
  :named binder_x_f3ff481b558a0365c99dd09eba7fabe5_2))
; x : Pulse.Lib.Spec.AVLTree.bst a cmp (Pulse.Lib.Spec.AVLTree.bst a cmp)
(declare-fun x_97d3395389f6dba46e264f96e5b1682b_3 () Term)
; binder_x_97d3395389f6dba46e264f96e5b1682b_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_97d3395389f6dba46e264f96e5b1682b_3
   (Pulse.Lib.Spec.AVLTree.bst
    uu___426
    x_5ee953440c8f66d292f6f11d79146b00_1
    x_f3ff481b558a0365c99dd09eba7fabe5_2))
  :named binder_x_97d3395389f6dba46e264f96e5b1682b_3))
; key : a (a)
(declare-fun x_a8a2ee0f5dd49487448efe993e2806ae_4 () Term)
; binder_x_a8a2ee0f5dd49487448efe993e2806ae_4
;;; Fact-ids: 
(assert
 (! (HasType x_a8a2ee0f5dd49487448efe993e2806ae_4 x_5ee953440c8f66d292f6f11d79146b00_1)
  :named binder_x_a8a2ee0f5dd49487448efe993e2806ae_4))
(declare-fun Tm_refine_9ba6ccfd7028c83abd83563f29789262 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9ba6ccfd7028c83abd83563f29789262 @u0 @x1 @x2 @x3) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_9ba6ccfd7028c83abd83563f29789262 @u0 @x1 @x2 @x3) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_9ba6ccfd7028c83abd83563f29789262))
  :named refinement_kinding_Tm_refine_9ba6ccfd7028c83abd83563f29789262))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9ba6ccfd7028c83abd83563f29789262 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 @x3)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7)
      (or
       ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
       (Valid
        ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
        (Prims.precedes
         @u2
         @u2
         (Pulse.Lib.Spec.AVLTree.cmp @u2 @x3)
         (Pulse.Lib.Spec.AVLTree.cmp @u2 x_5ee953440c8f66d292f6f11d79146b00_1)
         @x4
         x_f3ff481b558a0365c99dd09eba7fabe5_2))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7)
       (and
        ;; def=Pulse.Lib.Spec.AVLTree.fst(105,31-105,34); use=Pulse.Lib.Spec.AVLTree.fst(105,31-105,34)
        (Valid
         ;; def=Pulse.Lib.Spec.AVLTree.fst(105,31-105,34); use=Pulse.Lib.Spec.AVLTree.fst(105,31-105,34)
         (Prims.op_Equals_Equals_Equals
          @u2
          (Pulse.Lib.Spec.AVLTree.cmp @u2 @x3)
          (Pulse.Lib.Spec.AVLTree.cmp @u2 x_5ee953440c8f66d292f6f11d79146b00_1)
          @x4
          x_f3ff481b558a0365c99dd09eba7fabe5_2))
        ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,43-116,7)
        (or
         ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
         (Valid
          ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
          (Prims.precedes
           @u2
           @u2
           (Pulse.Lib.Spec.AVLTree.bst @u2 @x3 @x4)
           (Pulse.Lib.Spec.AVLTree.bst
            @u2
            x_5ee953440c8f66d292f6f11d79146b00_1
            x_f3ff481b558a0365c99dd09eba7fabe5_2)
           @x5
           x_97d3395389f6dba46e264f96e5b1682b_3))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,43-116,7)
         (and
          ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44)
          (Valid
           ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44)
           (Prims.op_Equals_Equals_Equals
            @u2
            (Pulse.Lib.Spec.AVLTree.bst @u2 @x3 @x4)
            (Pulse.Lib.Spec.AVLTree.bst
             @u2
             x_5ee953440c8f66d292f6f11d79146b00_1
             x_f3ff481b558a0365c99dd09eba7fabe5_2)
            @x5
            x_97d3395389f6dba46e264f96e5b1682b_3))
          ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
          (Valid
           ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
           (Prims.precedes
            @u2
            @u2
            @x3
            x_5ee953440c8f66d292f6f11d79146b00_1
            @x1
            x_a8a2ee0f5dd49487448efe993e2806ae_4))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9ba6ccfd7028c83abd83563f29789262 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9ba6ccfd7028c83abd83563f29789262))
  :named refinement_interpretation_Tm_refine_9ba6ccfd7028c83abd83563f29789262))
; haseq for Tm_refine_9ba6ccfd7028c83abd83563f29789262
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_9ba6ccfd7028c83abd83563f29789262 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq @u0 @x1)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_9ba6ccfd7028c83abd83563f29789262 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9ba6ccfd7028c83abd83563f29789262))
  :named haseqTm_refine_9ba6ccfd7028c83abd83563f29789262))
(declare-fun Pulse.Lib.Spec.AVLTree.insert_bst (Universe Term Term Term Term) Term)

; cmp: cmp a -> x: bst a cmp -> key: a{cmp << cmp \/ cmp === cmp /\ (x << x \/ x === x /\ key << key)}   -> tree a
(declare-fun Tm_arrow_3fc6a702979a461cc4d52452beba8d17 (Universe) Term)
; kinding_Tm_arrow_3fc6a702979a461cc4d52452beba8d17
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_3fc6a702979a461cc4d52452beba8d17 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_3fc6a702979a461cc4d52452beba8d17 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_3fc6a702979a461cc4d52452beba8d17))
  :named kinding_Tm_arrow_3fc6a702979a461cc4d52452beba8d17))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_3fc6a702979a461cc4d52452beba8d17 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_3fc6a702979a461cc4d52452beba8d17 @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_3fc6a702979a461cc4d52452beba8d17))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_3fc6a702979a461cc4d52452beba8d17))
; interpretation_Tm_arrow_3fc6a702979a461cc4d52452beba8d17
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_3fc6a702979a461cc4d52452beba8d17 @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
          (HasType @x4 (Pulse.Lib.Spec.AVLTree.bst @u1 @x2 @x3))
          (HasType @x5 (Tm_refine_9ba6ccfd7028c83abd83563f29789262 @u1 @x2 @x3 @x4)))
         (HasType
          (ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5)
          (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4) @x5))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_3fc6a702979a461cc4d52452beba8d17.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_3fc6a702979a461cc4d52452beba8d17.2))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2)))
         (IsTotFun (ApplyTT (ApplyTT @x0 @x2) @x3)))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_3fc6a702979a461cc4d52452beba8d17.3))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7); use=Pulse.Lib.Spec.AVLTree.fst(105,24-116,7)
      (forall ((@x2 Term) (@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
          (HasType @x4 (Pulse.Lib.Spec.AVLTree.bst @u1 @x2 @x3)))
         (IsTotFun (ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4)))
        :pattern ((ApplyTT (ApplyTT (ApplyTT @x0 @x2) @x3) @x4))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_3fc6a702979a461cc4d52452beba8d17.4))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_3fc6a702979a461cc4d52452beba8d17 @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_3fc6a702979a461cc4d52452beba8d17))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_3fc6a702979a461cc4d52452beba8d17))
(declare-fun Pulse.Lib.Spec.AVLTree.insert_bst@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18); use=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18); use=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18)
    (forall ((@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (=
       (ApplyTT
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.insert_bst@tok @u0) @x1) @x2) @x3)
        @x4)
       (Pulse.Lib.Spec.AVLTree.insert_bst @u0 @x1 @x2 @x3 @x4))
      :pattern
       ((ApplyTT
         (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.insert_bst@tok @u0) @x1) @x2) @x3)
         @x4))
      :pattern ((Pulse.Lib.Spec.AVLTree.insert_bst @u0 @x1 @x2 @x3 @x4))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.insert_bst.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.insert_bst@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.insert_bst))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.insert_bst))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18); use=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Spec.AVLTree.insert_bst@tok @u0)
     (Tm_arrow_3fc6a702979a461cc4d52452beba8d17 @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.insert_bst@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.insert_bst))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.insert_bst))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18); use=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.cmp @u0 @x1))
      (HasType @x3 (Pulse.Lib.Spec.AVLTree.bst @u0 @x1 @x2))
      (HasType @x4 (Tm_refine_9ba6ccfd7028c83abd83563f29789262 @u0 @x1 @x2 @x3)))
     (HasType
      (Pulse.Lib.Spec.AVLTree.insert_bst @u0 @x1 @x2 @x3 @x4)
      (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.insert_bst @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Spec.AVLTree.insert_bst))
  :named typing_Pulse.Lib.Spec.AVLTree.insert_bst))
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post (Pulse.Lib.Spec.AVLTree.tree a)).
;   (forall (x: Pulse.Lib.Spec.AVLTree.tree a). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Leaf? x) /\ ~(Node? x) ==> Prims.l_False) /\
;   (~(Leaf? x) ==>
;     (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;         x == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;         (forall (b: Prims.int).
;             cmp b key == b ==>
;             (forall (k: Prims.pure_post (Pulse.Lib.Spec.AVLTree.tree a)).
;                 (forall (x: Pulse.Lib.Spec.AVLTree.tree a). {:pattern Prims.guard_free (k x)} k x) ==>
;                 (b >= 0 == true ==>
;                   Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                   (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                       b == any_result ==> cmp << cmp \/ (b << x \/ b === x /\ key << key))) /\
;                 (~(b >= 0 = true) ==>
;                   (forall (b: Prims.bool).
;                       b >= 0 == b ==>
;                       Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                       (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                           b == any_result ==> cmp << cmp \/ (b << x \/ b === x /\ key << key))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec insert_bst’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType
        @x0
        (Prims.pure_post
         uu___426
         (Pulse.Lib.Spec.AVLTree.tree uu___426 x_5ee953440c8f66d292f6f11d79146b00_1)))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
      (and
       (implies
        ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(106,8-106,9)
        (and
         ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(106,8-106,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(106,8-106,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
            uu___426
            x_5ee953440c8f66d292f6f11d79146b00_1
            x_97d3395389f6dba46e264f96e5b1682b_3)))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(106,8-106,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(106,8-106,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Node
            uu___426
            x_5ee953440c8f66d292f6f11d79146b00_1
            x_97d3395389f6dba46e264f96e5b1682b_3))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
        (not
         ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(106,8-106,9)
         (BoxBool_proj_0
          (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
           uu___426
           x_5ee953440c8f66d292f6f11d79146b00_1
           x_97d3395389f6dba46e264f96e5b1682b_3)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_5ee953440c8f66d292f6f11d79146b00_1)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (Pulse.Lib.Spec.AVLTree.tree uu___426 x_5ee953440c8f66d292f6f11d79146b00_1))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Pulse.Lib.Spec.AVLTree.tree uu___426 x_5ee953440c8f66d292f6f11d79146b00_1))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-108,24); use=Pulse.Lib.Spec.AVLTree.fst(106,8-108,24)
                  (=
                   x_97d3395389f6dba46e264f96e5b1682b_3
                   (Pulse.Lib.Spec.AVLTree.Node
                    uu___426
                    x_5ee953440c8f66d292f6f11d79146b00_1
                    @x1
                    @x2
                    @x3)))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType @x4 Prims.int)
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(109,8-109,28); use=Pulse.Lib.Spec.AVLTree.fst(109,8-109,28)
                     (=
                      (ApplyTT
                       (ApplyTT x_f3ff481b558a0365c99dd09eba7fabe5_2 @x1)
                       x_a8a2ee0f5dd49487448efe993e2806ae_4)
                      @x4))
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType
                         @x5
                         (Prims.pure_post
                          uu___426
                          (Pulse.Lib.Spec.AVLTree.tree uu___426 x_5ee953440c8f66d292f6f11d79146b00_1)))
                        ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                        (forall ((@x6 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                           (ApplyTT @x5 @x6))
                          :pattern ((ApplyTT @x5 @x6))
                          :qid @query.7)))
                       ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                       (and
                        (implies
                         ;; def=Pulse.Lib.Spec.AVLTree.fst(110,7-110,17); use=Pulse.Lib.Spec.AVLTree.fst(110,7-110,17)
                         (= (Prims.op_GreaterThanOrEqual @x4 (BoxInt 0)) (BoxBool true))
                         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                         (and
                          ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(111,36-111,40)
                          (or
                           label_2
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(111,36-111,40)
                           (BoxBool_proj_0
                            (Pulse.Lib.Spec.AVLTree.is_bst
                             uu___426
                             x_5ee953440c8f66d292f6f11d79146b00_1
                             x_f3ff481b558a0365c99dd09eba7fabe5_2
                             @x2)))
                          ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                          (forall ((@x6 Term))
                           (! (implies
                             (and
                              (HasType
                               @x6
                               (Pulse.Lib.Spec.AVLTree.tree
                                uu___426
                                x_5ee953440c8f66d292f6f11d79146b00_1))
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-108,18); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                              (= @x2 @x6))
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7); use=Pulse.Lib.Spec.AVLTree.fst(111,41-111,44)
                             (or
                              label_3
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(111,41-111,44)
                              (Valid
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(111,41-111,44)
                               (Prims.precedes
                                uu___426
                                uu___426
                                (Pulse.Lib.Spec.AVLTree.cmp
                                 uu___426
                                 x_5ee953440c8f66d292f6f11d79146b00_1)
                                (Pulse.Lib.Spec.AVLTree.cmp
                                 uu___426
                                 x_5ee953440c8f66d292f6f11d79146b00_1)
                                x_f3ff481b558a0365c99dd09eba7fabe5_2
                                x_f3ff481b558a0365c99dd09eba7fabe5_2))
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(111,41-111,44)
                              (Valid
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(111,41-111,44)
                               (Prims.precedes
                                uu___426
                                uu___426
                                (Pulse.Lib.Spec.AVLTree.bst
                                 uu___426
                                 x_5ee953440c8f66d292f6f11d79146b00_1
                                 x_f3ff481b558a0365c99dd09eba7fabe5_2)
                                (Pulse.Lib.Spec.AVLTree.bst
                                 uu___426
                                 x_5ee953440c8f66d292f6f11d79146b00_1
                                 x_f3ff481b558a0365c99dd09eba7fabe5_2)
                                @x2
                                x_97d3395389f6dba46e264f96e5b1682b_3))
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-116,7); use=Pulse.Lib.Spec.AVLTree.fst(111,41-111,44)
                              (and
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(111,41-111,44)
                               (Valid
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(111,41-111,44)
                                (Prims.op_Equals_Equals_Equals
                                 uu___426
                                 (Pulse.Lib.Spec.AVLTree.bst
                                  uu___426
                                  x_5ee953440c8f66d292f6f11d79146b00_1
                                  x_f3ff481b558a0365c99dd09eba7fabe5_2)
                                 (Pulse.Lib.Spec.AVLTree.bst
                                  uu___426
                                  x_5ee953440c8f66d292f6f11d79146b00_1
                                  x_f3ff481b558a0365c99dd09eba7fabe5_2)
                                 @x2
                                 x_97d3395389f6dba46e264f96e5b1682b_3))
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(111,41-111,44)
                               (Valid
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(111,41-111,44)
                                (Prims.precedes
                                 uu___426
                                 uu___426
                                 x_5ee953440c8f66d292f6f11d79146b00_1
                                 x_5ee953440c8f66d292f6f11d79146b00_1
                                 x_a8a2ee0f5dd49487448efe993e2806ae_4
                                 x_a8a2ee0f5dd49487448efe993e2806ae_4)))))
                            :qid @query.8))))
                        (implies
                         ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                         (not
                          ;; def=Pulse.Lib.Spec.AVLTree.fst(110,7-110,17); use=Pulse.Lib.Spec.AVLTree.fst(110,7-110,17)
                          (= (Prims.op_GreaterThanOrEqual @x4 (BoxInt 0)) (BoxBool true)))
                         ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.bool)
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(110,7-115,30); use=Pulse.Lib.Spec.AVLTree.fst(110,7-115,30)
                             (= (Prims.op_GreaterThanOrEqual @x4 (BoxInt 0)) @x6))
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                            (and
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(114,37-114,42)
                             (or
                              label_4
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(114,37-114,42)
                              (BoxBool_proj_0
                               (Pulse.Lib.Spec.AVLTree.is_bst
                                uu___426
                                x_5ee953440c8f66d292f6f11d79146b00_1
                                x_f3ff481b558a0365c99dd09eba7fabe5_2
                                @x3)))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x7
                                  (Pulse.Lib.Spec.AVLTree.tree
                                   uu___426
                                   x_5ee953440c8f66d292f6f11d79146b00_1))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-108,24); use=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7)
                                 (= @x3 @x7))
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(105,31-116,7); use=Pulse.Lib.Spec.AVLTree.fst(114,43-114,46)
                                (or
                                 label_5
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(114,43-114,46)
                                 (Valid
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(114,43-114,46)
                                  (Prims.precedes
                                   uu___426
                                   uu___426
                                   (Pulse.Lib.Spec.AVLTree.cmp
                                    uu___426
                                    x_5ee953440c8f66d292f6f11d79146b00_1)
                                   (Pulse.Lib.Spec.AVLTree.cmp
                                    uu___426
                                    x_5ee953440c8f66d292f6f11d79146b00_1)
                                   x_f3ff481b558a0365c99dd09eba7fabe5_2
                                   x_f3ff481b558a0365c99dd09eba7fabe5_2))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(114,43-114,46)
                                 (Valid
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(114,43-114,46)
                                  (Prims.precedes
                                   uu___426
                                   uu___426
                                   (Pulse.Lib.Spec.AVLTree.bst
                                    uu___426
                                    x_5ee953440c8f66d292f6f11d79146b00_1
                                    x_f3ff481b558a0365c99dd09eba7fabe5_2)
                                   (Pulse.Lib.Spec.AVLTree.bst
                                    uu___426
                                    x_5ee953440c8f66d292f6f11d79146b00_1
                                    x_f3ff481b558a0365c99dd09eba7fabe5_2)
                                   @x3
                                   x_97d3395389f6dba46e264f96e5b1682b_3))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-116,7); use=Pulse.Lib.Spec.AVLTree.fst(114,43-114,46)
                                 (and
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(114,43-114,46)
                                  (Valid
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(105,43-105,44); use=Pulse.Lib.Spec.AVLTree.fst(114,43-114,46)
                                   (Prims.op_Equals_Equals_Equals
                                    uu___426
                                    (Pulse.Lib.Spec.AVLTree.bst
                                     uu___426
                                     x_5ee953440c8f66d292f6f11d79146b00_1
                                     x_f3ff481b558a0365c99dd09eba7fabe5_2)
                                    (Pulse.Lib.Spec.AVLTree.bst
                                     uu___426
                                     x_5ee953440c8f66d292f6f11d79146b00_1
                                     x_f3ff481b558a0365c99dd09eba7fabe5_2)
                                    @x3
                                    x_97d3395389f6dba46e264f96e5b1682b_3))
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(114,43-114,46)
                                  (Valid
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(106,2-116,7); use=Pulse.Lib.Spec.AVLTree.fst(114,43-114,46)
                                   (Prims.precedes
                                    uu___426
                                    uu___426
                                    x_5ee953440c8f66d292f6f11d79146b00_1
                                    x_5ee953440c8f66d292f6f11d79146b00_1
                                    x_a8a2ee0f5dd49487448efe993e2806ae_4
                                    x_a8a2ee0f5dd49487448efe993e2806ae_4)))))
                               :qid @query.10))))
                           :qid @query.9)))))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.insert_bst, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Spec.AVLTree.insert_bst (Universe Term Term Term Term) Term)
; Fuel-instrumented function name
(declare-fun
 Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented
 (Fuel Universe Term Term Term Term)
 Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.insert_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18); use=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.insert_bst @u0 @x1 @x2 @x3 @x4)
     (Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented MaxFuel @u0 @x1 @x2 @x3 @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.insert_bst @u0 @x1 @x2 @x3 @x4))
    :qid @fuel_correspondence_Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.insert_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18); use=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
     (Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented ZFuel @u1 @x2 @x3 @x4 @x5))
    :pattern ((Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid @fuel_irrelevance_Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented))
; Equation for fuel-instrumented recursive function: Pulse.Lib.Spec.AVLTree.insert_bst
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.insert_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18); use=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
      (HasType @x4 (Pulse.Lib.Spec.AVLTree.bst @u1 @x2 @x3))
      (HasType @x5 @x2))
     (=
      (Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5)
      (let ((@lb6 @x4))
       (ite
        (is-Pulse.Lib.Spec.AVLTree.Leaf @lb6)
        (Pulse.Lib.Spec.AVLTree.Node
         @u1
         @x2
         @x5
         (Pulse.Lib.Spec.AVLTree.Leaf @u1 @x2)
         (Pulse.Lib.Spec.AVLTree.Leaf @u1 @x2))
        (ite
         (is-Pulse.Lib.Spec.AVLTree.Node @lb6)
         (let
           ((@lb7
             (Prims.op_GreaterThanOrEqual
              (ApplyTT (ApplyTT @x3 (Pulse.Lib.Spec.AVLTree.Node_@data @lb6)) @x5)
              (BoxInt 0))))
          (ite
           (= @lb7 (BoxBool true))
           (Pulse.Lib.Spec.AVLTree.Node
            @u1
            @x2
            (Pulse.Lib.Spec.AVLTree.Node_@data @lb6)
            (Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented
             @u0
             @u1
             @x2
             @x3
             (Pulse.Lib.Spec.AVLTree.Node_@left @lb6)
             @x5)
            (Pulse.Lib.Spec.AVLTree.Node_@right @lb6))
           (Pulse.Lib.Spec.AVLTree.Node
            @u1
            @x2
            (Pulse.Lib.Spec.AVLTree.Node_@data @lb6)
            (Pulse.Lib.Spec.AVLTree.Node_@left @lb6)
            (Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented
             @u0
             @u1
             @x2
             @x3
             (Pulse.Lib.Spec.AVLTree.Node_@right @lb6)
             @x5))))
         Tm_unit)))))
    :weight 0
    :pattern ((Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented (SFuel @u0) @u1 @x2 @x3 @x4 @x5))
    :qid equation_with_fuel_Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.insert_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18); use=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (Tm_type @u1))
      (HasType @x3 (Pulse.Lib.Spec.AVLTree.cmp @u1 @x2))
      (HasType @x4 (Pulse.Lib.Spec.AVLTree.bst @u1 @x2 @x3))
      (HasType @x5 @x2))
     (HasType
      (Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5)
      (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
    :pattern ((Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented @u0 @u1 @x2 @x3 @x4 @x5))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.insert_bst.fuel_instrumented))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.insert_bst; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18); use=Pulse.Lib.Spec.AVLTree.fst(105,8-105,18)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Pulse.Lib.Spec.AVLTree.cmp @u0 @x1))
      (HasType @x3 (Pulse.Lib.Spec.AVLTree.bst @u0 @x1 @x2))
      (HasType @x4 @x1))
     (HasType
      (Pulse.Lib.Spec.AVLTree.insert_bst @u0 @x1 @x2 @x3 @x4)
      (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.insert_bst @u0 @x1 @x2 @x3 @x4))
    :qid typing_Pulse.Lib.Spec.AVLTree.insert_bst))
  :named typing_Pulse.Lib.Spec.AVLTree.insert_bst))
(push) ;; push{1
; universe local constant
(declare-fun uu___676 () Universe)
; a : Type (Type)
(declare-fun x_23470d6a6172f43ebbcd3d0337d74410_1 () Term)
; binder_x_23470d6a6172f43ebbcd3d0337d74410_1
;;; Fact-ids: 
(assert
 (! (HasType x_23470d6a6172f43ebbcd3d0337d74410_1 (Tm_type uu___676))
  :named binder_x_23470d6a6172f43ebbcd3d0337d74410_1))
; cmp : Pulse.Lib.Spec.AVLTree.cmp a (Pulse.Lib.Spec.AVLTree.cmp a)
(declare-fun x_2703ef993f59742c881f2beb699d3bcc_2 () Term)
; binder_x_2703ef993f59742c881f2beb699d3bcc_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_2703ef993f59742c881f2beb699d3bcc_2
   (Pulse.Lib.Spec.AVLTree.cmp uu___676 x_23470d6a6172f43ebbcd3d0337d74410_1))
  :named binder_x_2703ef993f59742c881f2beb699d3bcc_2))
; x : Pulse.Lib.Spec.AVLTree.bst a cmp (Pulse.Lib.Spec.AVLTree.bst a cmp)
(declare-fun x_0880cf5d235ce2ad53b504c90bfd365e_3 () Term)
; binder_x_0880cf5d235ce2ad53b504c90bfd365e_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_0880cf5d235ce2ad53b504c90bfd365e_3
   (Pulse.Lib.Spec.AVLTree.bst
    uu___676
    x_23470d6a6172f43ebbcd3d0337d74410_1
    x_2703ef993f59742c881f2beb699d3bcc_2))
  :named binder_x_0880cf5d235ce2ad53b504c90bfd365e_3))
; key : a (a)
(declare-fun x_23621320a3bbfd3c0e641a6de16e922c_4 () Term)
; binder_x_23621320a3bbfd3c0e641a6de16e922c_4
;;; Fact-ids: 
(assert
 (! (HasType x_23621320a3bbfd3c0e641a6de16e922c_4 x_23470d6a6172f43ebbcd3d0337d74410_1)
  :named binder_x_23621320a3bbfd3c0e641a6de16e922c_4))
; cond : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_7ea8215ed77325a18ada1b64b8b4281a_5 () Term)
; _: a -> bool
(declare-fun Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa (Universe) Term)
; kinding_Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(119,4-123,18); use=Pulse.Lib.Spec.AVLTree.fst(123,9-123,18)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa))
  :named kinding_Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(119,4-123,18); use=Pulse.Lib.Spec.AVLTree.fst(123,9-123,18)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa))
; interpretation_Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(119,4-123,18); use=Pulse.Lib.Spec.AVLTree.fst(123,9-123,18)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(119,4-123,18); use=Pulse.Lib.Spec.AVLTree.fst(123,9-123,18)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_23470d6a6172f43ebbcd3d0337d74410_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa))
; binder_x_7ea8215ed77325a18ada1b64b8b4281a_5
;;; Fact-ids: 
(assert
 (! (HasType
   x_7ea8215ed77325a18ada1b64b8b4281a_5
   (Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa uu___676))
  :named binder_x_7ea8215ed77325a18ada1b64b8b4281a_5))
; Uninterpreted function symbol for impure function
(declare-fun
 Pulse.Lib.Spec.AVLTree.insert_bst_preserves_forall_keys
 (Universe Term Term Term Term Term)
 Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.Spec.AVLTree.insert_bst_preserves_forall_keys@tok (Universe) Term)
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


; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   Pulse.Lib.Spec.AVLTree.forall_keys x cond /\ cond key /\
;   (forall (pure_result: Prims.unit).
;       Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.insert_bst cmp x key) cond ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Leaf? x) /\ ~(Node? x) ==> Prims.l_False) /\
;       (x == Pulse.Lib.Spec.AVLTree.Leaf ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Leaf? x) ==>
;         (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;             x == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;             (forall (b: Prims.int).
;                 cmp b key == b ==>
;                 (forall (k: Prims.pure_post Prims.unit).
;                     (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                     (b >= 0 == true ==>
;                       Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                       (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                           b == any_result ==>
;                           (cmp << cmp \/ (b << x \/ b === x /\ key << key)) /\
;                           (forall (any_result: (_: a -> Prims.bool)).
;                               cond == any_result ==>
;                               Pulse.Lib.Spec.AVLTree.forall_keys b cond /\ cond key /\
;                               (forall (pure_result: Prims.unit).
;                                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.insert_bst
;                                         cmp
;                                         b
;                                         key)
;                                     cond ==>
;                                   k pure_result)))) /\
;                     (~(b >= 0 = true) ==>
;                       (forall (b: Prims.bool).
;                           b >= 0 == b ==>
;                           Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                           (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                               b == any_result ==>
;                               (cmp << cmp \/ (b << x \/ b === x /\ key << key)) /\
;                               (forall (any_result: (_: a -> Prims.bool)).
;                                   cond == any_result ==>
;                                   Pulse.Lib.Spec.AVLTree.forall_keys b cond /\ cond key /\
;                                   (forall (pure_result: Prims.unit).
;                                       Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.insert_bst
;                                             cmp
;                                             b
;                                             key)
;                                         cond ==>
;                                       k pure_result))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec insert_bst_preserves_forall_keys’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(125,17-125,35); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
       (BoxBool_proj_0
        (Pulse.Lib.Spec.AVLTree.forall_keys
         uu___676
         x_23470d6a6172f43ebbcd3d0337d74410_1
         x_0880cf5d235ce2ad53b504c90bfd365e_3
         x_7ea8215ed77325a18ada1b64b8b4281a_5))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(125,39-125,47); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
       (BoxBool_proj_0
        (ApplyTT x_7ea8215ed77325a18ada1b64b8b4281a_5 x_23621320a3bbfd3c0e641a6de16e922c_4))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(126,15-126,56); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
           (or
            label_2
            ;; def=Pulse.Lib.Spec.AVLTree.fst(126,15-126,56); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
            (BoxBool_proj_0
             (Pulse.Lib.Spec.AVLTree.forall_keys
              uu___676
              x_23470d6a6172f43ebbcd3d0337d74410_1
              (Pulse.Lib.Spec.AVLTree.insert_bst
               uu___676
               x_23470d6a6172f43ebbcd3d0337d74410_1
               x_2703ef993f59742c881f2beb699d3bcc_2
               x_0880cf5d235ce2ad53b504c90bfd365e_3
               x_23621320a3bbfd3c0e641a6de16e922c_4)
              x_7ea8215ed77325a18ada1b64b8b4281a_5))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
         (and
          (implies
           ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-121,4); use=Pulse.Lib.Spec.AVLTree.fst(128,8-128,9)
           (and
            ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-121,4); use=Pulse.Lib.Spec.AVLTree.fst(128,8-128,9)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-121,4); use=Pulse.Lib.Spec.AVLTree.fst(128,8-128,9)
             (BoxBool_proj_0
              (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
               uu___676
               x_23470d6a6172f43ebbcd3d0337d74410_1
               x_0880cf5d235ce2ad53b504c90bfd365e_3)))
            ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-121,4); use=Pulse.Lib.Spec.AVLTree.fst(128,8-128,9)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-121,4); use=Pulse.Lib.Spec.AVLTree.fst(128,8-128,9)
             (BoxBool_proj_0
              (Pulse.Lib.Spec.AVLTree.uu___is_Node
               uu___676
               x_23470d6a6172f43ebbcd3d0337d74410_1
               x_0880cf5d235ce2ad53b504c90bfd365e_3))))
           label_3)
          (implies
           ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-129,8); use=Pulse.Lib.Spec.AVLTree.fst(128,8-129,8)
           (=
            x_0880cf5d235ce2ad53b504c90bfd365e_3
            (Pulse.Lib.Spec.AVLTree.Leaf uu___676 x_23470d6a6172f43ebbcd3d0337d74410_1))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
           (not
            ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-121,4); use=Pulse.Lib.Spec.AVLTree.fst(128,8-128,9)
            (BoxBool_proj_0
             (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
              uu___676
              x_23470d6a6172f43ebbcd3d0337d74410_1
              x_0880cf5d235ce2ad53b504c90bfd365e_3)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_23470d6a6172f43ebbcd3d0337d74410_1)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
              (forall ((@x3 Term))
               (! (implies
                 (HasType
                  @x3
                  (Pulse.Lib.Spec.AVLTree.tree uu___676 x_23470d6a6172f43ebbcd3d0337d74410_1))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType
                      @x4
                      (Pulse.Lib.Spec.AVLTree.tree uu___676 x_23470d6a6172f43ebbcd3d0337d74410_1))
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-130,24); use=Pulse.Lib.Spec.AVLTree.fst(128,8-130,24)
                     (=
                      x_0880cf5d235ce2ad53b504c90bfd365e_3
                      (Pulse.Lib.Spec.AVLTree.Node
                       uu___676
                       x_23470d6a6172f43ebbcd3d0337d74410_1
                       @x2
                       @x3
                       @x4)))
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.int)
                        ;; def=Pulse.Lib.Spec.AVLTree.fst(131,8-131,28); use=Pulse.Lib.Spec.AVLTree.fst(131,8-131,28)
                        (=
                         (ApplyTT
                          (ApplyTT x_2703ef993f59742c881f2beb699d3bcc_2 @x2)
                          x_23621320a3bbfd3c0e641a6de16e922c_4)
                         @x5))
                       ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                           ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                           (forall ((@x7 Term))
                            (! (implies
                              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                              (Valid
                               ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                               (ApplyTT @x1 @x7))
                              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                              (Valid
                               ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                               (ApplyTT @x6 @x7)))
                             :weight 0
                             :pattern ((ApplyTT @x6 @x7))
                             :qid @query.10)))
                          ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                          (and
                           (implies
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(132,7-132,17); use=Pulse.Lib.Spec.AVLTree.fst(132,7-132,17)
                            (= (Prims.op_GreaterThanOrEqual @x5 (BoxInt 0)) (BoxBool true))
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                            (and
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(133,43-133,47)
                             (or
                              label_4
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(133,43-133,47)
                              (BoxBool_proj_0
                               (Pulse.Lib.Spec.AVLTree.is_bst
                                uu___676
                                x_23470d6a6172f43ebbcd3d0337d74410_1
                                x_2703ef993f59742c881f2beb699d3bcc_2
                                @x3)))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x7
                                  (Pulse.Lib.Spec.AVLTree.tree
                                   uu___676
                                   x_23470d6a6172f43ebbcd3d0337d74410_1))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-130,18); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                                 (= @x3 @x7))
                                ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                                (and
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(120,3-135,57); use=Pulse.Lib.Spec.AVLTree.fst(133,52-133,56)
                                 (or
                                  label_5
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(133,52-133,56)
                                  (Valid
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(133,52-133,56)
                                   (Prims.precedes
                                    uu___676
                                    uu___676
                                    (Pulse.Lib.Spec.AVLTree.cmp
                                     uu___676
                                     x_23470d6a6172f43ebbcd3d0337d74410_1)
                                    (Pulse.Lib.Spec.AVLTree.cmp
                                     uu___676
                                     x_23470d6a6172f43ebbcd3d0337d74410_1)
                                    x_2703ef993f59742c881f2beb699d3bcc_2
                                    x_2703ef993f59742c881f2beb699d3bcc_2))
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(133,52-133,56)
                                  (Valid
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(133,52-133,56)
                                   (Prims.precedes
                                    uu___676
                                    uu___676
                                    (Pulse.Lib.Spec.AVLTree.bst
                                     uu___676
                                     x_23470d6a6172f43ebbcd3d0337d74410_1
                                     x_2703ef993f59742c881f2beb699d3bcc_2)
                                    (Pulse.Lib.Spec.AVLTree.bst
                                     uu___676
                                     x_23470d6a6172f43ebbcd3d0337d74410_1
                                     x_2703ef993f59742c881f2beb699d3bcc_2)
                                    @x3
                                    x_0880cf5d235ce2ad53b504c90bfd365e_3))
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-135,57); use=Pulse.Lib.Spec.AVLTree.fst(133,52-133,56)
                                  (and
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-121,4); use=Pulse.Lib.Spec.AVLTree.fst(133,52-133,56)
                                   (Valid
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-121,4); use=Pulse.Lib.Spec.AVLTree.fst(133,52-133,56)
                                    (Prims.op_Equals_Equals_Equals
                                     uu___676
                                     (Pulse.Lib.Spec.AVLTree.bst
                                      uu___676
                                      x_23470d6a6172f43ebbcd3d0337d74410_1
                                      x_2703ef993f59742c881f2beb699d3bcc_2)
                                     (Pulse.Lib.Spec.AVLTree.bst
                                      uu___676
                                      x_23470d6a6172f43ebbcd3d0337d74410_1
                                      x_2703ef993f59742c881f2beb699d3bcc_2)
                                     @x3
                                     x_0880cf5d235ce2ad53b504c90bfd365e_3))
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(133,52-133,56)
                                   (Valid
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(133,52-133,56)
                                    (Prims.precedes
                                     uu___676
                                     uu___676
                                     x_23470d6a6172f43ebbcd3d0337d74410_1
                                     x_23470d6a6172f43ebbcd3d0337d74410_1
                                     x_23621320a3bbfd3c0e641a6de16e922c_4
                                     x_23621320a3bbfd3c0e641a6de16e922c_4))))
                                 ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType
                                      @x8
                                      (Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa uu___676))
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(123,3-123,7); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                                     (= x_7ea8215ed77325a18ada1b64b8b4281a_5 @x8))
                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(133,6-133,38)
                                    (and
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(125,17-125,35); use=Pulse.Lib.Spec.AVLTree.fst(133,6-133,38)
                                     (or
                                      label_6
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(125,17-125,35); use=Pulse.Lib.Spec.AVLTree.fst(133,6-133,38)
                                      (BoxBool_proj_0
                                       (Pulse.Lib.Spec.AVLTree.forall_keys
                                        uu___676
                                        x_23470d6a6172f43ebbcd3d0337d74410_1
                                        @x3
                                        x_7ea8215ed77325a18ada1b64b8b4281a_5)))
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(125,39-125,47); use=Pulse.Lib.Spec.AVLTree.fst(133,6-133,38)
                                     (or
                                      label_7
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(125,39-125,47); use=Pulse.Lib.Spec.AVLTree.fst(133,6-133,38)
                                      (BoxBool_proj_0
                                       (ApplyTT
                                        x_7ea8215ed77325a18ada1b64b8b4281a_5
                                        x_23621320a3bbfd3c0e641a6de16e922c_4)))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(133,6-133,38)
                                     (forall ((@x9 Term))
                                      (! (implies
                                        (and
                                         (HasType @x9 Prims.unit)
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(126,15-126,56); use=Pulse.Lib.Spec.AVLTree.fst(133,6-133,38)
                                         (BoxBool_proj_0
                                          (Pulse.Lib.Spec.AVLTree.forall_keys
                                           uu___676
                                           x_23470d6a6172f43ebbcd3d0337d74410_1
                                           (Pulse.Lib.Spec.AVLTree.insert_bst
                                            uu___676
                                            x_23470d6a6172f43ebbcd3d0337d74410_1
                                            x_2703ef993f59742c881f2beb699d3bcc_2
                                            @x3
                                            x_23621320a3bbfd3c0e641a6de16e922c_4)
                                           x_7ea8215ed77325a18ada1b64b8b4281a_5)))
                                        ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(133,6-133,38)
                                        (Valid
                                         ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(133,6-133,38)
                                         (ApplyTT @x6 @x9)))
                                       :qid @query.13))))
                                   :qid @query.12))))
                               :qid @query.11))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                            (not
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(132,7-132,17); use=Pulse.Lib.Spec.AVLTree.fst(132,7-132,17)
                             (= (Prims.op_GreaterThanOrEqual @x5 (BoxInt 0)) (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.bool)
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(132,7-135,57); use=Pulse.Lib.Spec.AVLTree.fst(132,7-135,57)
                                (= (Prims.op_GreaterThanOrEqual @x5 (BoxInt 0)) @x7))
                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                               (and
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(135,43-135,48)
                                (or
                                 label_8
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(135,43-135,48)
                                 (BoxBool_proj_0
                                  (Pulse.Lib.Spec.AVLTree.is_bst
                                   uu___676
                                   x_23470d6a6172f43ebbcd3d0337d74410_1
                                   x_2703ef993f59742c881f2beb699d3bcc_2
                                   @x4)))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x8
                                     (Pulse.Lib.Spec.AVLTree.tree
                                      uu___676
                                      x_23470d6a6172f43ebbcd3d0337d74410_1))
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-130,24); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                                    (= @x4 @x8))
                                   ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                                   (and
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(120,3-135,57); use=Pulse.Lib.Spec.AVLTree.fst(135,53-135,57)
                                    (or
                                     label_9
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(135,53-135,57)
                                     (Valid
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(135,53-135,57)
                                      (Prims.precedes
                                       uu___676
                                       uu___676
                                       (Pulse.Lib.Spec.AVLTree.cmp
                                        uu___676
                                        x_23470d6a6172f43ebbcd3d0337d74410_1)
                                       (Pulse.Lib.Spec.AVLTree.cmp
                                        uu___676
                                        x_23470d6a6172f43ebbcd3d0337d74410_1)
                                       x_2703ef993f59742c881f2beb699d3bcc_2
                                       x_2703ef993f59742c881f2beb699d3bcc_2))
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(135,53-135,57)
                                     (Valid
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(135,53-135,57)
                                      (Prims.precedes
                                       uu___676
                                       uu___676
                                       (Pulse.Lib.Spec.AVLTree.bst
                                        uu___676
                                        x_23470d6a6172f43ebbcd3d0337d74410_1
                                        x_2703ef993f59742c881f2beb699d3bcc_2)
                                       (Pulse.Lib.Spec.AVLTree.bst
                                        uu___676
                                        x_23470d6a6172f43ebbcd3d0337d74410_1
                                        x_2703ef993f59742c881f2beb699d3bcc_2)
                                       @x4
                                       x_0880cf5d235ce2ad53b504c90bfd365e_3))
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-135,57); use=Pulse.Lib.Spec.AVLTree.fst(135,53-135,57)
                                     (and
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-121,4); use=Pulse.Lib.Spec.AVLTree.fst(135,53-135,57)
                                      (Valid
                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-121,4); use=Pulse.Lib.Spec.AVLTree.fst(135,53-135,57)
                                       (Prims.op_Equals_Equals_Equals
                                        uu___676
                                        (Pulse.Lib.Spec.AVLTree.bst
                                         uu___676
                                         x_23470d6a6172f43ebbcd3d0337d74410_1
                                         x_2703ef993f59742c881f2beb699d3bcc_2)
                                        (Pulse.Lib.Spec.AVLTree.bst
                                         uu___676
                                         x_23470d6a6172f43ebbcd3d0337d74410_1
                                         x_2703ef993f59742c881f2beb699d3bcc_2)
                                        @x4
                                        x_0880cf5d235ce2ad53b504c90bfd365e_3))
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(135,53-135,57)
                                      (Valid
                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57); use=Pulse.Lib.Spec.AVLTree.fst(135,53-135,57)
                                       (Prims.precedes
                                        uu___676
                                        uu___676
                                        x_23470d6a6172f43ebbcd3d0337d74410_1
                                        x_23470d6a6172f43ebbcd3d0337d74410_1
                                        x_23621320a3bbfd3c0e641a6de16e922c_4
                                        x_23621320a3bbfd3c0e641a6de16e922c_4))))
                                    ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType
                                         @x9
                                         (Tm_arrow_f6e2fcb03de5895816145f3ef34c3bfa uu___676))
                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(123,3-123,7); use=Pulse.Lib.Spec.AVLTree.fst(128,2-135,57)
                                        (= x_7ea8215ed77325a18ada1b64b8b4281a_5 @x9))
                                       ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(135,6-135,38)
                                       (and
                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(125,17-125,35); use=Pulse.Lib.Spec.AVLTree.fst(135,6-135,38)
                                        (or
                                         label_10
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(125,17-125,35); use=Pulse.Lib.Spec.AVLTree.fst(135,6-135,38)
                                         (BoxBool_proj_0
                                          (Pulse.Lib.Spec.AVLTree.forall_keys
                                           uu___676
                                           x_23470d6a6172f43ebbcd3d0337d74410_1
                                           @x4
                                           x_7ea8215ed77325a18ada1b64b8b4281a_5)))
                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(125,39-125,47); use=Pulse.Lib.Spec.AVLTree.fst(135,6-135,38)
                                        (or
                                         label_11
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(125,39-125,47); use=Pulse.Lib.Spec.AVLTree.fst(135,6-135,38)
                                         (BoxBool_proj_0
                                          (ApplyTT
                                           x_7ea8215ed77325a18ada1b64b8b4281a_5
                                           x_23621320a3bbfd3c0e641a6de16e922c_4)))
                                        ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(135,6-135,38)
                                        (forall ((@x10 Term))
                                         (! (implies
                                           (and
                                            (HasType @x10 Prims.unit)
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(126,15-126,56); use=Pulse.Lib.Spec.AVLTree.fst(135,6-135,38)
                                            (BoxBool_proj_0
                                             (Pulse.Lib.Spec.AVLTree.forall_keys
                                              uu___676
                                              x_23470d6a6172f43ebbcd3d0337d74410_1
                                              (Pulse.Lib.Spec.AVLTree.insert_bst
                                               uu___676
                                               x_23470d6a6172f43ebbcd3d0337d74410_1
                                               x_2703ef993f59742c881f2beb699d3bcc_2
                                               @x4
                                               x_23621320a3bbfd3c0e641a6de16e922c_4)
                                              x_7ea8215ed77325a18ada1b64b8b4281a_5)))
                                           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(135,6-135,38)
                                           (Valid
                                            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(135,6-135,38)
                                            (ApplyTT @x6 @x10)))
                                          :qid @query.17))))
                                      :qid @query.16))))
                                  :qid @query.15))))
                              :qid @query.14)))))
                         :qid @query.9)))
                      :qid @query.8)))
                   :qid @query.7)))
                :qid @query.6)))
             :qid @query.5)))))
        :qid @query.2)))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.insert_bst_preserves_forall_keys, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___673 () Universe)
; a : Type (Type)
(declare-fun x_f5908b9b044dc19b24c8a45360a94e01_1 () Term)
; binder_x_f5908b9b044dc19b24c8a45360a94e01_1
;;; Fact-ids: 
(assert
 (! (HasType x_f5908b9b044dc19b24c8a45360a94e01_1 (Tm_type uu___673))
  :named binder_x_f5908b9b044dc19b24c8a45360a94e01_1))
; cmp : Pulse.Lib.Spec.AVLTree.cmp a (Pulse.Lib.Spec.AVLTree.cmp a)
(declare-fun x_a92f0c000042b4c3e26dbc85b5f14aa8_2 () Term)
; binder_x_a92f0c000042b4c3e26dbc85b5f14aa8_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_a92f0c000042b4c3e26dbc85b5f14aa8_2
   (Pulse.Lib.Spec.AVLTree.cmp uu___673 x_f5908b9b044dc19b24c8a45360a94e01_1))
  :named binder_x_a92f0c000042b4c3e26dbc85b5f14aa8_2))
; x : Pulse.Lib.Spec.AVLTree.bst a cmp (Pulse.Lib.Spec.AVLTree.bst a cmp)
(declare-fun x_34eaa8757a76cf0fc180bbe5c1be30c5_3 () Term)
; binder_x_34eaa8757a76cf0fc180bbe5c1be30c5_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_34eaa8757a76cf0fc180bbe5c1be30c5_3
   (Pulse.Lib.Spec.AVLTree.bst
    uu___673
    x_f5908b9b044dc19b24c8a45360a94e01_1
    x_a92f0c000042b4c3e26dbc85b5f14aa8_2))
  :named binder_x_34eaa8757a76cf0fc180bbe5c1be30c5_3))
; key : a (a)
(declare-fun x_0c557061c1a7e26b257e81725affb37c_4 () Term)
; binder_x_0c557061c1a7e26b257e81725affb37c_4
;;; Fact-ids: 
(assert
 (! (HasType x_0c557061c1a7e26b257e81725affb37c_4 x_f5908b9b044dc19b24c8a45360a94e01_1)
  :named binder_x_0c557061c1a7e26b257e81725affb37c_4))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.Spec.AVLTree.insert_bst_preserves_bst (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.Spec.AVLTree.insert_bst_preserves_bst@tok (Universe) Term)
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
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_53bbb1e69ad64115dde7bb2251f3da43))
  :named @kick_partial_app_53bbb1e69ad64115dde7bb2251f3da43))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_74f14f2ccf34145885078d2ee0b9f572))
  :named @kick_partial_app_74f14f2ccf34145885078d2ee0b9f572))

; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (pure_result: Prims.unit).
;       Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.insert_bst cmp x key) ==>
;       p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Leaf? x) /\ ~(Node? x) ==> Prims.l_False) /\
;       (x == Pulse.Lib.Spec.AVLTree.Leaf ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Leaf? x) ==>
;         (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;             x == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;             (forall (b: Prims.int).
;                 cmp b key == b ==>
;                 (forall (k: Prims.pure_post Prims.unit).
;                     (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} k x ==> k x) ==>
;                     (b >= 0 == true ==>
;                       Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                       (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                           b == any_result ==>
;                           Pulse.Lib.Spec.AVLTree.forall_keys b
;                             (Pulse.Lib.Spec.AVLTree.key_left cmp b) /\
;                           Pulse.Lib.Spec.AVLTree.key_left cmp b key /\
;                           (forall (pure_result: Prims.unit).
;                               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.insert_bst cmp
;                                     b
;                                     key)
;                                 (Pulse.Lib.Spec.AVLTree.key_left cmp b) ==>
;                               Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                               (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                                   b == any_result ==>
;                                   (cmp << cmp \/ (b << x \/ b === x /\ key << key)) /\
;                                   (forall (any_result: a).
;                                       key == any_result ==>
;                                       (forall (pure_result: Prims.unit).
;                                           Pulse.Lib.Spec.AVLTree.is_bst cmp
;                                             (Pulse.Lib.Spec.AVLTree.insert_bst cmp b key) ==>
;                                           k pure_result)))))) /\
;                     (~(b >= 0 = true) ==>
;                       (forall (b: Prims.bool).
;                           b >= 0 == b ==>
;                           Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                           (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                               b == any_result ==>
;                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                 (Pulse.Lib.Spec.AVLTree.key_right cmp b) /\
;                               Pulse.Lib.Spec.AVLTree.key_right cmp b key /\
;                               (forall (pure_result: Prims.unit).
;                                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.insert_bst
;                                         cmp
;                                         b
;                                         key)
;                                     (Pulse.Lib.Spec.AVLTree.key_right cmp b) ==>
;                                   Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                                   (forall (any_result: Pulse.Lib.Spec.AVLTree.tree a).
;                                       b == any_result ==>
;                                       (cmp << cmp \/ (b << x \/ b === x /\ key << key)) /\
;                                       (forall (any_result: a).
;                                           key == any_result ==>
;                                           (forall (pure_result: Prims.unit).
;                                               Pulse.Lib.Spec.AVLTree.is_bst cmp
;                                                 (Pulse.Lib.Spec.AVLTree.insert_bst cmp b key) ==>
;                                               k pure_result))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec insert_bst_preserves_bst’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(142,11-142,46); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
           (or
            label_2
            ;; def=Pulse.Lib.Spec.AVLTree.fst(142,11-142,46); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
            (BoxBool_proj_0
             (Pulse.Lib.Spec.AVLTree.is_bst
              uu___673
              x_f5908b9b044dc19b24c8a45360a94e01_1
              x_a92f0c000042b4c3e26dbc85b5f14aa8_2
              (Pulse.Lib.Spec.AVLTree.insert_bst
               uu___673
               x_f5908b9b044dc19b24c8a45360a94e01_1
               x_a92f0c000042b4c3e26dbc85b5f14aa8_2
               x_34eaa8757a76cf0fc180bbe5c1be30c5_3
               x_0c557061c1a7e26b257e81725affb37c_4)))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
            (ApplyTT @x0 @x1)))
         :qid @query.1)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.3)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
         (and
          (implies
           ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-140,4); use=Pulse.Lib.Spec.AVLTree.fst(144,8-144,9)
           (and
            ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-140,4); use=Pulse.Lib.Spec.AVLTree.fst(144,8-144,9)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-140,4); use=Pulse.Lib.Spec.AVLTree.fst(144,8-144,9)
             (BoxBool_proj_0
              (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
               uu___673
               x_f5908b9b044dc19b24c8a45360a94e01_1
               x_34eaa8757a76cf0fc180bbe5c1be30c5_3)))
            ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-140,4); use=Pulse.Lib.Spec.AVLTree.fst(144,8-144,9)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-140,4); use=Pulse.Lib.Spec.AVLTree.fst(144,8-144,9)
             (BoxBool_proj_0
              (Pulse.Lib.Spec.AVLTree.uu___is_Node
               uu___673
               x_f5908b9b044dc19b24c8a45360a94e01_1
               x_34eaa8757a76cf0fc180bbe5c1be30c5_3))))
           label_3)
          (implies
           ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-145,8); use=Pulse.Lib.Spec.AVLTree.fst(144,8-145,8)
           (=
            x_34eaa8757a76cf0fc180bbe5c1be30c5_3
            (Pulse.Lib.Spec.AVLTree.Leaf uu___673 x_f5908b9b044dc19b24c8a45360a94e01_1))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
               (ApplyTT @x1 @x2)))
             :qid @query.4)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
           (not
            ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-140,4); use=Pulse.Lib.Spec.AVLTree.fst(144,8-144,9)
            (BoxBool_proj_0
             (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
              uu___673
              x_f5908b9b044dc19b24c8a45360a94e01_1
              x_34eaa8757a76cf0fc180bbe5c1be30c5_3)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_f5908b9b044dc19b24c8a45360a94e01_1)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
              (forall ((@x3 Term))
               (! (implies
                 (HasType
                  @x3
                  (Pulse.Lib.Spec.AVLTree.tree uu___673 x_f5908b9b044dc19b24c8a45360a94e01_1))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType
                      @x4
                      (Pulse.Lib.Spec.AVLTree.tree uu___673 x_f5908b9b044dc19b24c8a45360a94e01_1))
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-146,24); use=Pulse.Lib.Spec.AVLTree.fst(144,8-146,24)
                     (=
                      x_34eaa8757a76cf0fc180bbe5c1be30c5_3
                      (Pulse.Lib.Spec.AVLTree.Node
                       uu___673
                       x_f5908b9b044dc19b24c8a45360a94e01_1
                       @x2
                       @x3
                       @x4)))
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                    (forall ((@x5 Term))
                     (! (implies
                       (and
                        (HasType @x5 Prims.int)
                        ;; def=Pulse.Lib.Spec.AVLTree.fst(147,8-147,28); use=Pulse.Lib.Spec.AVLTree.fst(147,8-147,28)
                        (=
                         (ApplyTT
                          (ApplyTT x_a92f0c000042b4c3e26dbc85b5f14aa8_2 @x2)
                          x_0c557061c1a7e26b257e81725affb37c_4)
                         @x5))
                       ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                       (forall ((@x6 Term))
                        (! (implies
                          (and
                           (HasType @x6 (Prims.pure_post U_zero Prims.unit))
                           ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                           (forall ((@x7 Term))
                            (! (implies
                              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                              (Valid
                               ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                               (ApplyTT @x1 @x7))
                              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                              (Valid
                               ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                               (ApplyTT @x6 @x7)))
                             :weight 0
                             :pattern ((ApplyTT @x6 @x7))
                             :qid @query.10)))
                          ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                          (and
                           (implies
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(148,7-148,17); use=Pulse.Lib.Spec.AVLTree.fst(148,7-148,17)
                            (= (Prims.op_GreaterThanOrEqual @x5 (BoxInt 0)) (BoxBool true))
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                            (and
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(149,43-149,47)
                             (or
                              label_4
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(149,43-149,47)
                              (BoxBool_proj_0
                               (Pulse.Lib.Spec.AVLTree.is_bst
                                uu___673
                                x_f5908b9b044dc19b24c8a45360a94e01_1
                                x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                @x3)))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x7
                                  (Pulse.Lib.Spec.AVLTree.tree
                                   uu___673
                                   x_f5908b9b044dc19b24c8a45360a94e01_1))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-146,18); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                 (= @x3 @x7))
                                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(149,6-149,38)
                                (and
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(125,17-125,35); use=Pulse.Lib.Spec.AVLTree.fst(149,6-149,38)
                                 (or
                                  label_5
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(125,17-125,35); use=Pulse.Lib.Spec.AVLTree.fst(149,6-149,38)
                                  (BoxBool_proj_0
                                   (Pulse.Lib.Spec.AVLTree.forall_keys
                                    uu___673
                                    x_f5908b9b044dc19b24c8a45360a94e01_1
                                    @x3
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT
                                       (Pulse.Lib.Spec.AVLTree.key_left@tok uu___673)
                                       x_f5908b9b044dc19b24c8a45360a94e01_1)
                                      x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                     @x2))))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(125,39-125,47); use=Pulse.Lib.Spec.AVLTree.fst(149,6-149,38)
                                 (or
                                  label_6
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(125,39-125,47); use=Pulse.Lib.Spec.AVLTree.fst(149,6-149,38)
                                  (BoxBool_proj_0
                                   (Pulse.Lib.Spec.AVLTree.key_left
                                    uu___673
                                    x_f5908b9b044dc19b24c8a45360a94e01_1
                                    x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                    @x2
                                    x_0c557061c1a7e26b257e81725affb37c_4)))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(149,6-149,38)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.unit)
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(126,15-126,56); use=Pulse.Lib.Spec.AVLTree.fst(149,6-149,38)
                                     (BoxBool_proj_0
                                      (Pulse.Lib.Spec.AVLTree.forall_keys
                                       uu___673
                                       x_f5908b9b044dc19b24c8a45360a94e01_1
                                       (Pulse.Lib.Spec.AVLTree.insert_bst
                                        uu___673
                                        x_f5908b9b044dc19b24c8a45360a94e01_1
                                        x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                        @x3
                                        x_0c557061c1a7e26b257e81725affb37c_4)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (Pulse.Lib.Spec.AVLTree.key_left@tok uu___673)
                                          x_f5908b9b044dc19b24c8a45360a94e01_1)
                                         x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                        @x2))))
                                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                    (and
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(150,35-150,39)
                                     (or
                                      label_7
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(150,35-150,39)
                                      (BoxBool_proj_0
                                       (Pulse.Lib.Spec.AVLTree.is_bst
                                        uu___673
                                        x_f5908b9b044dc19b24c8a45360a94e01_1
                                        x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                        @x3)))
                                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                     (forall ((@x9 Term))
                                      (! (implies
                                        (and
                                         (HasType
                                          @x9
                                          (Pulse.Lib.Spec.AVLTree.tree
                                           uu___673
                                           x_f5908b9b044dc19b24c8a45360a94e01_1))
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-146,18); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                         (= @x3 @x9))
                                        ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                        (and
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(139,3-154,7); use=Pulse.Lib.Spec.AVLTree.fst(150,40-150,43)
                                         (or
                                          label_8
                                          ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(150,40-150,43)
                                          (Valid
                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(150,40-150,43)
                                           (Prims.precedes
                                            uu___673
                                            uu___673
                                            (Pulse.Lib.Spec.AVLTree.cmp
                                             uu___673
                                             x_f5908b9b044dc19b24c8a45360a94e01_1)
                                            (Pulse.Lib.Spec.AVLTree.cmp
                                             uu___673
                                             x_f5908b9b044dc19b24c8a45360a94e01_1)
                                            x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                            x_a92f0c000042b4c3e26dbc85b5f14aa8_2))
                                          ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(150,40-150,43)
                                          (Valid
                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(150,40-150,43)
                                           (Prims.precedes
                                            uu___673
                                            uu___673
                                            (Pulse.Lib.Spec.AVLTree.bst
                                             uu___673
                                             x_f5908b9b044dc19b24c8a45360a94e01_1
                                             x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                            (Pulse.Lib.Spec.AVLTree.bst
                                             uu___673
                                             x_f5908b9b044dc19b24c8a45360a94e01_1
                                             x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                            @x3
                                            x_34eaa8757a76cf0fc180bbe5c1be30c5_3))
                                          ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-154,7); use=Pulse.Lib.Spec.AVLTree.fst(150,40-150,43)
                                          (and
                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-140,4); use=Pulse.Lib.Spec.AVLTree.fst(150,40-150,43)
                                           (Valid
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-140,4); use=Pulse.Lib.Spec.AVLTree.fst(150,40-150,43)
                                            (Prims.op_Equals_Equals_Equals
                                             uu___673
                                             (Pulse.Lib.Spec.AVLTree.bst
                                              uu___673
                                              x_f5908b9b044dc19b24c8a45360a94e01_1
                                              x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                             (Pulse.Lib.Spec.AVLTree.bst
                                              uu___673
                                              x_f5908b9b044dc19b24c8a45360a94e01_1
                                              x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                             @x3
                                             x_34eaa8757a76cf0fc180bbe5c1be30c5_3))
                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(150,40-150,43)
                                           (Valid
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(150,40-150,43)
                                            (Prims.precedes
                                             uu___673
                                             uu___673
                                             x_f5908b9b044dc19b24c8a45360a94e01_1
                                             x_f5908b9b044dc19b24c8a45360a94e01_1
                                             x_0c557061c1a7e26b257e81725affb37c_4
                                             x_0c557061c1a7e26b257e81725affb37c_4))))
                                         ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                         (forall ((@x10 Term))
                                          (! (implies
                                            (and
                                             (HasType @x10 x_f5908b9b044dc19b24c8a45360a94e01_1)
                                             ;; def=Pulse.Lib.Spec.AVLTree.fst(141,3-141,6); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                             (= x_0c557061c1a7e26b257e81725affb37c_4 @x10))
                                            ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(150,6-150,30)
                                            (forall ((@x11 Term))
                                             (! (implies
                                               (and
                                                (HasType @x11 Prims.unit)
                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(142,11-142,46); use=Pulse.Lib.Spec.AVLTree.fst(150,6-150,30)
                                                (BoxBool_proj_0
                                                 (Pulse.Lib.Spec.AVLTree.is_bst
                                                  uu___673
                                                  x_f5908b9b044dc19b24c8a45360a94e01_1
                                                  x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                                  (Pulse.Lib.Spec.AVLTree.insert_bst
                                                   uu___673
                                                   x_f5908b9b044dc19b24c8a45360a94e01_1
                                                   x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                                   @x3
                                                   x_0c557061c1a7e26b257e81725affb37c_4))))
                                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(150,6-150,30)
                                               (Valid
                                                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(150,6-150,30)
                                                (ApplyTT @x6 @x11)))
                                              :qid @query.15)))
                                           :qid @query.14))))
                                       :qid @query.13))))
                                   :qid @query.12))))
                               :qid @query.11))))
                           (implies
                            ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                            (not
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(148,7-148,17); use=Pulse.Lib.Spec.AVLTree.fst(148,7-148,17)
                             (= (Prims.op_GreaterThanOrEqual @x5 (BoxInt 0)) (BoxBool true)))
                            ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                            (forall ((@x7 Term))
                             (! (implies
                               (and
                                (HasType @x7 Prims.bool)
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(148,7-153,44); use=Pulse.Lib.Spec.AVLTree.fst(148,7-153,44)
                                (= (Prims.op_GreaterThanOrEqual @x5 (BoxInt 0)) @x7))
                               ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                               (and
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(152,43-152,48)
                                (or
                                 label_9
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(152,43-152,48)
                                 (BoxBool_proj_0
                                  (Pulse.Lib.Spec.AVLTree.is_bst
                                   uu___673
                                   x_f5908b9b044dc19b24c8a45360a94e01_1
                                   x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                   @x4)))
                                ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                (forall ((@x8 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x8
                                     (Pulse.Lib.Spec.AVLTree.tree
                                      uu___673
                                      x_f5908b9b044dc19b24c8a45360a94e01_1))
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(121,3-146,24); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                    (= @x4 @x8))
                                   ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(152,6-152,38)
                                   (and
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(125,17-125,35); use=Pulse.Lib.Spec.AVLTree.fst(152,6-152,38)
                                    (or
                                     label_10
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(125,17-125,35); use=Pulse.Lib.Spec.AVLTree.fst(152,6-152,38)
                                     (BoxBool_proj_0
                                      (Pulse.Lib.Spec.AVLTree.forall_keys
                                       uu___673
                                       x_f5908b9b044dc19b24c8a45360a94e01_1
                                       @x4
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (Pulse.Lib.Spec.AVLTree.key_right@tok uu___673)
                                          x_f5908b9b044dc19b24c8a45360a94e01_1)
                                         x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                        @x2))))
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(125,39-125,47); use=Pulse.Lib.Spec.AVLTree.fst(152,6-152,38)
                                    (or
                                     label_11
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(125,39-125,47); use=Pulse.Lib.Spec.AVLTree.fst(152,6-152,38)
                                     (BoxBool_proj_0
                                      (Pulse.Lib.Spec.AVLTree.key_right
                                       uu___673
                                       x_f5908b9b044dc19b24c8a45360a94e01_1
                                       x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                       @x2
                                       x_0c557061c1a7e26b257e81725affb37c_4)))
                                    ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(152,6-152,38)
                                    (forall ((@x9 Term))
                                     (! (implies
                                       (and
                                        (HasType @x9 Prims.unit)
                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(126,15-126,56); use=Pulse.Lib.Spec.AVLTree.fst(152,6-152,38)
                                        (BoxBool_proj_0
                                         (Pulse.Lib.Spec.AVLTree.forall_keys
                                          uu___673
                                          x_f5908b9b044dc19b24c8a45360a94e01_1
                                          (Pulse.Lib.Spec.AVLTree.insert_bst
                                           uu___673
                                           x_f5908b9b044dc19b24c8a45360a94e01_1
                                           x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                           @x4
                                           x_0c557061c1a7e26b257e81725affb37c_4)
                                          (ApplyTT
                                           (ApplyTT
                                            (ApplyTT
                                             (Pulse.Lib.Spec.AVLTree.key_right@tok uu___673)
                                             x_f5908b9b044dc19b24c8a45360a94e01_1)
                                            x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                           @x2))))
                                       ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                       (and
                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(153,35-153,40)
                                        (or
                                         label_12
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(52,42-52,54); use=Pulse.Lib.Spec.AVLTree.fst(153,35-153,40)
                                         (BoxBool_proj_0
                                          (Pulse.Lib.Spec.AVLTree.is_bst
                                           uu___673
                                           x_f5908b9b044dc19b24c8a45360a94e01_1
                                           x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                           @x4)))
                                        ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                        (forall ((@x10 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x10
                                             (Pulse.Lib.Spec.AVLTree.tree
                                              uu___673
                                              x_f5908b9b044dc19b24c8a45360a94e01_1))
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-146,24); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                            (= @x4 @x10))
                                           ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                           (and
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(139,3-154,7); use=Pulse.Lib.Spec.AVLTree.fst(153,41-153,44)
                                            (or
                                             label_13
                                             ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(153,41-153,44)
                                             (Valid
                                              ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(153,41-153,44)
                                              (Prims.precedes
                                               uu___673
                                               uu___673
                                               (Pulse.Lib.Spec.AVLTree.cmp
                                                uu___673
                                                x_f5908b9b044dc19b24c8a45360a94e01_1)
                                               (Pulse.Lib.Spec.AVLTree.cmp
                                                uu___673
                                                x_f5908b9b044dc19b24c8a45360a94e01_1)
                                               x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                               x_a92f0c000042b4c3e26dbc85b5f14aa8_2))
                                             ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(153,41-153,44)
                                             (Valid
                                              ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(153,41-153,44)
                                              (Prims.precedes
                                               uu___673
                                               uu___673
                                               (Pulse.Lib.Spec.AVLTree.bst
                                                uu___673
                                                x_f5908b9b044dc19b24c8a45360a94e01_1
                                                x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                               (Pulse.Lib.Spec.AVLTree.bst
                                                uu___673
                                                x_f5908b9b044dc19b24c8a45360a94e01_1
                                                x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                               @x4
                                               x_34eaa8757a76cf0fc180bbe5c1be30c5_3))
                                             ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-154,7); use=Pulse.Lib.Spec.AVLTree.fst(153,41-153,44)
                                             (and
                                              ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-140,4); use=Pulse.Lib.Spec.AVLTree.fst(153,41-153,44)
                                              (Valid
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(140,3-140,4); use=Pulse.Lib.Spec.AVLTree.fst(153,41-153,44)
                                               (Prims.op_Equals_Equals_Equals
                                                uu___673
                                                (Pulse.Lib.Spec.AVLTree.bst
                                                 uu___673
                                                 x_f5908b9b044dc19b24c8a45360a94e01_1
                                                 x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                                (Pulse.Lib.Spec.AVLTree.bst
                                                 uu___673
                                                 x_f5908b9b044dc19b24c8a45360a94e01_1
                                                 x_a92f0c000042b4c3e26dbc85b5f14aa8_2)
                                                @x4
                                                x_34eaa8757a76cf0fc180bbe5c1be30c5_3))
                                              ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(153,41-153,44)
                                              (Valid
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7); use=Pulse.Lib.Spec.AVLTree.fst(153,41-153,44)
                                               (Prims.precedes
                                                uu___673
                                                uu___673
                                                x_f5908b9b044dc19b24c8a45360a94e01_1
                                                x_f5908b9b044dc19b24c8a45360a94e01_1
                                                x_0c557061c1a7e26b257e81725affb37c_4
                                                x_0c557061c1a7e26b257e81725affb37c_4))))
                                            ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                            (forall ((@x11 Term))
                                             (! (implies
                                               (and
                                                (HasType @x11 x_f5908b9b044dc19b24c8a45360a94e01_1)
                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(141,3-141,6); use=Pulse.Lib.Spec.AVLTree.fst(144,2-154,7)
                                                (= x_0c557061c1a7e26b257e81725affb37c_4 @x11))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(153,6-153,30)
                                               (forall ((@x12 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x12 Prims.unit)
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(142,11-142,46); use=Pulse.Lib.Spec.AVLTree.fst(153,6-153,30)
                                                   (BoxBool_proj_0
                                                    (Pulse.Lib.Spec.AVLTree.is_bst
                                                     uu___673
                                                     x_f5908b9b044dc19b24c8a45360a94e01_1
                                                     x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                                     (Pulse.Lib.Spec.AVLTree.insert_bst
                                                      uu___673
                                                      x_f5908b9b044dc19b24c8a45360a94e01_1
                                                      x_a92f0c000042b4c3e26dbc85b5f14aa8_2
                                                      @x4
                                                      x_0c557061c1a7e26b257e81725affb37c_4))))
                                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(153,6-153,30)
                                                  (Valid
                                                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(153,6-153,30)
                                                   (ApplyTT @x6 @x12)))
                                                 :qid @query.21)))
                                              :qid @query.20))))
                                          :qid @query.19))))
                                      :qid @query.18))))
                                  :qid @query.17))))
                              :qid @query.16)))))
                         :qid @query.9)))
                      :qid @query.8)))
                   :qid @query.7)))
                :qid @query.6)))
             :qid @query.5)))))
        :qid @query.2)))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.insert_bst_preserves_bst, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Math.Lib.abs (Term) Term)
(declare-fun Prims.op_Minus (Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.height (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Lib.Spec.AVLTree.height.fuel_instrumented (Fuel Universe Term Term) Term)
(declare-fun Tm_refine_5b706f1316bc4c0722dc2171363a324f (Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.height; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14); use=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.height @u0 @x1 @x2)
     (Pulse.Lib.Spec.AVLTree.height.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((Pulse.Lib.Spec.AVLTree.height @u0 @x1 @x2))
    :qid @fuel_correspondence_Pulse.Lib.Spec.AVLTree.height.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Spec.AVLTree.height.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.height; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14); use=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.height.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (Pulse.Lib.Spec.AVLTree.height.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((Pulse.Lib.Spec.AVLTree.height.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_Pulse.Lib.Spec.AVLTree.height.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Spec.AVLTree.height.fuel_instrumented))
; Equation for FStar.Math.Lib.abs
;;; Fact-ids: Name FStar.Math.Lib.abs; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(65,4-65,7); use=FStar.Math.Lib.fst(65,4-65,7)
  (forall ((@x0 Term))
   (! (=
     (FStar.Math.Lib.abs @x0)
     (let ((@lb1 (Prims.op_GreaterThanOrEqual @x0 (BoxInt 0))))
      (ite (= @lb1 (BoxBool true)) @x0 (Prims.op_Minus @x0))))
    :pattern ((FStar.Math.Lib.abs @x0))
    :qid equation_FStar.Math.Lib.abs))
  :named equation_FStar.Math.Lib.abs))
; Equation for fuel-instrumented recursive function: Pulse.Lib.Spec.AVLTree.height
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.height; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14); use=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
     (=
      (Pulse.Lib.Spec.AVLTree.height.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Pulse.Lib.Spec.AVLTree.Leaf @lb4)
        (BoxInt 0)
        (ite
         (is-Pulse.Lib.Spec.AVLTree.Node @lb4)
         (let
           ((@lb5
             (Prims.op_GreaterThan
              (Pulse.Lib.Spec.AVLTree.height.fuel_instrumented
               @u0
               @u1
               @x2
               (Pulse.Lib.Spec.AVLTree.Node_@left @lb4))
              (Pulse.Lib.Spec.AVLTree.height.fuel_instrumented
               @u0
               @u1
               @x2
               (Pulse.Lib.Spec.AVLTree.Node_@right @lb4)))))
          (ite
           (= @lb5 (BoxBool true))
           (Prims.op_Addition
            (Pulse.Lib.Spec.AVLTree.height.fuel_instrumented
             @u0
             @u1
             @x2
             (Pulse.Lib.Spec.AVLTree.Node_@left @lb4))
            (BoxInt 1))
           (Prims.op_Addition
            (Pulse.Lib.Spec.AVLTree.height.fuel_instrumented
             @u0
             @u1
             @x2
             (Pulse.Lib.Spec.AVLTree.Node_@right @lb4))
            (BoxInt 1))))
         Tm_unit)))))
    :weight 0
    :pattern ((Pulse.Lib.Spec.AVLTree.height.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_Pulse.Lib.Spec.AVLTree.height.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Spec.AVLTree.height.fuel_instrumented))
; haseq for Tm_refine_5b706f1316bc4c0722dc2171363a324f
;;; Fact-ids: Name FStar.Math.Lib.abs; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(64,22-64,73); use=FStar.Math.Lib.fst(65,4-65,7)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0))))
    :qid haseqTm_refine_5b706f1316bc4c0722dc2171363a324f))
  :named haseqTm_refine_5b706f1316bc4c0722dc2171363a324f))
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (Prims.op_Minus @x0) (BoxInt (- (BoxInt_proj_0 @x0))))
    :pattern ((Prims.op_Minus @x0))
    :qid primitive_Prims.op_Minus))
  :named primitive_Prims.op_Minus))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; refinement_interpretation
;;; Fact-ids: Name FStar.Math.Lib.abs; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(64,22-64,73); use=FStar.Math.Lib.fst(65,4-65,7)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Math.Lib.fst(64,30-64,48); use=FStar.Math.Lib.fst(65,4-65,7)
      (implies
       ;; def=FStar.Math.Lib.fst(64,31-64,37); use=FStar.Math.Lib.fst(65,4-65,7)
       (>= (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(64,42-64,47); use=FStar.Math.Lib.fst(65,4-65,7)
       (= @x1 @x2))
      ;; def=FStar.Math.Lib.fst(64,52-64,70); use=FStar.Math.Lib.fst(65,4-65,7)
      (implies
       ;; def=FStar.Math.Lib.fst(64,53-64,58); use=FStar.Math.Lib.fst(65,4-65,7)
       (< (BoxInt_proj_0 @x2) (BoxInt_proj_0 (BoxInt 0)))
       ;; def=FStar.Math.Lib.fst(64,63-64,69); use=FStar.Math.Lib.fst(65,4-65,7)
       (= @x1 (Prims.op_Minus @x2)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x2)))
    :qid refinement_interpretation_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
  :named refinement_interpretation_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
; refinement kinding
;;; Fact-ids: Name FStar.Math.Lib.abs; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(64,22-64,73); use=FStar.Math.Lib.fst(65,4-65,7)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
  :named refinement_kinding_Tm_refine_5b706f1316bc4c0722dc2171363a324f))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.height; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14); use=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
     (HasType (Pulse.Lib.Spec.AVLTree.height.fuel_instrumented @u0 @u1 @x2 @x3) Prims.nat))
    :pattern ((Pulse.Lib.Spec.AVLTree.height.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.height.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.height.fuel_instrumented))
; free var typing
;;; Fact-ids: Name FStar.Math.Lib.abs; Namespace FStar.Math.Lib
(assert
 (! ;; def=FStar.Math.Lib.fst(65,4-65,7); use=FStar.Math.Lib.fst(65,4-65,7)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.int)
     (HasType (FStar.Math.Lib.abs @x0) (Tm_refine_5b706f1316bc4c0722dc2171363a324f @x0)))
    :pattern ((FStar.Math.Lib.abs @x0))
    :qid typing_FStar.Math.Lib.abs))
  :named typing_FStar.Math.Lib.abs))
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
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.height; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14); use=Pulse.Lib.Spec.AVLTree.fst(81,8-81,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
     (HasType (Pulse.Lib.Spec.AVLTree.height @u0 @x1 @x2) Prims.nat))
    :pattern ((Pulse.Lib.Spec.AVLTree.height @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.height))
  :named typing_Pulse.Lib.Spec.AVLTree.height))
(push) ;; push{1
; universe local constant
(declare-fun uu___175 () Universe)
; a : Type (Type)
(declare-fun x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1 () Term)
; binder_x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
;;; Fact-ids: 
(assert
 (! (HasType x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1 (Tm_type uu___175))
  :named binder_x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1))
; x : Pulse.Lib.Spec.AVLTree.tree a (Pulse.Lib.Spec.AVLTree.tree a)
(declare-fun x_0e3740194972b9dfd63612e9f6f4171f_2 () Term)
; binder_x_0e3740194972b9dfd63612e9f6f4171f_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_0e3740194972b9dfd63612e9f6f4171f_2
   (Pulse.Lib.Spec.AVLTree.tree uu___175 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1))
  :named binder_x_0e3740194972b9dfd63612e9f6f4171f_2))
(declare-fun Tm_refine_d28cee61d78fcb5704f5f99d045674ab (Universe Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,32-164,21); use=Pulse.Lib.Spec.AVLTree.fst(158,32-164,21)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_d28cee61d78fcb5704f5f99d045674ab @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_d28cee61d78fcb5704f5f99d045674ab @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_d28cee61d78fcb5704f5f99d045674ab))
  :named refinement_kinding_Tm_refine_d28cee61d78fcb5704f5f99d045674ab))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,32-164,21); use=Pulse.Lib.Spec.AVLTree.fst(158,32-164,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_d28cee61d78fcb5704f5f99d045674ab @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Pulse.Lib.Spec.AVLTree.tree @u2 @x3))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
      (Valid
       ;; def=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
       (Prims.precedes
        @u2
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.tree @u2 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1)
        @x1
        x_0e3740194972b9dfd63612e9f6f4171f_2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_d28cee61d78fcb5704f5f99d045674ab @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_d28cee61d78fcb5704f5f99d045674ab))
  :named refinement_interpretation_Tm_refine_d28cee61d78fcb5704f5f99d045674ab))
; haseq for Tm_refine_d28cee61d78fcb5704f5f99d045674ab
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,32-164,21); use=Pulse.Lib.Spec.AVLTree.fst(158,32-164,21)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_d28cee61d78fcb5704f5f99d045674ab @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_d28cee61d78fcb5704f5f99d045674ab @u0 @x1))))
    :qid haseqTm_refine_d28cee61d78fcb5704f5f99d045674ab))
  :named haseqTm_refine_d28cee61d78fcb5704f5f99d045674ab))
(declare-fun Pulse.Lib.Spec.AVLTree.is_balanced (Universe Term Term) Term)

; x: tree a {x << x} -> bool
(declare-fun Tm_arrow_7f3da8657053bde9b68b63d773b056c6 (Universe) Term)
; kinding_Tm_arrow_7f3da8657053bde9b68b63d773b056c6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,25-164,21); use=Pulse.Lib.Spec.AVLTree.fst(158,25-164,21)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_7f3da8657053bde9b68b63d773b056c6 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_7f3da8657053bde9b68b63d773b056c6 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_7f3da8657053bde9b68b63d773b056c6))
  :named kinding_Tm_arrow_7f3da8657053bde9b68b63d773b056c6))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,25-164,21); use=Pulse.Lib.Spec.AVLTree.fst(158,25-164,21)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7f3da8657053bde9b68b63d773b056c6 @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7f3da8657053bde9b68b63d773b056c6 @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_7f3da8657053bde9b68b63d773b056c6))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_7f3da8657053bde9b68b63d773b056c6))
; interpretation_Tm_arrow_7f3da8657053bde9b68b63d773b056c6
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,25-164,21); use=Pulse.Lib.Spec.AVLTree.fst(158,25-164,21)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7f3da8657053bde9b68b63d773b056c6 @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(158,25-164,21); use=Pulse.Lib.Spec.AVLTree.fst(158,25-164,21)
      (forall ((@x2 Term) (@x3 Term))
       (! (implies
         (and
          (HasType @x2 (Tm_type @u1))
          (HasType @x3 (Tm_refine_d28cee61d78fcb5704f5f99d045674ab @u1 @x2)))
         (HasType (ApplyTT (ApplyTT @x0 @x2) @x3) Prims.bool))
        :pattern ((ApplyTT (ApplyTT @x0 @x2) @x3))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_7f3da8657053bde9b68b63d773b056c6.1))
      (IsTotFun @x0)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(158,25-164,21); use=Pulse.Lib.Spec.AVLTree.fst(158,25-164,21)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 (Tm_type @u1)) (IsTotFun (ApplyTT @x0 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_7f3da8657053bde9b68b63d773b056c6.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7f3da8657053bde9b68b63d773b056c6 @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_7f3da8657053bde9b68b63d773b056c6))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_7f3da8657053bde9b68b63d773b056c6))
(declare-fun Pulse.Lib.Spec.AVLTree.is_balanced@tok (Universe) Term)
; Name-token correspondence
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19); use=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19)
  (forall ((@u0 Universe))
   (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19); use=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19)
    (forall ((@x1 Term) (@x2 Term))
     (! (=
       (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.is_balanced@tok @u0) @x1) @x2)
       (Pulse.Lib.Spec.AVLTree.is_balanced @u0 @x1 @x2))
      :pattern ((ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.is_balanced@tok @u0) @x1) @x2))
      :pattern ((Pulse.Lib.Spec.AVLTree.is_balanced @u0 @x1 @x2))
      :qid token_correspondence_Pulse.Lib.Spec.AVLTree.is_balanced.1))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_balanced@tok @u0))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.is_balanced))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.is_balanced))
; function token typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19); use=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19)
  (forall ((@u0 Universe))
   (! (HasType
     (Pulse.Lib.Spec.AVLTree.is_balanced@tok @u0)
     (Tm_arrow_7f3da8657053bde9b68b63d773b056c6 @u0))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_balanced@tok @u0))
    :qid function_token_typing_Pulse.Lib.Spec.AVLTree.is_balanced))
  :named function_token_typing_Pulse.Lib.Spec.AVLTree.is_balanced))
; free var typing
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19); use=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_d28cee61d78fcb5704f5f99d045674ab @u0 @x1)))
     (HasType (Pulse.Lib.Spec.AVLTree.is_balanced @u0 @x1 @x2) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_balanced @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.is_balanced))
  :named typing_Pulse.Lib.Spec.AVLTree.is_balanced))
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (k: Prims.pure_post Prims.bool).
;   (forall (x: Prims.bool). {:pattern Prims.guard_free (k x)} k x) ==>
;   (~(Leaf? x) /\ ~(Node? x) ==> Prims.l_False) /\
;   (~(Leaf? x) ==>
;     (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;         x == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;         (FStar.Math.Lib.abs (Pulse.Lib.Spec.AVLTree.height b - Pulse.Lib.Spec.AVLTree.height b) <= 1 ==>
;           b << x) /\
;         (FStar.Math.Lib.abs (Pulse.Lib.Spec.AVLTree.height b - Pulse.Lib.Spec.AVLTree.height b) <= 1 &&
;           Pulse.Lib.Spec.AVLTree.is_balanced b ==>
;           b << x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec is_balanced’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.bool))
       ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
       (forall ((@x1 Term))
        (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
         (Valid
          ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
          (ApplyTT @x0 @x1))
         :pattern ((ApplyTT @x0 @x1))
         :qid @query.1)))
      ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
      (and
       (implies
        ;; def=Pulse.Lib.Spec.AVLTree.fst(158,32-158,33); use=Pulse.Lib.Spec.AVLTree.fst(159,8-159,9)
        (and
         ;; def=Pulse.Lib.Spec.AVLTree.fst(158,32-158,33); use=Pulse.Lib.Spec.AVLTree.fst(159,8-159,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(158,32-158,33); use=Pulse.Lib.Spec.AVLTree.fst(159,8-159,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
            uu___175
            x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
            x_0e3740194972b9dfd63612e9f6f4171f_2)))
         ;; def=Pulse.Lib.Spec.AVLTree.fst(158,32-158,33); use=Pulse.Lib.Spec.AVLTree.fst(159,8-159,9)
         (not
          ;; def=Pulse.Lib.Spec.AVLTree.fst(158,32-158,33); use=Pulse.Lib.Spec.AVLTree.fst(159,8-159,9)
          (BoxBool_proj_0
           (Pulse.Lib.Spec.AVLTree.uu___is_Node
            uu___175
            x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
            x_0e3740194972b9dfd63612e9f6f4171f_2))))
        label_1)
       (implies
        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
        (not
         ;; def=Pulse.Lib.Spec.AVLTree.fst(158,32-158,33); use=Pulse.Lib.Spec.AVLTree.fst(159,8-159,9)
         (BoxBool_proj_0
          (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
           uu___175
           x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
           x_0e3740194972b9dfd63612e9f6f4171f_2)))
        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
        (forall ((@x1 Term))
         (! (implies
           (HasType @x1 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
           (forall ((@x2 Term))
            (! (implies
              (HasType
               @x2
               (Pulse.Lib.Spec.AVLTree.tree uu___175 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1))
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21)
              (forall ((@x3 Term))
               (! (implies
                 (and
                  (HasType
                   @x3
                   (Pulse.Lib.Spec.AVLTree.tree uu___175 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1))
                  ;; def=Pulse.Lib.Spec.AVLTree.fst(158,32-161,24); use=Pulse.Lib.Spec.AVLTree.fst(159,8-161,24)
                  (=
                   x_0e3740194972b9dfd63612e9f6f4171f_2
                   (Pulse.Lib.Spec.AVLTree.Node
                    uu___175
                    x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
                    @x1
                    @x2
                    @x3)))
                 ;; def=Pulse.Lib.Spec.AVLTree.fst(161,14-163,22); use=Pulse.Lib.Spec.AVLTree.fst(162,4-164,20)
                 (and
                  (implies
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(162,4-162,42); use=Pulse.Lib.Spec.AVLTree.fst(162,4-162,42)
                   (<=
                    (BoxInt_proj_0
                     (FStar.Math.Lib.abs
                      (Prims.op_Subtraction
                       (Pulse.Lib.Spec.AVLTree.height
                        uu___175
                        x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
                        @x3)
                       (Pulse.Lib.Spec.AVLTree.height
                        uu___175
                        x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
                        @x2))))
                    (BoxInt_proj_0 (BoxInt 1)))
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21); use=Pulse.Lib.Spec.AVLTree.fst(163,16-163,21)
                   (or
                    label_2
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21); use=Pulse.Lib.Spec.AVLTree.fst(163,16-163,21)
                    (Valid
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21); use=Pulse.Lib.Spec.AVLTree.fst(163,16-163,21)
                     (Prims.precedes
                      uu___175
                      uu___175
                      (Pulse.Lib.Spec.AVLTree.tree uu___175 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1)
                      (Pulse.Lib.Spec.AVLTree.tree uu___175 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1)
                      @x3
                      x_0e3740194972b9dfd63612e9f6f4171f_2))))
                  (implies
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(162,4-163,22); use=Pulse.Lib.Spec.AVLTree.fst(162,4-163,22)
                   (and
                    (BoxBool_proj_0
                     (Prims.op_LessThanOrEqual
                      (FStar.Math.Lib.abs
                       (Prims.op_Subtraction
                        (Pulse.Lib.Spec.AVLTree.height
                         uu___175
                         x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
                         @x3)
                        (Pulse.Lib.Spec.AVLTree.height
                         uu___175
                         x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
                         @x2)))
                      (BoxInt 1)))
                    (BoxBool_proj_0
                     (Pulse.Lib.Spec.AVLTree.is_balanced
                      uu___175
                      x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1
                      @x3)))
                   ;; def=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21); use=Pulse.Lib.Spec.AVLTree.fst(164,16-164,20)
                   (or
                    label_3
                    ;; def=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21); use=Pulse.Lib.Spec.AVLTree.fst(164,16-164,20)
                    (Valid
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(159,2-164,21); use=Pulse.Lib.Spec.AVLTree.fst(164,16-164,20)
                     (Prims.precedes
                      uu___175
                      uu___175
                      (Pulse.Lib.Spec.AVLTree.tree uu___175 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1)
                      (Pulse.Lib.Spec.AVLTree.tree uu___175 x_0b2ef6f043aa5fd6e1c8adaaf2b7962f_1)
                      @x2
                      x_0e3740194972b9dfd63612e9f6f4171f_2))))))
                :qid @query.4)))
             :qid @query.3)))
          :qid @query.2)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.is_balanced, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___522 () Universe)
; a : Type (Type)
(declare-fun x_b24b76ed28dff2edd02b80ef270681c2_1 () Term)
; binder_x_b24b76ed28dff2edd02b80ef270681c2_1
;;; Fact-ids: 
(assert
 (! (HasType x_b24b76ed28dff2edd02b80ef270681c2_1 (Tm_type uu___522))
  :named binder_x_b24b76ed28dff2edd02b80ef270681c2_1))
; t : Pulse.Lib.Spec.AVLTree.tree a (Pulse.Lib.Spec.AVLTree.tree a)
(declare-fun x_4a316d066198429d6558403bbeea7074_2 () Term)
; binder_x_4a316d066198429d6558403bbeea7074_2
;;; Fact-ids: 
(assert
 (! (HasType
   x_4a316d066198429d6558403bbeea7074_2
   (Pulse.Lib.Spec.AVLTree.tree uu___522 x_b24b76ed28dff2edd02b80ef270681c2_1))
  :named binder_x_4a316d066198429d6558403bbeea7074_2))
; cond1 : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_b4e6d1fdc07b40518de0182482e31af7_3 () Term)
; _: a -> bool
(declare-fun Tm_arrow_272a4205e2f934f2a322416d04fbdb6a (Universe) Term)
; kinding_Tm_arrow_272a4205e2f934f2a322416d04fbdb6a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(192,28-192,72); use=Pulse.Lib.Spec.AVLTree.fst(192,63-192,72)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_272a4205e2f934f2a322416d04fbdb6a @u0) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_272a4205e2f934f2a322416d04fbdb6a @u0) (Tm_type @u0)))
    :qid kinding_Tm_arrow_272a4205e2f934f2a322416d04fbdb6a))
  :named kinding_Tm_arrow_272a4205e2f934f2a322416d04fbdb6a))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(192,28-192,72); use=Pulse.Lib.Spec.AVLTree.fst(192,63-192,72)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_272a4205e2f934f2a322416d04fbdb6a @u2))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_272a4205e2f934f2a322416d04fbdb6a @u2)))
    :qid Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_272a4205e2f934f2a322416d04fbdb6a))
  :named Pulse.Lib.Spec.AVLTree_pre_typing_Tm_arrow_272a4205e2f934f2a322416d04fbdb6a))
; interpretation_Tm_arrow_272a4205e2f934f2a322416d04fbdb6a
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(192,28-192,72); use=Pulse.Lib.Spec.AVLTree.fst(192,63-192,72)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_272a4205e2f934f2a322416d04fbdb6a @u1))
     (and
      ;; def=Pulse.Lib.Spec.AVLTree.fst(192,28-192,72); use=Pulse.Lib.Spec.AVLTree.fst(192,63-192,72)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 x_b24b76ed28dff2edd02b80ef270681c2_1)
         (HasType (ApplyTT @x0 @x2) Prims.bool))
        :pattern ((ApplyTT @x0 @x2))
        :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_272a4205e2f934f2a322416d04fbdb6a.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_272a4205e2f934f2a322416d04fbdb6a @u1)))
    :qid Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_272a4205e2f934f2a322416d04fbdb6a))
  :named Pulse.Lib.Spec.AVLTree_interpretation_Tm_arrow_272a4205e2f934f2a322416d04fbdb6a))
; binder_x_b4e6d1fdc07b40518de0182482e31af7_3
;;; Fact-ids: 
(assert
 (! (HasType
   x_b4e6d1fdc07b40518de0182482e31af7_3
   (Tm_arrow_272a4205e2f934f2a322416d04fbdb6a uu___522))
  :named binder_x_b4e6d1fdc07b40518de0182482e31af7_3))
; cond2 : _: a -> Prims.bool (_: a -> Prims.bool)
(declare-fun x_b4e6d1fdc07b40518de0182482e31af7_4 () Term)

; binder_x_b4e6d1fdc07b40518de0182482e31af7_4
;;; Fact-ids: 
(assert
 (! (HasType
   x_b4e6d1fdc07b40518de0182482e31af7_4
   (Tm_arrow_272a4205e2f934f2a322416d04fbdb6a uu___522))
  :named binder_x_b4e6d1fdc07b40518de0182482e31af7_4))
; Uninterpreted function symbol for impure function
(declare-fun Pulse.Lib.Spec.AVLTree.forall_keys_trans (Universe Term Term Term Term) Term)
; Uninterpreted name for impure function
(declare-fun Pulse.Lib.Spec.AVLTree.forall_keys_trans@tok (Universe) Term)
(declare-fun label_9 () Bool)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)


; Encoding query formula : forall (p: Prims.pure_post Prims.unit).
;   (forall (x: a). cond1 x ==> cond2 x) /\ Pulse.Lib.Spec.AVLTree.forall_keys t cond1 /\
;   (forall (pure_result: Prims.unit). Pulse.Lib.Spec.AVLTree.forall_keys t cond2 ==> p pure_result) ==>
;   (forall (k: Prims.pure_post Prims.unit).
;       (forall (x: Prims.unit). {:pattern Prims.guard_free (k x)} p x ==> k x) ==>
;       (~(Leaf? t) /\ ~(Node? t) ==> Prims.l_False) /\
;       (t == Pulse.Lib.Spec.AVLTree.Leaf ==> (forall (any_result: Prims.unit). k any_result)) /\
;       (~(Leaf? t) ==>
;         (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;             t == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;             b << t /\
;             (forall (any_result: (_: a -> Prims.bool)).
;                 cond2 == any_result ==>
;                 (forall (x: a). cond1 x ==> cond2 x) /\ Pulse.Lib.Spec.AVLTree.forall_keys b cond1 /\
;                 (forall (pure_result: Prims.unit).
;                     Pulse.Lib.Spec.AVLTree.forall_keys b cond2 ==>
;                     b << t /\
;                     (forall (any_result: (_: a -> Prims.bool)).
;                         cond2 == any_result ==>
;                         (forall (x: a). cond1 x ==> cond2 x) /\
;                         Pulse.Lib.Spec.AVLTree.forall_keys b cond1 /\
;                         (forall (pure_result: Prims.unit).
;                             Pulse.Lib.Spec.AVLTree.forall_keys b cond2 ==> k pure_result)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rec forall_keys_trans’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   ;; def=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (Prims.pure_post U_zero Prims.unit))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(193,20-193,51); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
       (forall ((@x1 Term))
        (! (implies
          (and
           (HasType @x1 x_b24b76ed28dff2edd02b80ef270681c2_1)
           ;; def=Pulse.Lib.Spec.AVLTree.fst(193,31-193,38); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
           (BoxBool_proj_0 (ApplyTT x_b4e6d1fdc07b40518de0182482e31af7_3 @x1)))
          ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
          (BoxBool_proj_0 (ApplyTT x_b4e6d1fdc07b40518de0182482e31af7_4 @x1)))
         :qid @query.1))
       ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
       (BoxBool_proj_0
        (Pulse.Lib.Spec.AVLTree.forall_keys
         uu___522
         x_b24b76ed28dff2edd02b80ef270681c2_1
         x_4a316d066198429d6558403bbeea7074_2
         x_b4e6d1fdc07b40518de0182482e31af7_3))
       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
       (forall ((@x1 Term))
        (! (implies
          (and
           (or label_1 (HasType @x1 Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(194,19-194,38); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
           (or
            label_2
            ;; def=Pulse.Lib.Spec.AVLTree.fst(194,19-194,38); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
            (BoxBool_proj_0
             (Pulse.Lib.Spec.AVLTree.forall_keys
              uu___522
              x_b24b76ed28dff2edd02b80ef270681c2_1
              x_4a316d066198429d6558403bbeea7074_2
              x_b4e6d1fdc07b40518de0182482e31af7_4))))
          ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
          (Valid
           ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
           (ApplyTT @x0 @x1)))
         :pattern
          (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
           (Valid
            ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
            (ApplyTT @x0 @x1)))
         :qid @query.2)))
      ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(368,4-368,99); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
          (forall ((@x2 Term))
           (! (implies
             ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
             (Valid
              ;; def=Prims.fst(368,75-368,81); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
              (ApplyTT @x0 @x2))
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
              (ApplyTT @x1 @x2)))
            :weight 0
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.4)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
         (and
          (implies
           ;; def=Pulse.Lib.Spec.AVLTree.fst(192,38-192,39); use=Pulse.Lib.Spec.AVLTree.fst(195,10-195,11)
           (and
            ;; def=Pulse.Lib.Spec.AVLTree.fst(192,38-192,39); use=Pulse.Lib.Spec.AVLTree.fst(195,10-195,11)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(192,38-192,39); use=Pulse.Lib.Spec.AVLTree.fst(195,10-195,11)
             (BoxBool_proj_0
              (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
               uu___522
               x_b24b76ed28dff2edd02b80ef270681c2_1
               x_4a316d066198429d6558403bbeea7074_2)))
            ;; def=Pulse.Lib.Spec.AVLTree.fst(192,38-192,39); use=Pulse.Lib.Spec.AVLTree.fst(195,10-195,11)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(192,38-192,39); use=Pulse.Lib.Spec.AVLTree.fst(195,10-195,11)
             (BoxBool_proj_0
              (Pulse.Lib.Spec.AVLTree.uu___is_Node
               uu___522
               x_b24b76ed28dff2edd02b80ef270681c2_1
               x_4a316d066198429d6558403bbeea7074_2))))
           label_3)
          (implies
           ;; def=Pulse.Lib.Spec.AVLTree.fst(192,38-196,8); use=Pulse.Lib.Spec.AVLTree.fst(195,10-196,8)
           (=
            x_4a316d066198429d6558403bbeea7074_2
            (Pulse.Lib.Spec.AVLTree.Leaf uu___522 x_b24b76ed28dff2edd02b80ef270681c2_1))
           ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 Prims.unit)
              ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
              (Valid
               ;; def=Prims.fst(419,90-419,102); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
               (ApplyTT @x1 @x2)))
             :qid @query.5)))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
           (not
            ;; def=Pulse.Lib.Spec.AVLTree.fst(192,38-192,39); use=Pulse.Lib.Spec.AVLTree.fst(195,10-195,11)
            (BoxBool_proj_0
             (Pulse.Lib.Spec.AVLTree.uu___is_Leaf
              uu___522
              x_b24b76ed28dff2edd02b80ef270681c2_1
              x_4a316d066198429d6558403bbeea7074_2)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
           (forall ((@x2 Term))
            (! (implies
              (HasType @x2 x_b24b76ed28dff2edd02b80ef270681c2_1)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
              (forall ((@x3 Term))
               (! (implies
                 (HasType
                  @x3
                  (Pulse.Lib.Spec.AVLTree.tree uu___522 x_b24b76ed28dff2edd02b80ef270681c2_1))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
                 (forall ((@x4 Term))
                  (! (implies
                    (and
                     (HasType
                      @x4
                      (Pulse.Lib.Spec.AVLTree.tree uu___522 x_b24b76ed28dff2edd02b80ef270681c2_1))
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(192,38-197,24); use=Pulse.Lib.Spec.AVLTree.fst(195,10-197,24)
                     (=
                      x_4a316d066198429d6558403bbeea7074_2
                      (Pulse.Lib.Spec.AVLTree.Node
                       uu___522
                       x_b24b76ed28dff2edd02b80ef270681c2_1
                       @x2
                       @x3
                       @x4)))
                    ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
                    (and
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75); use=Pulse.Lib.Spec.AVLTree.fst(198,33-198,38)
                     (or
                      label_4
                      ;; def=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75); use=Pulse.Lib.Spec.AVLTree.fst(198,33-198,38)
                      (Valid
                       ;; def=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75); use=Pulse.Lib.Spec.AVLTree.fst(198,33-198,38)
                       (Prims.precedes
                        uu___522
                        uu___522
                        (Pulse.Lib.Spec.AVLTree.tree uu___522 x_b24b76ed28dff2edd02b80ef270681c2_1)
                        (Pulse.Lib.Spec.AVLTree.tree uu___522 x_b24b76ed28dff2edd02b80ef270681c2_1)
                        @x3
                        x_4a316d066198429d6558403bbeea7074_2)))
                     ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
                     (forall ((@x5 Term))
                      (! (implies
                        (and
                         (HasType @x5 (Tm_arrow_272a4205e2f934f2a322416d04fbdb6a uu___522))
                         ;; def=Pulse.Lib.Spec.AVLTree.fst(192,56-192,61); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
                         (= x_b4e6d1fdc07b40518de0182482e31af7_4 @x5))
                        ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(198,4-198,21)
                        (and
                         ;; def=Pulse.Lib.Spec.AVLTree.fst(193,20-193,51); use=Pulse.Lib.Spec.AVLTree.fst(198,4-198,21)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 x_b24b76ed28dff2edd02b80ef270681c2_1)
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(193,31-193,38); use=Pulse.Lib.Spec.AVLTree.fst(198,4-198,21)
                             (BoxBool_proj_0 (ApplyTT x_b4e6d1fdc07b40518de0182482e31af7_3 @x6)))
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(198,4-198,21)
                            (or
                             label_5
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(198,4-198,21)
                             (BoxBool_proj_0 (ApplyTT x_b4e6d1fdc07b40518de0182482e31af7_4 @x6))))
                           :qid @query.10))
                         ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(198,4-198,21)
                         (or
                          label_6
                          ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(198,4-198,21)
                          (BoxBool_proj_0
                           (Pulse.Lib.Spec.AVLTree.forall_keys
                            uu___522
                            x_b24b76ed28dff2edd02b80ef270681c2_1
                            @x3
                            x_b4e6d1fdc07b40518de0182482e31af7_3)))
                         ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(198,4-198,21)
                         (forall ((@x6 Term))
                          (! (implies
                            (and
                             (HasType @x6 Prims.unit)
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(194,19-194,38); use=Pulse.Lib.Spec.AVLTree.fst(198,4-198,21)
                             (BoxBool_proj_0
                              (Pulse.Lib.Spec.AVLTree.forall_keys
                               uu___522
                               x_b24b76ed28dff2edd02b80ef270681c2_1
                               @x3
                               x_b4e6d1fdc07b40518de0182482e31af7_4)))
                            ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
                            (and
                             ;; def=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75); use=Pulse.Lib.Spec.AVLTree.fst(198,70-198,75)
                             (or
                              label_7
                              ;; def=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75); use=Pulse.Lib.Spec.AVLTree.fst(198,70-198,75)
                              (Valid
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75); use=Pulse.Lib.Spec.AVLTree.fst(198,70-198,75)
                               (Prims.precedes
                                uu___522
                                uu___522
                                (Pulse.Lib.Spec.AVLTree.tree
                                 uu___522
                                 x_b24b76ed28dff2edd02b80ef270681c2_1)
                                (Pulse.Lib.Spec.AVLTree.tree
                                 uu___522
                                 x_b24b76ed28dff2edd02b80ef270681c2_1)
                                @x4
                                x_4a316d066198429d6558403bbeea7074_2)))
                             ;; def=Prims.fst(419,66-419,102); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
                             (forall ((@x7 Term))
                              (! (implies
                                (and
                                 (HasType @x7 (Tm_arrow_272a4205e2f934f2a322416d04fbdb6a uu___522))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(192,56-192,61); use=Pulse.Lib.Spec.AVLTree.fst(195,4-198,75)
                                 (= x_b4e6d1fdc07b40518de0182482e31af7_4 @x7))
                                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                (and
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(193,20-193,51); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 x_b24b76ed28dff2edd02b80ef270681c2_1)
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(193,31-193,38); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                     (BoxBool_proj_0
                                      (ApplyTT x_b4e6d1fdc07b40518de0182482e31af7_3 @x8)))
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                    (or
                                     label_8
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                     (BoxBool_proj_0
                                      (ApplyTT x_b4e6d1fdc07b40518de0182482e31af7_4 @x8))))
                                   :qid @query.13))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                 (or
                                  label_9
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                  (BoxBool_proj_0
                                   (Pulse.Lib.Spec.AVLTree.forall_keys
                                    uu___522
                                    x_b24b76ed28dff2edd02b80ef270681c2_1
                                    @x4
                                    x_b4e6d1fdc07b40518de0182482e31af7_3)))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                 (forall ((@x8 Term))
                                  (! (implies
                                    (and
                                     (HasType @x8 Prims.unit)
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(194,19-194,38); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                     (BoxBool_proj_0
                                      (Pulse.Lib.Spec.AVLTree.forall_keys
                                       uu___522
                                       x_b24b76ed28dff2edd02b80ef270681c2_1
                                       @x4
                                       x_b4e6d1fdc07b40518de0182482e31af7_4)))
                                    ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                    (Valid
                                     ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(198,40-198,57)
                                     (ApplyTT @x1 @x8)))
                                   :qid @query.14))))
                               :qid @query.12))))
                           :qid @query.11))))
                       :qid @query.9))))
                   :qid @query.8)))
                :qid @query.7)))
             :qid @query.6)))))
        :qid @query.3)))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.forall_keys_trans, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Pervasives.Native.__proj__Some__item__v (Universe Term Term) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.__proj__Node__item__right (Universe Term Term) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.rotate_left (Universe Term Term) Term)
(declare-fun Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb (Universe Term) Term)
; Equation for Pulse.Lib.Spec.AVLTree.rotate_left
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.rotate_left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(171,4-171,15); use=Pulse.Lib.Spec.AVLTree.fst(171,4-171,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.rotate_left @u0 @x1 @x2)
     (let ((@lb3 @x2))
      (ite
       (and
        (is-Pulse.Lib.Spec.AVLTree.Node @lb3)
        (is-Pulse.Lib.Spec.AVLTree.Node (Pulse.Lib.Spec.AVLTree.Node_@right @lb3)))
       (FStar.Pervasives.Native.Some
        @u0
        (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)
        (Pulse.Lib.Spec.AVLTree.Node
         @u0
         @x1
         (Pulse.Lib.Spec.AVLTree.Node_@data (Pulse.Lib.Spec.AVLTree.Node_@right @lb3))
         (Pulse.Lib.Spec.AVLTree.Node
          @u0
          @x1
          (Pulse.Lib.Spec.AVLTree.Node_@data @lb3)
          (Pulse.Lib.Spec.AVLTree.Node_@left @lb3)
          (Pulse.Lib.Spec.AVLTree.Node_@left (Pulse.Lib.Spec.AVLTree.Node_@right @lb3)))
         (Pulse.Lib.Spec.AVLTree.Node_@right (Pulse.Lib.Spec.AVLTree.Node_@right @lb3))))
       (FStar.Pervasives.Native.None @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))))
    :pattern ((Pulse.Lib.Spec.AVLTree.rotate_left @u0 @x1 @x2))
    :qid equation_Pulse.Lib.Spec.AVLTree.rotate_left))
  :named equation_Pulse.Lib.Spec.AVLTree.rotate_left))
; haseq for Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1)))
     (Valid (Prims.hasEq @u0 (FStar.Pervasives.Native.option @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1))))
    :qid haseqTm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named haseqTm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; Projector equation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=FStar.Pervasives.Native.fst(33,11-33,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2)
     (FStar.Pervasives.Native.Some_@v @x2))
    :pattern ((FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2))
    :qid proj_equation_FStar.Pervasives.Native.Some_@v))
  :named proj_equation_FStar.Pervasives.Native.Some_@v))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.__proj__Node__item__right; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,37-15,42); use=Pulse.Lib.Spec.AVLTree.fst(15,37-15,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right @u0 @x1 @x2)
     (Pulse.Lib.Spec.AVLTree.Node_@right @x2))
    :pattern ((Pulse.Lib.Spec.AVLTree.__proj__Node__item__right @u0 @x1 @x2))
    :qid proj_equation_Pulse.Lib.Spec.AVLTree.Node_@right))
  :named proj_equation_Pulse.Lib.Spec.AVLTree.Node_@right))
; refinement_interpretation
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Pervasives.Native.option @u2 @x3))
      ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
      (BoxBool_proj_0 (FStar.Pervasives.Native.uu___is_Some @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_interpretation_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; refinement kinding
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=FStar.Pervasives.Native.fst(33,4-33,8)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
  :named refinement_kinding_Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb))
; free var typing
;;; Fact-ids: Name FStar.Pervasives.Native.__proj__Some__item__v; Namespace FStar.Pervasives.Native
(assert
 (! ;; def=FStar.Pervasives.Native.fst(33,11-33,12); use=FStar.Pervasives.Native.fst(33,11-33,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_4453a6988256fc39c3c5b6a9d26a15eb @u0 @x1)))
     (HasType (FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2) @x1))
    :pattern ((FStar.Pervasives.Native.__proj__Some__item__v @u0 @x1 @x2))
    :qid typing_FStar.Pervasives.Native.__proj__Some__item__v))
  :named typing_FStar.Pervasives.Native.__proj__Some__item__v))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.__proj__Node__item__right; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,37-15,42); use=Pulse.Lib.Spec.AVLTree.fst(15,37-15,42)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc @u0 @x1)))
     (HasType
      (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right @u0 @x1 @x2)
      (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.__proj__Node__item__right @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.__proj__Node__item__right))
  :named typing_Pulse.Lib.Spec.AVLTree.__proj__Node__item__right))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.rotate_left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(171,4-171,15); use=Pulse.Lib.Spec.AVLTree.fst(171,4-171,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
     (HasType
      (Pulse.Lib.Spec.AVLTree.rotate_left @u0 @x1 @x2)
      (FStar.Pervasives.Native.option @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))))
    :pattern ((Pulse.Lib.Spec.AVLTree.rotate_left @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.rotate_left))
  :named typing_Pulse.Lib.Spec.AVLTree.rotate_left))
(push) ;; push{1
; universe local constant
(declare-fun uu___276 () Universe)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_6ee5576ac0551bf0641b18e67d546519 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(201,20-201,57); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_6ee5576ac0551bf0641b18e67d546519 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_6ee5576ac0551bf0641b18e67d546519 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6ee5576ac0551bf0641b18e67d546519))
  :named refinement_kinding_Tm_refine_6ee5576ac0551bf0641b18e67d546519))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(201,20-201,57); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6ee5576ac0551bf0641b18e67d546519 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(201,20-201,32); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
      (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.is_bst @u2 @x3 @x4 @x5))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(201,36-201,57); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_left @u2 @x3 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6ee5576ac0551bf0641b18e67d546519 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_6ee5576ac0551bf0641b18e67d546519))
  :named refinement_interpretation_Tm_refine_6ee5576ac0551bf0641b18e67d546519))
; haseq for Tm_refine_6ee5576ac0551bf0641b18e67d546519
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(201,20-201,57); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6ee5576ac0551bf0641b18e67d546519 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_6ee5576ac0551bf0641b18e67d546519 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_6ee5576ac0551bf0641b18e67d546519))
  :named haseqTm_refine_6ee5576ac0551bf0641b18e67d546519))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_2bb0d4842be77cca503790fc1e528df3))
  :named @kick_partial_app_2bb0d4842be77cca503790fc1e528df3))

; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.is_bst cmp r /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_left r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_left r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.is_bst cmp r /\ Some? (Pulse.Lib.Spec.AVLTree.rotate_left r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.rotate_left r).v ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.right) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r == Pulse.Lib.Spec.AVLTree.Node b b (Pulse.Lib.Spec.AVLTree.Node b b b) ==>
;           Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) ==>
;               Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) ==>
;                   (forall (x: a).
;                       Pulse.Lib.Spec.AVLTree.key_left cmp b x ==>
;                       Pulse.Lib.Spec.AVLTree.key_left cmp b x) /\
;                   Pulse.Lib.Spec.AVLTree.forall_keys b (Pulse.Lib.Spec.AVLTree.key_left cmp b) /\
;                   (forall (pure_result: Prims.unit).
;                       Pulse.Lib.Spec.AVLTree.forall_keys b (Pulse.Lib.Spec.AVLTree.key_left cmp b) ==>
;                       p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_left_bst’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___276))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___276 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_refine_6ee5576ac0551bf0641b18e67d546519 uu___276 @x0 @x1 @x2))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(201,88-201,103)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___276
             (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left uu___276 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(201,20-201,32); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
           (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.is_bst uu___276 @x0 @x1 @x2))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(201,36-201,57); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___276
             (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left uu___276 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(201,68-201,104); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(201,68-201,104); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.is_bst
                  uu___276
                  @x0
                  @x1
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___276
                   (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_left uu___276 @x0 @x2))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
                (ApplyTT @x3 @x4)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(200,43-203,8); use=Pulse.Lib.Spec.AVLTree.fst(202,10-203,8)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(200,43-203,8); use=Pulse.Lib.Spec.AVLTree.fst(202,10-203,8)
             (and
              (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___276 @x0 @x2))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___276
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right uu___276 @x0 @x2)))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0))
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(202,4-206,60)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0))
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(200,43-203,28); use=Pulse.Lib.Spec.AVLTree.fst(202,10-203,28)
                           (=
                            @x2
                            (Pulse.Lib.Spec.AVLTree.Node
                             uu___276
                             @x0
                             @x4
                             @x5
                             (Pulse.Lib.Spec.AVLTree.Node uu___276 @x0 @x6 @x7 @x8))))
                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(204,6-204,12)
                          (and
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(204,13-204,40); use=Pulse.Lib.Spec.AVLTree.fst(204,6-204,12)
                           (or
                            label_5
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(204,13-204,40); use=Pulse.Lib.Spec.AVLTree.fst(204,6-204,12)
                            (BoxBool_proj_0
                             (Pulse.Lib.Spec.AVLTree.is_bst
                              uu___276
                              @x0
                              @x1
                              (Pulse.Lib.Spec.AVLTree.Node uu___276 @x0 @x6 @x7 @x8))))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(204,6-204,12)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.unit)
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(204,13-204,40); use=Pulse.Lib.Spec.AVLTree.fst(204,6-204,12)
                               (BoxBool_proj_0
                                (Pulse.Lib.Spec.AVLTree.is_bst
                                 uu___276
                                 @x0
                                 @x1
                                 (Pulse.Lib.Spec.AVLTree.Node uu___276 @x0 @x6 @x7 @x8))))
                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(205,6-205,12)
                              (and
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(205,13-205,40); use=Pulse.Lib.Spec.AVLTree.fst(205,6-205,12)
                               (or
                                label_6
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(205,13-205,40); use=Pulse.Lib.Spec.AVLTree.fst(205,6-205,12)
                                (BoxBool_proj_0
                                 (Pulse.Lib.Spec.AVLTree.is_bst
                                  uu___276
                                  @x0
                                  @x1
                                  (Pulse.Lib.Spec.AVLTree.Node uu___276 @x0 @x4 @x5 @x7))))
                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(205,6-205,12)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.unit)
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(205,13-205,40); use=Pulse.Lib.Spec.AVLTree.fst(205,6-205,12)
                                   (BoxBool_proj_0
                                    (Pulse.Lib.Spec.AVLTree.is_bst
                                     uu___276
                                     @x0
                                     @x1
                                     (Pulse.Lib.Spec.AVLTree.Node uu___276 @x0 @x4 @x5 @x7))))
                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                  (and
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(193,20-193,51); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 @x0)
                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(193,31-193,38); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                       (BoxBool_proj_0
                                        (Pulse.Lib.Spec.AVLTree.key_left uu___276 @x0 @x1 @x4 @x11)))
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                      (or
                                       label_7
                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                       (BoxBool_proj_0
                                        (Pulse.Lib.Spec.AVLTree.key_left uu___276 @x0 @x1 @x6 @x11))))
                                     :qid @query.11))
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                   (or
                                    label_8
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                    (BoxBool_proj_0
                                     (Pulse.Lib.Spec.AVLTree.forall_keys
                                      uu___276
                                      @x0
                                      @x5
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___276) @x0)
                                        @x1)
                                       @x4))))
                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 Prims.unit)
                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(194,19-194,38); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                       (BoxBool_proj_0
                                        (Pulse.Lib.Spec.AVLTree.forall_keys
                                         uu___276
                                         @x0
                                         @x5
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (Pulse.Lib.Spec.AVLTree.key_left@tok uu___276)
                                            @x0)
                                           @x1)
                                          @x6))))
                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                      (Valid
                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(206,6-206,23)
                                       (ApplyTT @x3 @x11)))
                                     :qid @query.12))))
                                 :qid @query.10))))
                             :qid @query.9))))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_left_bst, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Spec.AVLTree.__proj__Node__item__left (Universe Term Term) Term)
(declare-fun Pulse.Lib.Spec.AVLTree.rotate_right (Universe Term Term) Term)
; Equation for Pulse.Lib.Spec.AVLTree.rotate_right
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.rotate_right; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(176,4-176,16); use=Pulse.Lib.Spec.AVLTree.fst(176,4-176,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.rotate_right @u0 @x1 @x2)
     (let ((@lb3 @x2))
      (ite
       (and
        (is-Pulse.Lib.Spec.AVLTree.Node @lb3)
        (is-Pulse.Lib.Spec.AVLTree.Node (Pulse.Lib.Spec.AVLTree.Node_@left @lb3)))
       (FStar.Pervasives.Native.Some
        @u0
        (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)
        (Pulse.Lib.Spec.AVLTree.Node
         @u0
         @x1
         (Pulse.Lib.Spec.AVLTree.Node_@data (Pulse.Lib.Spec.AVLTree.Node_@left @lb3))
         (Pulse.Lib.Spec.AVLTree.Node_@left (Pulse.Lib.Spec.AVLTree.Node_@left @lb3))
         (Pulse.Lib.Spec.AVLTree.Node
          @u0
          @x1
          (Pulse.Lib.Spec.AVLTree.Node_@data @lb3)
          (Pulse.Lib.Spec.AVLTree.Node_@right (Pulse.Lib.Spec.AVLTree.Node_@left @lb3))
          (Pulse.Lib.Spec.AVLTree.Node_@right @lb3))))
       (FStar.Pervasives.Native.None @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))))
    :pattern ((Pulse.Lib.Spec.AVLTree.rotate_right @u0 @x1 @x2))
    :qid equation_Pulse.Lib.Spec.AVLTree.rotate_right))
  :named equation_Pulse.Lib.Spec.AVLTree.rotate_right))
; Projector equation
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.__proj__Node__item__left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,21-15,25); use=Pulse.Lib.Spec.AVLTree.fst(15,21-15,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left @u0 @x1 @x2)
     (Pulse.Lib.Spec.AVLTree.Node_@left @x2))
    :pattern ((Pulse.Lib.Spec.AVLTree.__proj__Node__item__left @u0 @x1 @x2))
    :qid proj_equation_Pulse.Lib.Spec.AVLTree.Node_@left))
  :named proj_equation_Pulse.Lib.Spec.AVLTree.Node_@left))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.__proj__Node__item__left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(15,21-15,25); use=Pulse.Lib.Spec.AVLTree.fst(15,21-15,25)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_refine_0fed81a2d20c0801ac680fd185b44ffc @u0 @x1)))
     (HasType
      (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left @u0 @x1 @x2)
      (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
    :pattern ((Pulse.Lib.Spec.AVLTree.__proj__Node__item__left @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.__proj__Node__item__left))
  :named typing_Pulse.Lib.Spec.AVLTree.__proj__Node__item__left))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.rotate_right; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(176,4-176,16); use=Pulse.Lib.Spec.AVLTree.fst(176,4-176,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
     (HasType
      (Pulse.Lib.Spec.AVLTree.rotate_right @u0 @x1 @x2)
      (FStar.Pervasives.Native.option @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))))
    :pattern ((Pulse.Lib.Spec.AVLTree.rotate_right @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.rotate_right))
  :named typing_Pulse.Lib.Spec.AVLTree.rotate_right))
(push) ;; push{1
; universe local constant
(declare-fun uu___276 () Universe)
(declare-fun label_8 () Bool)
(declare-fun label_7 () Bool)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_65cce159a630e3388c24761929c9fc2f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(209,20-209,58); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_65cce159a630e3388c24761929c9fc2f @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_65cce159a630e3388c24761929c9fc2f @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_65cce159a630e3388c24761929c9fc2f))
  :named refinement_kinding_Tm_refine_65cce159a630e3388c24761929c9fc2f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(209,20-209,58); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_65cce159a630e3388c24761929c9fc2f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(209,20-209,32); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
      (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.is_bst @u2 @x3 @x4 @x5))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(209,36-209,58); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_right @u2 @x3 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_65cce159a630e3388c24761929c9fc2f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_65cce159a630e3388c24761929c9fc2f))
  :named refinement_interpretation_Tm_refine_65cce159a630e3388c24761929c9fc2f))
; haseq for Tm_refine_65cce159a630e3388c24761929c9fc2f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(209,20-209,58); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_65cce159a630e3388c24761929c9fc2f @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_65cce159a630e3388c24761929c9fc2f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_65cce159a630e3388c24761929c9fc2f))
  :named haseqTm_refine_65cce159a630e3388c24761929c9fc2f))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_b7439511276004cb0ac3ce49b5a611d1))
  :named @kick_partial_app_b7439511276004cb0ac3ce49b5a611d1))

; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.is_bst cmp r /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_right r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_right r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.is_bst cmp r /\ Some? (Pulse.Lib.Spec.AVLTree.rotate_right r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.rotate_right r).v ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.left) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r == Pulse.Lib.Spec.AVLTree.Node b (Pulse.Lib.Spec.AVLTree.Node b b b) b ==>
;           Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) ==>
;               Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) ==>
;                   (forall (x: a).
;                       Pulse.Lib.Spec.AVLTree.key_right cmp b x ==>
;                       Pulse.Lib.Spec.AVLTree.key_right cmp b x) /\
;                   Pulse.Lib.Spec.AVLTree.forall_keys b (Pulse.Lib.Spec.AVLTree.key_right cmp b) /\
;                   (forall (pure_result: Prims.unit).
;                       Pulse.Lib.Spec.AVLTree.forall_keys b (Pulse.Lib.Spec.AVLTree.key_right cmp b) ==>
;                       p pure_result)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_right_bst’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___276))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___276 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_refine_65cce159a630e3388c24761929c9fc2f uu___276 @x0 @x1 @x2))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(209,89-209,105)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___276
             (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right uu___276 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(209,20-209,32); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
           (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.is_bst uu___276 @x0 @x1 @x2))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(209,36-209,58); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___276
             (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right uu___276 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(209,69-209,106); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(209,69-209,106); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.is_bst
                  uu___276
                  @x0
                  @x1
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___276
                   (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_right uu___276 @x0 @x2))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
                (ApplyTT @x3 @x4)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(208,44-211,8); use=Pulse.Lib.Spec.AVLTree.fst(210,10-211,8)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(208,44-211,8); use=Pulse.Lib.Spec.AVLTree.fst(210,10-211,8)
             (and
              (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___276 @x0 @x2))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___276
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left uu___276 @x0 @x2)))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0))
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0))
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(210,4-214,62)
                       (forall ((@x8 Term))
                        (! (implies
                          (and
                           (HasType @x8 (Pulse.Lib.Spec.AVLTree.tree uu___276 @x0))
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(208,44-211,28); use=Pulse.Lib.Spec.AVLTree.fst(210,10-211,28)
                           (=
                            @x2
                            (Pulse.Lib.Spec.AVLTree.Node
                             uu___276
                             @x0
                             @x4
                             (Pulse.Lib.Spec.AVLTree.Node uu___276 @x0 @x5 @x6 @x7)
                             @x8)))
                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(212,6-212,12)
                          (and
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(212,13-212,40); use=Pulse.Lib.Spec.AVLTree.fst(212,6-212,12)
                           (or
                            label_5
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(212,13-212,40); use=Pulse.Lib.Spec.AVLTree.fst(212,6-212,12)
                            (BoxBool_proj_0
                             (Pulse.Lib.Spec.AVLTree.is_bst
                              uu___276
                              @x0
                              @x1
                              (Pulse.Lib.Spec.AVLTree.Node uu___276 @x0 @x5 @x6 @x7))))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(212,6-212,12)
                           (forall ((@x9 Term))
                            (! (implies
                              (and
                               (HasType @x9 Prims.unit)
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(212,13-212,40); use=Pulse.Lib.Spec.AVLTree.fst(212,6-212,12)
                               (BoxBool_proj_0
                                (Pulse.Lib.Spec.AVLTree.is_bst
                                 uu___276
                                 @x0
                                 @x1
                                 (Pulse.Lib.Spec.AVLTree.Node uu___276 @x0 @x5 @x6 @x7))))
                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(213,6-213,12)
                              (and
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(213,13-213,40); use=Pulse.Lib.Spec.AVLTree.fst(213,6-213,12)
                               (or
                                label_6
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(213,13-213,40); use=Pulse.Lib.Spec.AVLTree.fst(213,6-213,12)
                                (BoxBool_proj_0
                                 (Pulse.Lib.Spec.AVLTree.is_bst
                                  uu___276
                                  @x0
                                  @x1
                                  (Pulse.Lib.Spec.AVLTree.Node uu___276 @x0 @x4 @x7 @x8))))
                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(213,6-213,12)
                               (forall ((@x10 Term))
                                (! (implies
                                  (and
                                   (HasType @x10 Prims.unit)
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(213,13-213,40); use=Pulse.Lib.Spec.AVLTree.fst(213,6-213,12)
                                   (BoxBool_proj_0
                                    (Pulse.Lib.Spec.AVLTree.is_bst
                                     uu___276
                                     @x0
                                     @x1
                                     (Pulse.Lib.Spec.AVLTree.Node uu___276 @x0 @x4 @x7 @x8))))
                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                  (and
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(193,20-193,51); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 @x0)
                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(193,31-193,38); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                       (BoxBool_proj_0
                                        (Pulse.Lib.Spec.AVLTree.key_right uu___276 @x0 @x1 @x4 @x11)))
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                      (or
                                       label_7
                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                       (BoxBool_proj_0
                                        (Pulse.Lib.Spec.AVLTree.key_right uu___276 @x0 @x1 @x5 @x11))))
                                     :qid @query.11))
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                   (or
                                    label_8
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                    (BoxBool_proj_0
                                     (Pulse.Lib.Spec.AVLTree.forall_keys
                                      uu___276
                                      @x0
                                      @x8
                                      (ApplyTT
                                       (ApplyTT
                                        (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___276) @x0)
                                        @x1)
                                       @x4))))
                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                   (forall ((@x11 Term))
                                    (! (implies
                                      (and
                                       (HasType @x11 Prims.unit)
                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(194,19-194,38); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                       (BoxBool_proj_0
                                        (Pulse.Lib.Spec.AVLTree.forall_keys
                                         uu___276
                                         @x0
                                         @x8
                                         (ApplyTT
                                          (ApplyTT
                                           (ApplyTT
                                            (Pulse.Lib.Spec.AVLTree.key_right@tok uu___276)
                                            @x0)
                                           @x1)
                                          @x5))))
                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                      (Valid
                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(214,6-214,23)
                                       (ApplyTT @x3 @x11)))
                                     :qid @query.12))))
                                 :qid @query.10))))
                             :qid @query.9))))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_right_bst, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Spec.AVLTree.rotate_right_left (Universe Term Term) Term)
; Equation for Pulse.Lib.Spec.AVLTree.rotate_right_left
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.rotate_right_left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(181,4-181,21); use=Pulse.Lib.Spec.AVLTree.fst(181,4-181,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.rotate_right_left @u0 @x1 @x2)
     (let ((@lb3 @x2))
      (ite
       (and
        (is-Pulse.Lib.Spec.AVLTree.Node @lb3)
        (is-Pulse.Lib.Spec.AVLTree.Node (Pulse.Lib.Spec.AVLTree.Node_@right @lb3))
        (is-Pulse.Lib.Spec.AVLTree.Node
         (Pulse.Lib.Spec.AVLTree.Node_@left (Pulse.Lib.Spec.AVLTree.Node_@right @lb3))))
       (FStar.Pervasives.Native.Some
        @u0
        (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)
        (Pulse.Lib.Spec.AVLTree.Node
         @u0
         @x1
         (Pulse.Lib.Spec.AVLTree.Node_@data
          (Pulse.Lib.Spec.AVLTree.Node_@left (Pulse.Lib.Spec.AVLTree.Node_@right @lb3)))
         (Pulse.Lib.Spec.AVLTree.Node
          @u0
          @x1
          (Pulse.Lib.Spec.AVLTree.Node_@data @lb3)
          (Pulse.Lib.Spec.AVLTree.Node_@left @lb3)
          (Pulse.Lib.Spec.AVLTree.Node_@left
           (Pulse.Lib.Spec.AVLTree.Node_@left (Pulse.Lib.Spec.AVLTree.Node_@right @lb3))))
         (Pulse.Lib.Spec.AVLTree.Node
          @u0
          @x1
          (Pulse.Lib.Spec.AVLTree.Node_@data (Pulse.Lib.Spec.AVLTree.Node_@right @lb3))
          (Pulse.Lib.Spec.AVLTree.Node_@right
           (Pulse.Lib.Spec.AVLTree.Node_@left (Pulse.Lib.Spec.AVLTree.Node_@right @lb3)))
          (Pulse.Lib.Spec.AVLTree.Node_@right (Pulse.Lib.Spec.AVLTree.Node_@right @lb3)))))
       (FStar.Pervasives.Native.None @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))))
    :pattern ((Pulse.Lib.Spec.AVLTree.rotate_right_left @u0 @x1 @x2))
    :qid equation_Pulse.Lib.Spec.AVLTree.rotate_right_left))
  :named equation_Pulse.Lib.Spec.AVLTree.rotate_right_left))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.rotate_right_left; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(181,4-181,21); use=Pulse.Lib.Spec.AVLTree.fst(181,4-181,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
     (HasType
      (Pulse.Lib.Spec.AVLTree.rotate_right_left @u0 @x1 @x2)
      (FStar.Pervasives.Native.option @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))))
    :pattern ((Pulse.Lib.Spec.AVLTree.rotate_right_left @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.rotate_right_left))
  :named typing_Pulse.Lib.Spec.AVLTree.rotate_right_left))
(push) ;; push{1
; universe local constant
(declare-fun uu___613 () Universe)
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
(declare-fun Tm_refine_8f532903c7196ad862c1967d6c569aa7 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(217,20-217,63); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_8f532903c7196ad862c1967d6c569aa7 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_8f532903c7196ad862c1967d6c569aa7 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_8f532903c7196ad862c1967d6c569aa7))
  :named refinement_kinding_Tm_refine_8f532903c7196ad862c1967d6c569aa7))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(217,20-217,63); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_8f532903c7196ad862c1967d6c569aa7 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(217,20-217,32); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
      (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.is_bst @u2 @x3 @x4 @x5))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(217,36-217,63); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_right_left @u2 @x3 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_8f532903c7196ad862c1967d6c569aa7 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_8f532903c7196ad862c1967d6c569aa7))
  :named refinement_interpretation_Tm_refine_8f532903c7196ad862c1967d6c569aa7))
; haseq for Tm_refine_8f532903c7196ad862c1967d6c569aa7
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(217,20-217,63); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_8f532903c7196ad862c1967d6c569aa7 @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_8f532903c7196ad862c1967d6c569aa7 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_8f532903c7196ad862c1967d6c569aa7))
  :named haseqTm_refine_8f532903c7196ad862c1967d6c569aa7))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_2d6c050318e132c8ff9a7cd5803f5407))
  :named @kick_partial_app_2d6c050318e132c8ff9a7cd5803f5407))

; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_e65f9bcb66b7dea74aded5422504b313))
  :named @kick_partial_app_e65f9bcb66b7dea74aded5422504b313))









; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.is_bst cmp r /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_right_left r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_right_left r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.is_bst cmp r /\ Some? (Pulse.Lib.Spec.AVLTree.rotate_right_left r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.rotate_right_left r).v ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.right && Node? r.right.left) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r ==
;           Pulse.Lib.Spec.AVLTree.Node b
;             b
;             (Pulse.Lib.Spec.AVLTree.Node b (Pulse.Lib.Spec.AVLTree.Node b b b) b) ==>
;           Pulse.Lib.Spec.AVLTree.is_bst cmp
;             (Pulse.Lib.Spec.AVLTree.Node b (Pulse.Lib.Spec.AVLTree.Node b b b) b) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.is_bst cmp
;                 (Pulse.Lib.Spec.AVLTree.Node b (Pulse.Lib.Spec.AVLTree.Node b b b) b) ==>
;               Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) ==>
;                   (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                       Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                       (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                           Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                             (Pulse.Lib.Spec.AVLTree.key_right cmp b) /\
;                           (forall (pure_result: Prims.unit).
;                               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                                 (Pulse.Lib.Spec.AVLTree.key_right cmp b) ==>
;                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                 (Pulse.Lib.Spec.AVLTree.key_right cmp b) /\
;                               (forall (pure_result: Prims.unit).
;                                   Pulse.Lib.Spec.AVLTree.forall_keys b
;                                     (Pulse.Lib.Spec.AVLTree.key_right cmp b) ==>
;                                   Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                                   (forall (pure_result: Prims.unit).
;                                       Pulse.Lib.Spec.AVLTree.is_bst cmp b ==>
;                                       Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                                       (forall (pure_result: Prims.unit).
;                                           Pulse.Lib.Spec.AVLTree.is_bst cmp b ==>
;                                           (forall (x: a).
;                                               Pulse.Lib.Spec.AVLTree.key_left cmp b x ==>
;                                               Pulse.Lib.Spec.AVLTree.key_left cmp b x) /\
;                                           Pulse.Lib.Spec.AVLTree.forall_keys b
;                                             (Pulse.Lib.Spec.AVLTree.key_left cmp b) /\
;                                           (forall (pure_result: Prims.unit).
;                                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                 (Pulse.Lib.Spec.AVLTree.key_left cmp b) ==>
;                                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                 (Pulse.Lib.Spec.AVLTree.key_left cmp b) /\
;                                               (forall (pure_result: Prims.unit).
;                                                   Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                     (Pulse.Lib.Spec.AVLTree.key_left cmp b) ==>
;                                                   (forall (x: a).
;                                                       Pulse.Lib.Spec.AVLTree.key_right cmp b x ==>
;                                                       Pulse.Lib.Spec.AVLTree.key_right cmp b x) /\
;                                                   Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                     (Pulse.Lib.Spec.AVLTree.key_right cmp b) /\
;                                                   (forall (pure_result: Prims.unit).
;                                                       Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                         (Pulse.Lib.Spec.AVLTree.key_right cmp b) ==>
;                                                       Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                         (Pulse.Lib.Spec.AVLTree.key_right cmp b) /\
;                                                       (forall (pure_result: Prims.unit).
;                                                           Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                             (Pulse.Lib.Spec.AVLTree.key_right cmp b) ==>
;                                                           p pure_result))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_right_left_bst’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___613))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___613 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_refine_8f532903c7196ad862c1967d6c569aa7 uu___613 @x0 @x1 @x2))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(217,94-217,115)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___613
             (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right_left uu___613 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(217,20-217,32); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
           (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.is_bst uu___613 @x0 @x1 @x2))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(217,36-217,63); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___613
             (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right_left uu___613 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(217,74-217,116); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(217,74-217,116); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.is_bst
                  uu___613
                  @x0
                  @x1
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___613
                   (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_right_left uu___613 @x0 @x2))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
                (ApplyTT @x3 @x4)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(216,49-219,19); use=Pulse.Lib.Spec.AVLTree.fst(218,10-219,19)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(216,49-219,19); use=Pulse.Lib.Spec.AVLTree.fst(218,10-219,19)
             (and
              (BoxBool_proj_0
               (Prims.op_AmpAmp
                (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___613 @x0 @x2)
                (Pulse.Lib.Spec.AVLTree.uu___is_Node
                 uu___613
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right uu___613 @x0 @x2))))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___613
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left
                 uu___613
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right uu___613 @x0 @x2))))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 @x0)
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
                       (forall ((@x8 Term))
                        (! (implies
                          (HasType @x8 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
                          (forall ((@x9 Term))
                           (! (implies
                             (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(216,49-219,40); use=Pulse.Lib.Spec.AVLTree.fst(218,10-219,40)
                                 (=
                                  @x2
                                  (Pulse.Lib.Spec.AVLTree.Node
                                   uu___613
                                   @x0
                                   @x4
                                   @x5
                                   (Pulse.Lib.Spec.AVLTree.Node
                                    uu___613
                                    @x0
                                    @x6
                                    (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x7 @x8 @x9)
                                    @x10))))
                                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(220,4-220,10)
                                (and
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(220,11-220,50); use=Pulse.Lib.Spec.AVLTree.fst(220,4-220,10)
                                 (or
                                  label_5
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(220,11-220,50); use=Pulse.Lib.Spec.AVLTree.fst(220,4-220,10)
                                  (BoxBool_proj_0
                                   (Pulse.Lib.Spec.AVLTree.is_bst
                                    uu___613
                                    @x0
                                    @x1
                                    (Pulse.Lib.Spec.AVLTree.Node
                                     uu___613
                                     @x0
                                     @x6
                                     (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x7 @x8 @x9)
                                     @x10))))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(220,4-220,10)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 Prims.unit)
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(220,11-220,50); use=Pulse.Lib.Spec.AVLTree.fst(220,4-220,10)
                                     (BoxBool_proj_0
                                      (Pulse.Lib.Spec.AVLTree.is_bst
                                       uu___613
                                       @x0
                                       @x1
                                       (Pulse.Lib.Spec.AVLTree.Node
                                        uu___613
                                        @x0
                                        @x6
                                        (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x7 @x8 @x9)
                                        @x10))))
                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(221,4-221,10)
                                    (and
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(221,11-221,38); use=Pulse.Lib.Spec.AVLTree.fst(221,4-221,10)
                                     (or
                                      label_6
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(221,11-221,38); use=Pulse.Lib.Spec.AVLTree.fst(221,4-221,10)
                                      (BoxBool_proj_0
                                       (Pulse.Lib.Spec.AVLTree.is_bst
                                        uu___613
                                        @x0
                                        @x1
                                        (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x7 @x8 @x9))))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(221,4-221,10)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Prims.unit)
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(221,11-221,38); use=Pulse.Lib.Spec.AVLTree.fst(221,4-221,10)
                                         (BoxBool_proj_0
                                          (Pulse.Lib.Spec.AVLTree.is_bst
                                           uu___613
                                           @x0
                                           @x1
                                           (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x7 @x8 @x9))))
                                        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(222,8-222,27); use=Pulse.Lib.Spec.AVLTree.fst(222,8-222,27)
                                            (=
                                             (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x4 @x5 @x8)
                                             @x13))
                                           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(218,4-235,48)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x14
                                                (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(223,8-223,28); use=Pulse.Lib.Spec.AVLTree.fst(223,8-223,28)
                                               (=
                                                (Pulse.Lib.Spec.AVLTree.Node
                                                 uu___613
                                                 @x0
                                                 @x6
                                                 @x9
                                                 @x10)
                                                @x14))
                                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(225,4-225,10)
                                              (and
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(225,11-225,57); use=Pulse.Lib.Spec.AVLTree.fst(225,4-225,10)
                                               (or
                                                label_7
                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(225,11-225,57); use=Pulse.Lib.Spec.AVLTree.fst(225,4-225,10)
                                                (BoxBool_proj_0
                                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                                  uu___613
                                                  @x0
                                                  (Pulse.Lib.Spec.AVLTree.Node
                                                   uu___613
                                                   @x0
                                                   @x7
                                                   @x8
                                                   @x9)
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (Pulse.Lib.Spec.AVLTree.key_right@tok uu___613)
                                                     @x0)
                                                    @x1)
                                                   @x4))))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(225,4-225,10)
                                               (forall ((@x15 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x15 Prims.unit)
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(225,11-225,57); use=Pulse.Lib.Spec.AVLTree.fst(225,4-225,10)
                                                   (BoxBool_proj_0
                                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                                     uu___613
                                                     @x0
                                                     (Pulse.Lib.Spec.AVLTree.Node
                                                      uu___613
                                                      @x0
                                                      @x7
                                                      @x8
                                                      @x9)
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                         uu___613)
                                                        @x0)
                                                       @x1)
                                                      @x4))))
                                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(226,4-226,10)
                                                  (and
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(226,11-226,45); use=Pulse.Lib.Spec.AVLTree.fst(226,4-226,10)
                                                   (or
                                                    label_8
                                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(226,11-226,45); use=Pulse.Lib.Spec.AVLTree.fst(226,4-226,10)
                                                    (BoxBool_proj_0
                                                     (Pulse.Lib.Spec.AVLTree.forall_keys
                                                      uu___613
                                                      @x0
                                                      @x8
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                          uu___613)
                                                         @x0)
                                                        @x1)
                                                       @x4))))
                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(226,4-226,10)
                                                   (forall ((@x16 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x16 Prims.unit)
                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(226,11-226,45); use=Pulse.Lib.Spec.AVLTree.fst(226,4-226,10)
                                                       (BoxBool_proj_0
                                                        (Pulse.Lib.Spec.AVLTree.forall_keys
                                                         uu___613
                                                         @x0
                                                         @x8
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                             uu___613)
                                                            @x0)
                                                           @x1)
                                                          @x4))))
                                                      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(227,4-227,10)
                                                      (and
                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(227,11-227,28); use=Pulse.Lib.Spec.AVLTree.fst(227,4-227,10)
                                                       (or
                                                        label_9
                                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(227,11-227,28); use=Pulse.Lib.Spec.AVLTree.fst(227,4-227,10)
                                                        (BoxBool_proj_0
                                                         (Pulse.Lib.Spec.AVLTree.is_bst
                                                          uu___613
                                                          @x0
                                                          @x1
                                                          @x13)))
                                                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(227,4-227,10)
                                                       (forall ((@x17 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x17 Prims.unit)
                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(227,11-227,28); use=Pulse.Lib.Spec.AVLTree.fst(227,4-227,10)
                                                           (BoxBool_proj_0
                                                            (Pulse.Lib.Spec.AVLTree.is_bst
                                                             uu___613
                                                             @x0
                                                             @x1
                                                             @x13)))
                                                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(229,4-229,10)
                                                          (and
                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(229,11-229,29); use=Pulse.Lib.Spec.AVLTree.fst(229,4-229,10)
                                                           (or
                                                            label_10
                                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(229,11-229,29); use=Pulse.Lib.Spec.AVLTree.fst(229,4-229,10)
                                                            (BoxBool_proj_0
                                                             (Pulse.Lib.Spec.AVLTree.is_bst
                                                              uu___613
                                                              @x0
                                                              @x1
                                                              @x14)))
                                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(229,4-229,10)
                                                           (forall ((@x18 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x18 Prims.unit)
                                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(229,11-229,29); use=Pulse.Lib.Spec.AVLTree.fst(229,4-229,10)
                                                               (BoxBool_proj_0
                                                                (Pulse.Lib.Spec.AVLTree.is_bst
                                                                 uu___613
                                                                 @x0
                                                                 @x1
                                                                 @x14)))
                                                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(231,4-231,21)
                                                              (and
                                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(193,20-193,51); use=Pulse.Lib.Spec.AVLTree.fst(231,4-231,21)
                                                               (forall ((@x19 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x19 @x0)
                                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(193,31-193,38); use=Pulse.Lib.Spec.AVLTree.fst(231,4-231,21)
                                                                   (BoxBool_proj_0
                                                                    (Pulse.Lib.Spec.AVLTree.key_left
                                                                     uu___613
                                                                     @x0
                                                                     @x1
                                                                     @x4
                                                                     @x19)))
                                                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(231,4-231,21)
                                                                  (or
                                                                   label_11
                                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(231,4-231,21)
                                                                   (BoxBool_proj_0
                                                                    (Pulse.Lib.Spec.AVLTree.key_left
                                                                     uu___613
                                                                     @x0
                                                                     @x1
                                                                     @x7
                                                                     @x19))))
                                                                 :qid @query.19))
                                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(231,4-231,21)
                                                               (or
                                                                label_12
                                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(231,4-231,21)
                                                                (BoxBool_proj_0
                                                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                  uu___613
                                                                  @x0
                                                                  @x5
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                                      uu___613)
                                                                     @x0)
                                                                    @x1)
                                                                   @x4))))
                                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(231,4-231,21)
                                                               (forall ((@x19 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x19 Prims.unit)
                                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(194,19-194,38); use=Pulse.Lib.Spec.AVLTree.fst(231,4-231,21)
                                                                   (BoxBool_proj_0
                                                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                     uu___613
                                                                     @x0
                                                                     @x5
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                                         uu___613)
                                                                        @x0)
                                                                       @x1)
                                                                      @x7))))
                                                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(232,4-232,10)
                                                                  (and
                                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(232,11-232,46); use=Pulse.Lib.Spec.AVLTree.fst(232,4-232,10)
                                                                   (or
                                                                    label_13
                                                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(232,11-232,46); use=Pulse.Lib.Spec.AVLTree.fst(232,4-232,10)
                                                                    (BoxBool_proj_0
                                                                     (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                      uu___613
                                                                      @x0
                                                                      @x13
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                                          uu___613)
                                                                         @x0)
                                                                        @x1)
                                                                       @x7))))
                                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(232,4-232,10)
                                                                   (forall ((@x20 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x20 Prims.unit)
                                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(232,11-232,46); use=Pulse.Lib.Spec.AVLTree.fst(232,4-232,10)
                                                                       (BoxBool_proj_0
                                                                        (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                         uu___613
                                                                         @x0
                                                                         @x13
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                                             uu___613)
                                                                            @x0)
                                                                           @x1)
                                                                          @x7))))
                                                                      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(234,4-234,21)
                                                                      (and
                                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(193,20-193,51); use=Pulse.Lib.Spec.AVLTree.fst(234,4-234,21)
                                                                       (forall ((@x21 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x21 @x0)
                                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(193,31-193,38); use=Pulse.Lib.Spec.AVLTree.fst(234,4-234,21)
                                                                           (BoxBool_proj_0
                                                                            (Pulse.Lib.Spec.AVLTree.key_right
                                                                             uu___613
                                                                             @x0
                                                                             @x1
                                                                             @x6
                                                                             @x21)))
                                                                          ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(234,4-234,21)
                                                                          (or
                                                                           label_14
                                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(234,4-234,21)
                                                                           (BoxBool_proj_0
                                                                            (Pulse.Lib.Spec.AVLTree.key_right
                                                                             uu___613
                                                                             @x0
                                                                             @x1
                                                                             @x7
                                                                             @x21))))
                                                                         :qid @query.22))
                                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(234,4-234,21)
                                                                       (or
                                                                        label_15
                                                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(234,4-234,21)
                                                                        (BoxBool_proj_0
                                                                         (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                          uu___613
                                                                          @x0
                                                                          @x10
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                                              uu___613)
                                                                             @x0)
                                                                            @x1)
                                                                           @x6))))
                                                                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(234,4-234,21)
                                                                       (forall ((@x21 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x21 Prims.unit)
                                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(194,19-194,38); use=Pulse.Lib.Spec.AVLTree.fst(234,4-234,21)
                                                                           (BoxBool_proj_0
                                                                            (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                             uu___613
                                                                             @x0
                                                                             @x10
                                                                             (ApplyTT
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                                                 uu___613)
                                                                                @x0)
                                                                               @x1)
                                                                              @x7))))
                                                                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(235,4-235,10)
                                                                          (and
                                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(235,11-235,48); use=Pulse.Lib.Spec.AVLTree.fst(235,4-235,10)
                                                                           (or
                                                                            label_16
                                                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(235,11-235,48); use=Pulse.Lib.Spec.AVLTree.fst(235,4-235,10)
                                                                            (BoxBool_proj_0
                                                                             (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                              uu___613
                                                                              @x0
                                                                              @x14
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                                                  uu___613)
                                                                                 @x0)
                                                                                @x1)
                                                                               @x7))))
                                                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(235,4-235,10)
                                                                           (forall ((@x22 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x22
                                                                                Prims.unit)
                                                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(235,11-235,48); use=Pulse.Lib.Spec.AVLTree.fst(235,4-235,10)
                                                                               (BoxBool_proj_0
                                                                                (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                                 uu___613
                                                                                 @x0
                                                                                 @x14
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   (ApplyTT
                                                                                    (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                                                     uu___613)
                                                                                    @x0)
                                                                                   @x1)
                                                                                  @x7))))
                                                                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(235,4-235,10)
                                                                              (Valid
                                                                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(235,4-235,10)
                                                                               (ApplyTT @x3 @x22)))
                                                                             :qid @query.24))))
                                                                         :qid @query.23))))
                                                                     :qid @query.21))))
                                                                 :qid @query.20))))
                                                             :qid @query.18))))
                                                         :qid @query.17))))
                                                     :qid @query.16))))
                                                 :qid @query.15))))
                                             :qid @query.14)))
                                          :qid @query.13)))
                                       :qid @query.12))))
                                   :qid @query.11))))
                               :qid @query.10)))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_right_left_bst, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Spec.AVLTree.rotate_left_right (Universe Term Term) Term)
; Equation for Pulse.Lib.Spec.AVLTree.rotate_left_right
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.rotate_left_right; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(186,4-186,21); use=Pulse.Lib.Spec.AVLTree.fst(186,4-186,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.rotate_left_right @u0 @x1 @x2)
     (let ((@lb3 @x2))
      (ite
       (and
        (is-Pulse.Lib.Spec.AVLTree.Node @lb3)
        (is-Pulse.Lib.Spec.AVLTree.Node (Pulse.Lib.Spec.AVLTree.Node_@left @lb3))
        (is-Pulse.Lib.Spec.AVLTree.Node
         (Pulse.Lib.Spec.AVLTree.Node_@right (Pulse.Lib.Spec.AVLTree.Node_@left @lb3))))
       (FStar.Pervasives.Native.Some
        @u0
        (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)
        (Pulse.Lib.Spec.AVLTree.Node
         @u0
         @x1
         (Pulse.Lib.Spec.AVLTree.Node_@data
          (Pulse.Lib.Spec.AVLTree.Node_@right (Pulse.Lib.Spec.AVLTree.Node_@left @lb3)))
         (Pulse.Lib.Spec.AVLTree.Node
          @u0
          @x1
          (Pulse.Lib.Spec.AVLTree.Node_@data (Pulse.Lib.Spec.AVLTree.Node_@left @lb3))
          (Pulse.Lib.Spec.AVLTree.Node_@left (Pulse.Lib.Spec.AVLTree.Node_@left @lb3))
          (Pulse.Lib.Spec.AVLTree.Node_@left
           (Pulse.Lib.Spec.AVLTree.Node_@right (Pulse.Lib.Spec.AVLTree.Node_@left @lb3))))
         (Pulse.Lib.Spec.AVLTree.Node
          @u0
          @x1
          (Pulse.Lib.Spec.AVLTree.Node_@data @lb3)
          (Pulse.Lib.Spec.AVLTree.Node_@right
           (Pulse.Lib.Spec.AVLTree.Node_@right (Pulse.Lib.Spec.AVLTree.Node_@left @lb3)))
          (Pulse.Lib.Spec.AVLTree.Node_@right @lb3))))
       (FStar.Pervasives.Native.None @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))))
    :pattern ((Pulse.Lib.Spec.AVLTree.rotate_left_right @u0 @x1 @x2))
    :qid equation_Pulse.Lib.Spec.AVLTree.rotate_left_right))
  :named equation_Pulse.Lib.Spec.AVLTree.rotate_left_right))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.rotate_left_right; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(186,4-186,21); use=Pulse.Lib.Spec.AVLTree.fst(186,4-186,21)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
     (HasType
      (Pulse.Lib.Spec.AVLTree.rotate_left_right @u0 @x1 @x2)
      (FStar.Pervasives.Native.option @u0 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1))))
    :pattern ((Pulse.Lib.Spec.AVLTree.rotate_left_right @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.rotate_left_right))
  :named typing_Pulse.Lib.Spec.AVLTree.rotate_left_right))
(push) ;; push{1
; universe local constant
(declare-fun uu___613 () Universe)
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
(declare-fun Tm_refine_04b208a8522b0b96f968b600df78919b (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(239,20-239,63); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_04b208a8522b0b96f968b600df78919b @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_04b208a8522b0b96f968b600df78919b @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_04b208a8522b0b96f968b600df78919b))
  :named refinement_kinding_Tm_refine_04b208a8522b0b96f968b600df78919b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(239,20-239,63); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_04b208a8522b0b96f968b600df78919b @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(239,20-239,32); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
      (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.is_bst @u2 @x3 @x4 @x5))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(239,36-239,63); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_left_right @u2 @x3 @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_04b208a8522b0b96f968b600df78919b @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_04b208a8522b0b96f968b600df78919b))
  :named refinement_interpretation_Tm_refine_04b208a8522b0b96f968b600df78919b))
; haseq for Tm_refine_04b208a8522b0b96f968b600df78919b
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(239,20-239,63); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_04b208a8522b0b96f968b600df78919b @u0 @x1 @x2 @x3)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_04b208a8522b0b96f968b600df78919b @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_04b208a8522b0b96f968b600df78919b))
  :named haseqTm_refine_04b208a8522b0b96f968b600df78919b))
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_e65f9bcb66b7dea74aded5422504b313))
  :named @kick_partial_app_e65f9bcb66b7dea74aded5422504b313))



; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_2d6c050318e132c8ff9a7cd5803f5407))
  :named @kick_partial_app_2d6c050318e132c8ff9a7cd5803f5407))







; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.is_bst cmp r /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_left_right r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_left_right r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.is_bst cmp r /\ Some? (Pulse.Lib.Spec.AVLTree.rotate_left_right r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.rotate_left_right r).v ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.left && Node? r.left.right) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r ==
;           Pulse.Lib.Spec.AVLTree.Node b
;             (Pulse.Lib.Spec.AVLTree.Node b b (Pulse.Lib.Spec.AVLTree.Node b b b))
;             b ==>
;           Pulse.Lib.Spec.AVLTree.is_bst cmp
;             (Pulse.Lib.Spec.AVLTree.Node b b (Pulse.Lib.Spec.AVLTree.Node b b b)) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.is_bst cmp
;                 (Pulse.Lib.Spec.AVLTree.Node b b (Pulse.Lib.Spec.AVLTree.Node b b b)) ==>
;               Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.is_bst cmp (Pulse.Lib.Spec.AVLTree.Node b b b) ==>
;                   (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                       Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                       (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                           Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                           Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                           (forall (pure_result: Prims.unit).
;                               Pulse.Lib.Spec.AVLTree.is_bst cmp b ==>
;                               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                                 (Pulse.Lib.Spec.AVLTree.key_left cmp b) /\
;                               (forall (pure_result: Prims.unit).
;                                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b
;                                         b
;                                         b)
;                                     (Pulse.Lib.Spec.AVLTree.key_left cmp b) ==>
;                                   Pulse.Lib.Spec.AVLTree.forall_keys b
;                                     (Pulse.Lib.Spec.AVLTree.key_left cmp b) /\
;                                   (forall (pure_result: Prims.unit).
;                                       Pulse.Lib.Spec.AVLTree.forall_keys b
;                                         (Pulse.Lib.Spec.AVLTree.key_left cmp b) ==>
;                                       Pulse.Lib.Spec.AVLTree.is_bst cmp b /\
;                                       (forall (pure_result: Prims.unit).
;                                           Pulse.Lib.Spec.AVLTree.is_bst cmp b ==>
;                                           (forall (x: a).
;                                               Pulse.Lib.Spec.AVLTree.key_left cmp b x ==>
;                                               Pulse.Lib.Spec.AVLTree.key_left cmp b x) /\
;                                           Pulse.Lib.Spec.AVLTree.forall_keys b
;                                             (Pulse.Lib.Spec.AVLTree.key_left cmp b) /\
;                                           (forall (pure_result: Prims.unit).
;                                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                 (Pulse.Lib.Spec.AVLTree.key_left cmp b) ==>
;                                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                 (Pulse.Lib.Spec.AVLTree.key_left cmp b) /\
;                                               (forall (pure_result: Prims.unit).
;                                                   Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                     (Pulse.Lib.Spec.AVLTree.key_left cmp b) ==>
;                                                   (forall (x: a).
;                                                       Pulse.Lib.Spec.AVLTree.key_right cmp b x ==>
;                                                       Pulse.Lib.Spec.AVLTree.key_right cmp b x) /\
;                                                   Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                     (Pulse.Lib.Spec.AVLTree.key_right cmp b) /\
;                                                   (forall (pure_result: Prims.unit).
;                                                       Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                         (Pulse.Lib.Spec.AVLTree.key_right cmp b) ==>
;                                                       Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                         (Pulse.Lib.Spec.AVLTree.key_right cmp b) /\
;                                                       (forall (pure_result: Prims.unit).
;                                                           Pulse.Lib.Spec.AVLTree.forall_keys b
;                                                             (Pulse.Lib.Spec.AVLTree.key_right cmp b) ==>
;                                                           p pure_result))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_left_right_bst’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___613))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___613 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
       (forall ((@x3 Term))
        (! (implies
          (HasType @x3 (Tm_refine_04b208a8522b0b96f968b600df78919b uu___613 @x0 @x1 @x2))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(239,94-239,115)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___613
             (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left_right uu___613 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType @x3 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(239,20-239,32); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
           (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.is_bst uu___613 @x0 @x1 @x2))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(239,36-239,63); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___613
             (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left_right uu___613 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
           (forall ((@x4 Term))
            (! (implies
              (and
               (or label_2 (HasType @x4 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(239,74-239,116); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(239,74-239,116); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.is_bst
                  uu___613
                  @x0
                  @x1
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___613
                   (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_left_right uu___613 @x0 @x2))))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
               (ApplyTT @x3 @x4)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
                (ApplyTT @x3 @x4)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(238,49-241,16); use=Pulse.Lib.Spec.AVLTree.fst(240,10-241,16)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(238,49-241,16); use=Pulse.Lib.Spec.AVLTree.fst(240,10-241,16)
             (and
              (BoxBool_proj_0
               (Prims.op_AmpAmp
                (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___613 @x0 @x2)
                (Pulse.Lib.Spec.AVLTree.uu___is_Node
                 uu___613
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left uu___613 @x0 @x2))))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___613
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right
                 uu___613
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left uu___613 @x0 @x2))))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
           (forall ((@x4 Term))
            (! (implies
              (HasType @x4 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
              (forall ((@x5 Term))
               (! (implies
                 (HasType @x5 @x0)
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
                 (forall ((@x6 Term))
                  (! (implies
                    (HasType @x6 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
                    (forall ((@x7 Term))
                     (! (implies
                       (HasType @x7 @x0)
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
                       (forall ((@x8 Term))
                        (! (implies
                          (HasType @x8 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
                          (forall ((@x9 Term))
                           (! (implies
                             (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
                             (forall ((@x10 Term))
                              (! (implies
                                (and
                                 (HasType @x10 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(238,49-241,40); use=Pulse.Lib.Spec.AVLTree.fst(240,10-241,40)
                                 (=
                                  @x2
                                  (Pulse.Lib.Spec.AVLTree.Node
                                   uu___613
                                   @x0
                                   @x4
                                   (Pulse.Lib.Spec.AVLTree.Node
                                    uu___613
                                    @x0
                                    @x5
                                    @x6
                                    (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x7 @x8 @x9))
                                   @x10)))
                                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(243,4-243,10)
                                (and
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(243,11-243,50); use=Pulse.Lib.Spec.AVLTree.fst(243,4-243,10)
                                 (or
                                  label_5
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(243,11-243,50); use=Pulse.Lib.Spec.AVLTree.fst(243,4-243,10)
                                  (BoxBool_proj_0
                                   (Pulse.Lib.Spec.AVLTree.is_bst
                                    uu___613
                                    @x0
                                    @x1
                                    (Pulse.Lib.Spec.AVLTree.Node
                                     uu___613
                                     @x0
                                     @x5
                                     @x6
                                     (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x7 @x8 @x9)))))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(243,4-243,10)
                                 (forall ((@x11 Term))
                                  (! (implies
                                    (and
                                     (HasType @x11 Prims.unit)
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(243,11-243,50); use=Pulse.Lib.Spec.AVLTree.fst(243,4-243,10)
                                     (BoxBool_proj_0
                                      (Pulse.Lib.Spec.AVLTree.is_bst
                                       uu___613
                                       @x0
                                       @x1
                                       (Pulse.Lib.Spec.AVLTree.Node
                                        uu___613
                                        @x0
                                        @x5
                                        @x6
                                        (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x7 @x8 @x9)))))
                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(244,4-244,10)
                                    (and
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(244,11-244,38); use=Pulse.Lib.Spec.AVLTree.fst(244,4-244,10)
                                     (or
                                      label_6
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(244,11-244,38); use=Pulse.Lib.Spec.AVLTree.fst(244,4-244,10)
                                      (BoxBool_proj_0
                                       (Pulse.Lib.Spec.AVLTree.is_bst
                                        uu___613
                                        @x0
                                        @x1
                                        (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x7 @x8 @x9))))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(244,4-244,10)
                                     (forall ((@x12 Term))
                                      (! (implies
                                        (and
                                         (HasType @x12 Prims.unit)
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(244,11-244,38); use=Pulse.Lib.Spec.AVLTree.fst(244,4-244,10)
                                         (BoxBool_proj_0
                                          (Pulse.Lib.Spec.AVLTree.is_bst
                                           uu___613
                                           @x0
                                           @x1
                                           (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x7 @x8 @x9))))
                                        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
                                        (forall ((@x13 Term))
                                         (! (implies
                                           (and
                                            (HasType @x13 (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(245,8-245,27); use=Pulse.Lib.Spec.AVLTree.fst(245,8-245,27)
                                            (=
                                             (Pulse.Lib.Spec.AVLTree.Node uu___613 @x0 @x5 @x6 @x8)
                                             @x13))
                                           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(240,4-258,48)
                                           (forall ((@x14 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x14
                                                (Pulse.Lib.Spec.AVLTree.tree uu___613 @x0))
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(246,8-246,28); use=Pulse.Lib.Spec.AVLTree.fst(246,8-246,28)
                                               (=
                                                (Pulse.Lib.Spec.AVLTree.Node
                                                 uu___613
                                                 @x0
                                                 @x4
                                                 @x9
                                                 @x10)
                                                @x14))
                                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(248,4-248,10)
                                              (and
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(248,11-248,28); use=Pulse.Lib.Spec.AVLTree.fst(248,4-248,10)
                                               (or
                                                label_7
                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(248,11-248,28); use=Pulse.Lib.Spec.AVLTree.fst(248,4-248,10)
                                                (BoxBool_proj_0
                                                 (Pulse.Lib.Spec.AVLTree.is_bst
                                                  uu___613
                                                  @x0
                                                  @x1
                                                  @x13)))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(248,4-248,10)
                                               (forall ((@x15 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x15 Prims.unit)
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(248,11-248,28); use=Pulse.Lib.Spec.AVLTree.fst(248,4-248,10)
                                                   (BoxBool_proj_0
                                                    (Pulse.Lib.Spec.AVLTree.is_bst
                                                     uu___613
                                                     @x0
                                                     @x1
                                                     @x13)))
                                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(250,4-250,10)
                                                  (and
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(250,11-250,56); use=Pulse.Lib.Spec.AVLTree.fst(250,4-250,10)
                                                   (or
                                                    label_8
                                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(250,11-250,56); use=Pulse.Lib.Spec.AVLTree.fst(250,4-250,10)
                                                    (BoxBool_proj_0
                                                     (Pulse.Lib.Spec.AVLTree.forall_keys
                                                      uu___613
                                                      @x0
                                                      (Pulse.Lib.Spec.AVLTree.Node
                                                       uu___613
                                                       @x0
                                                       @x7
                                                       @x8
                                                       @x9)
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                          uu___613)
                                                         @x0)
                                                        @x1)
                                                       @x4))))
                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(250,4-250,10)
                                                   (forall ((@x16 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x16 Prims.unit)
                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(250,11-250,56); use=Pulse.Lib.Spec.AVLTree.fst(250,4-250,10)
                                                       (BoxBool_proj_0
                                                        (Pulse.Lib.Spec.AVLTree.forall_keys
                                                         uu___613
                                                         @x0
                                                         (Pulse.Lib.Spec.AVLTree.Node
                                                          uu___613
                                                          @x0
                                                          @x7
                                                          @x8
                                                          @x9)
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                             uu___613)
                                                            @x0)
                                                           @x1)
                                                          @x4))))
                                                      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(251,4-251,10)
                                                      (and
                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(251,11-251,44); use=Pulse.Lib.Spec.AVLTree.fst(251,4-251,10)
                                                       (or
                                                        label_9
                                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(251,11-251,44); use=Pulse.Lib.Spec.AVLTree.fst(251,4-251,10)
                                                        (BoxBool_proj_0
                                                         (Pulse.Lib.Spec.AVLTree.forall_keys
                                                          uu___613
                                                          @x0
                                                          @x8
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (ApplyTT
                                                             (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                              uu___613)
                                                             @x0)
                                                            @x1)
                                                           @x4))))
                                                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(251,4-251,10)
                                                       (forall ((@x17 Term))
                                                        (! (implies
                                                          (and
                                                           (HasType @x17 Prims.unit)
                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(251,11-251,44); use=Pulse.Lib.Spec.AVLTree.fst(251,4-251,10)
                                                           (BoxBool_proj_0
                                                            (Pulse.Lib.Spec.AVLTree.forall_keys
                                                             uu___613
                                                             @x0
                                                             @x8
                                                             (ApplyTT
                                                              (ApplyTT
                                                               (ApplyTT
                                                                (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                                 uu___613)
                                                                @x0)
                                                               @x1)
                                                              @x4))))
                                                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(252,4-252,10)
                                                          (and
                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(252,11-252,29); use=Pulse.Lib.Spec.AVLTree.fst(252,4-252,10)
                                                           (or
                                                            label_10
                                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(252,11-252,29); use=Pulse.Lib.Spec.AVLTree.fst(252,4-252,10)
                                                            (BoxBool_proj_0
                                                             (Pulse.Lib.Spec.AVLTree.is_bst
                                                              uu___613
                                                              @x0
                                                              @x1
                                                              @x14)))
                                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(252,4-252,10)
                                                           (forall ((@x18 Term))
                                                            (! (implies
                                                              (and
                                                               (HasType @x18 Prims.unit)
                                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(252,11-252,29); use=Pulse.Lib.Spec.AVLTree.fst(252,4-252,10)
                                                               (BoxBool_proj_0
                                                                (Pulse.Lib.Spec.AVLTree.is_bst
                                                                 uu___613
                                                                 @x0
                                                                 @x1
                                                                 @x14)))
                                                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(254,4-254,21)
                                                              (and
                                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(193,20-193,51); use=Pulse.Lib.Spec.AVLTree.fst(254,4-254,21)
                                                               (forall ((@x19 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x19 @x0)
                                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(193,31-193,38); use=Pulse.Lib.Spec.AVLTree.fst(254,4-254,21)
                                                                   (BoxBool_proj_0
                                                                    (Pulse.Lib.Spec.AVLTree.key_left
                                                                     uu___613
                                                                     @x0
                                                                     @x1
                                                                     @x5
                                                                     @x19)))
                                                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(254,4-254,21)
                                                                  (or
                                                                   label_11
                                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(254,4-254,21)
                                                                   (BoxBool_proj_0
                                                                    (Pulse.Lib.Spec.AVLTree.key_left
                                                                     uu___613
                                                                     @x0
                                                                     @x1
                                                                     @x7
                                                                     @x19))))
                                                                 :qid @query.19))
                                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(254,4-254,21)
                                                               (or
                                                                label_12
                                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(254,4-254,21)
                                                                (BoxBool_proj_0
                                                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                  uu___613
                                                                  @x0
                                                                  @x6
                                                                  (ApplyTT
                                                                   (ApplyTT
                                                                    (ApplyTT
                                                                     (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                                      uu___613)
                                                                     @x0)
                                                                    @x1)
                                                                   @x5))))
                                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(254,4-254,21)
                                                               (forall ((@x19 Term))
                                                                (! (implies
                                                                  (and
                                                                   (HasType @x19 Prims.unit)
                                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(194,19-194,38); use=Pulse.Lib.Spec.AVLTree.fst(254,4-254,21)
                                                                   (BoxBool_proj_0
                                                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                     uu___613
                                                                     @x0
                                                                     @x6
                                                                     (ApplyTT
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                                         uu___613)
                                                                        @x0)
                                                                       @x1)
                                                                      @x7))))
                                                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(255,4-255,10)
                                                                  (and
                                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(255,11-255,46); use=Pulse.Lib.Spec.AVLTree.fst(255,4-255,10)
                                                                   (or
                                                                    label_13
                                                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(255,11-255,46); use=Pulse.Lib.Spec.AVLTree.fst(255,4-255,10)
                                                                    (BoxBool_proj_0
                                                                     (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                      uu___613
                                                                      @x0
                                                                      @x13
                                                                      (ApplyTT
                                                                       (ApplyTT
                                                                        (ApplyTT
                                                                         (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                                          uu___613)
                                                                         @x0)
                                                                        @x1)
                                                                       @x7))))
                                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(255,4-255,10)
                                                                   (forall ((@x20 Term))
                                                                    (! (implies
                                                                      (and
                                                                       (HasType @x20 Prims.unit)
                                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(255,11-255,46); use=Pulse.Lib.Spec.AVLTree.fst(255,4-255,10)
                                                                       (BoxBool_proj_0
                                                                        (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                         uu___613
                                                                         @x0
                                                                         @x13
                                                                         (ApplyTT
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                                             uu___613)
                                                                            @x0)
                                                                           @x1)
                                                                          @x7))))
                                                                      ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(257,4-257,21)
                                                                      (and
                                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(193,20-193,51); use=Pulse.Lib.Spec.AVLTree.fst(257,4-257,21)
                                                                       (forall ((@x21 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x21 @x0)
                                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(193,31-193,38); use=Pulse.Lib.Spec.AVLTree.fst(257,4-257,21)
                                                                           (BoxBool_proj_0
                                                                            (Pulse.Lib.Spec.AVLTree.key_right
                                                                             uu___613
                                                                             @x0
                                                                             @x1
                                                                             @x4
                                                                             @x21)))
                                                                          ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(257,4-257,21)
                                                                          (or
                                                                           label_14
                                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(193,43-193,50); use=Pulse.Lib.Spec.AVLTree.fst(257,4-257,21)
                                                                           (BoxBool_proj_0
                                                                            (Pulse.Lib.Spec.AVLTree.key_right
                                                                             uu___613
                                                                             @x0
                                                                             @x1
                                                                             @x7
                                                                             @x21))))
                                                                         :qid @query.22))
                                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(257,4-257,21)
                                                                       (or
                                                                        label_15
                                                                        ;; def=Pulse.Lib.Spec.AVLTree.fst(193,55-193,74); use=Pulse.Lib.Spec.AVLTree.fst(257,4-257,21)
                                                                        (BoxBool_proj_0
                                                                         (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                          uu___613
                                                                          @x0
                                                                          @x10
                                                                          (ApplyTT
                                                                           (ApplyTT
                                                                            (ApplyTT
                                                                             (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                                              uu___613)
                                                                             @x0)
                                                                            @x1)
                                                                           @x4))))
                                                                       ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(257,4-257,21)
                                                                       (forall ((@x21 Term))
                                                                        (! (implies
                                                                          (and
                                                                           (HasType @x21 Prims.unit)
                                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(194,19-194,38); use=Pulse.Lib.Spec.AVLTree.fst(257,4-257,21)
                                                                           (BoxBool_proj_0
                                                                            (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                             uu___613
                                                                             @x0
                                                                             @x10
                                                                             (ApplyTT
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                                                 uu___613)
                                                                                @x0)
                                                                               @x1)
                                                                              @x7))))
                                                                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(258,4-258,10)
                                                                          (and
                                                                           ;; def=Pulse.Lib.Spec.AVLTree.fst(258,11-258,48); use=Pulse.Lib.Spec.AVLTree.fst(258,4-258,10)
                                                                           (or
                                                                            label_16
                                                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(258,11-258,48); use=Pulse.Lib.Spec.AVLTree.fst(258,4-258,10)
                                                                            (BoxBool_proj_0
                                                                             (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                              uu___613
                                                                              @x0
                                                                              @x14
                                                                              (ApplyTT
                                                                               (ApplyTT
                                                                                (ApplyTT
                                                                                 (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                                                  uu___613)
                                                                                 @x0)
                                                                                @x1)
                                                                               @x7))))
                                                                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(258,4-258,10)
                                                                           (forall ((@x22 Term))
                                                                            (! (implies
                                                                              (and
                                                                               (HasType
                                                                                @x22
                                                                                Prims.unit)
                                                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(258,11-258,48); use=Pulse.Lib.Spec.AVLTree.fst(258,4-258,10)
                                                                               (BoxBool_proj_0
                                                                                (Pulse.Lib.Spec.AVLTree.forall_keys
                                                                                 uu___613
                                                                                 @x0
                                                                                 @x14
                                                                                 (ApplyTT
                                                                                  (ApplyTT
                                                                                   (ApplyTT
                                                                                    (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                                                     uu___613)
                                                                                    @x0)
                                                                                   @x1)
                                                                                  @x7))))
                                                                              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(258,4-258,10)
                                                                              (Valid
                                                                               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(258,4-258,10)
                                                                               (ApplyTT @x3 @x22)))
                                                                             :qid @query.24))))
                                                                         :qid @query.23))))
                                                                     :qid @query.21))))
                                                                 :qid @query.20))))
                                                             :qid @query.18))))
                                                         :qid @query.17))))
                                                     :qid @query.16))))
                                                 :qid @query.15))))
                                             :qid @query.14)))
                                          :qid @query.13)))
                                       :qid @query.12))))
                                   :qid @query.11))))
                               :qid @query.10)))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_left_right_bst, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___260 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_b29e7f3cdc73b726740c0897fd8c146e))
  :named @kick_partial_app_b29e7f3cdc73b726740c0897fd8c146e))
(declare-fun Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(263,20-263,78); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc))
  :named refinement_kinding_Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(263,20-263,78); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(263,20-263,53); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
      (BoxBool_proj_0
       (Pulse.Lib.Spec.AVLTree.forall_keys
        @u2
        @x3
        @x4
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u2) @x3) @x5) @x6)))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(263,57-263,78); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_left @u2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc))
  :named refinement_interpretation_Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc))
; haseq for Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(263,20-263,78); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_3a24977ac3a872d7b2a46f7e465ff7bc))
  :named haseqTm_refine_3a24977ac3a872d7b2a46f7e465ff7bc))






; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a) (root: a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_left r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_left r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;       Some? (Pulse.Lib.Spec.AVLTree.rotate_left r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.rotate_left r).v
;             (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.right) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r == Pulse.Lib.Spec.AVLTree.Node b b (Pulse.Lib.Spec.AVLTree.Node b b b) ==>
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;             (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                     (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;                   p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_left_key_left’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___260))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___260 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_3a24977ac3a872d7b2a46f7e465ff7bc uu___260 @x0 @x2 @x1 @x3))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(264,41-264,56)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___260
             (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left uu___260 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(263,20-263,53); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
           (BoxBool_proj_0
            (Pulse.Lib.Spec.AVLTree.forall_keys
             uu___260
             @x0
             @x2
             (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0) @x1) @x3)))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(263,57-263,78); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___260
             (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left uu___260 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(264,20-264,77); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(264,20-264,77); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.forall_keys
                  uu___260
                  @x0
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___260
                   (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_left uu___260 @x0 @x2))
                  (ApplyTT
                   (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0) @x1)
                   @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(262,48-266,8); use=Pulse.Lib.Spec.AVLTree.fst(265,10-266,8)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(262,48-266,8); use=Pulse.Lib.Spec.AVLTree.fst(265,10-266,8)
             (and
              (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___260 @x0 @x2))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___260
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right uu___260 @x0 @x2)))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(265,4-268,61)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(262,48-266,28); use=Pulse.Lib.Spec.AVLTree.fst(265,10-266,28)
                           (=
                            @x2
                            (Pulse.Lib.Spec.AVLTree.Node
                             uu___260
                             @x0
                             @x5
                             @x6
                             (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x7 @x8 @x9))))
                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(267,6-267,12)
                          (and
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(267,13-267,61); use=Pulse.Lib.Spec.AVLTree.fst(267,6-267,12)
                           (or
                            label_5
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(267,13-267,61); use=Pulse.Lib.Spec.AVLTree.fst(267,6-267,12)
                            (BoxBool_proj_0
                             (Pulse.Lib.Spec.AVLTree.forall_keys
                              uu___260
                              @x0
                              (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x7 @x8 @x9)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0)
                                @x1)
                               @x3))))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(267,6-267,12)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Prims.unit)
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(267,13-267,61); use=Pulse.Lib.Spec.AVLTree.fst(267,6-267,12)
                               (BoxBool_proj_0
                                (Pulse.Lib.Spec.AVLTree.forall_keys
                                 uu___260
                                 @x0
                                 (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x7 @x8 @x9)
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0)
                                   @x1)
                                  @x3))))
                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(268,6-268,12)
                              (and
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(268,13-268,61); use=Pulse.Lib.Spec.AVLTree.fst(268,6-268,12)
                               (or
                                label_6
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(268,13-268,61); use=Pulse.Lib.Spec.AVLTree.fst(268,6-268,12)
                                (BoxBool_proj_0
                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                  uu___260
                                  @x0
                                  (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x5 @x6 @x8)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0)
                                    @x1)
                                   @x3))))
                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(268,6-268,12)
                               (forall ((@x11 Term))
                                (! (implies
                                  (and
                                   (HasType @x11 Prims.unit)
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(268,13-268,61); use=Pulse.Lib.Spec.AVLTree.fst(268,6-268,12)
                                   (BoxBool_proj_0
                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                     uu___260
                                     @x0
                                     (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x5 @x6 @x8)
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0)
                                       @x1)
                                      @x3))))
                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(268,6-268,12)
                                  (Valid
                                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(268,6-268,12)
                                   (ApplyTT @x4 @x11)))
                                 :qid @query.10))))
                             :qid @query.9))))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_left_key_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___260 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_f5c1305ca98b8e6d7eef49f285dfa6ac))
  :named @kick_partial_app_f5c1305ca98b8e6d7eef49f285dfa6ac))
(declare-fun Tm_refine_c4455af38a9b5336ef833f9b52054f8d (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(271,20-271,79); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c4455af38a9b5336ef833f9b52054f8d @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c4455af38a9b5336ef833f9b52054f8d @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c4455af38a9b5336ef833f9b52054f8d))
  :named refinement_kinding_Tm_refine_c4455af38a9b5336ef833f9b52054f8d))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(271,20-271,79); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c4455af38a9b5336ef833f9b52054f8d @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(271,20-271,54); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
      (BoxBool_proj_0
       (Pulse.Lib.Spec.AVLTree.forall_keys
        @u2
        @x3
        @x4
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u2) @x3) @x5) @x6)))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(271,58-271,79); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_left @u2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c4455af38a9b5336ef833f9b52054f8d @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c4455af38a9b5336ef833f9b52054f8d))
  :named refinement_interpretation_Tm_refine_c4455af38a9b5336ef833f9b52054f8d))
; haseq for Tm_refine_c4455af38a9b5336ef833f9b52054f8d
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(271,20-271,79); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c4455af38a9b5336ef833f9b52054f8d @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c4455af38a9b5336ef833f9b52054f8d @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c4455af38a9b5336ef833f9b52054f8d))
  :named haseqTm_refine_c4455af38a9b5336ef833f9b52054f8d))






; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a) (root: a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_left r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_left r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;       Some? (Pulse.Lib.Spec.AVLTree.rotate_left r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.rotate_left r).v
;             (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.right) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r == Pulse.Lib.Spec.AVLTree.Node b b (Pulse.Lib.Spec.AVLTree.Node b b b) ==>
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;             (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                     (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;                   p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_left_key_right’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___260))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___260 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_c4455af38a9b5336ef833f9b52054f8d uu___260 @x0 @x2 @x1 @x3))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(272,41-272,56)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___260
             (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left uu___260 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(271,20-271,54); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
           (BoxBool_proj_0
            (Pulse.Lib.Spec.AVLTree.forall_keys
             uu___260
             @x0
             @x2
             (ApplyTT
              (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0) @x1)
              @x3)))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(271,58-271,79); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___260
             (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left uu___260 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(272,20-272,78); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(272,20-272,78); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.forall_keys
                  uu___260
                  @x0
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___260
                   (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_left uu___260 @x0 @x2))
                  (ApplyTT
                   (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0) @x1)
                   @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(270,49-274,8); use=Pulse.Lib.Spec.AVLTree.fst(273,10-274,8)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(270,49-274,8); use=Pulse.Lib.Spec.AVLTree.fst(273,10-274,8)
             (and
              (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___260 @x0 @x2))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___260
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right uu___260 @x0 @x2)))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(273,4-276,62)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(270,49-274,28); use=Pulse.Lib.Spec.AVLTree.fst(273,10-274,28)
                           (=
                            @x2
                            (Pulse.Lib.Spec.AVLTree.Node
                             uu___260
                             @x0
                             @x5
                             @x6
                             (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x7 @x8 @x9))))
                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(275,6-275,12)
                          (and
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(275,13-275,62); use=Pulse.Lib.Spec.AVLTree.fst(275,6-275,12)
                           (or
                            label_5
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(275,13-275,62); use=Pulse.Lib.Spec.AVLTree.fst(275,6-275,12)
                            (BoxBool_proj_0
                             (Pulse.Lib.Spec.AVLTree.forall_keys
                              uu___260
                              @x0
                              (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x7 @x8 @x9)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0)
                                @x1)
                               @x3))))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(275,6-275,12)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Prims.unit)
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(275,13-275,62); use=Pulse.Lib.Spec.AVLTree.fst(275,6-275,12)
                               (BoxBool_proj_0
                                (Pulse.Lib.Spec.AVLTree.forall_keys
                                 uu___260
                                 @x0
                                 (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x7 @x8 @x9)
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0)
                                   @x1)
                                  @x3))))
                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(276,6-276,12)
                              (and
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(276,13-276,62); use=Pulse.Lib.Spec.AVLTree.fst(276,6-276,12)
                               (or
                                label_6
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(276,13-276,62); use=Pulse.Lib.Spec.AVLTree.fst(276,6-276,12)
                                (BoxBool_proj_0
                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                  uu___260
                                  @x0
                                  (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x5 @x6 @x8)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0)
                                    @x1)
                                   @x3))))
                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(276,6-276,12)
                               (forall ((@x11 Term))
                                (! (implies
                                  (and
                                   (HasType @x11 Prims.unit)
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(276,13-276,62); use=Pulse.Lib.Spec.AVLTree.fst(276,6-276,12)
                                   (BoxBool_proj_0
                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                     uu___260
                                     @x0
                                     (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x5 @x6 @x8)
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0)
                                       @x1)
                                      @x3))))
                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(276,6-276,12)
                                  (Valid
                                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(276,6-276,12)
                                   (ApplyTT @x4 @x11)))
                                 :qid @query.10))))
                             :qid @query.9))))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_left_key_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___260 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_b29e7f3cdc73b726740c0897fd8c146e))
  :named @kick_partial_app_b29e7f3cdc73b726740c0897fd8c146e))
(declare-fun Tm_refine_7dfe1c105b9b23d775c1c353e88030ff (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(279,20-279,79); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_7dfe1c105b9b23d775c1c353e88030ff @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_7dfe1c105b9b23d775c1c353e88030ff @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_7dfe1c105b9b23d775c1c353e88030ff))
  :named refinement_kinding_Tm_refine_7dfe1c105b9b23d775c1c353e88030ff))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(279,20-279,79); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_7dfe1c105b9b23d775c1c353e88030ff @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(279,20-279,53); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
      (BoxBool_proj_0
       (Pulse.Lib.Spec.AVLTree.forall_keys
        @u2
        @x3
        @x4
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u2) @x3) @x5) @x6)))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(279,57-279,79); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_right @u2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_7dfe1c105b9b23d775c1c353e88030ff @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_7dfe1c105b9b23d775c1c353e88030ff))
  :named refinement_interpretation_Tm_refine_7dfe1c105b9b23d775c1c353e88030ff))
; haseq for Tm_refine_7dfe1c105b9b23d775c1c353e88030ff
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(279,20-279,79); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_7dfe1c105b9b23d775c1c353e88030ff @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_7dfe1c105b9b23d775c1c353e88030ff @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_7dfe1c105b9b23d775c1c353e88030ff))
  :named haseqTm_refine_7dfe1c105b9b23d775c1c353e88030ff))






; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a) (root: a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_right r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_right r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;       Some? (Pulse.Lib.Spec.AVLTree.rotate_right r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.rotate_right r).v
;             (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.left) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r == Pulse.Lib.Spec.AVLTree.Node b (Pulse.Lib.Spec.AVLTree.Node b b b) b ==>
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;             (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                     (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;                   p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_right_key_left’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___260))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___260 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_7dfe1c105b9b23d775c1c353e88030ff uu___260 @x0 @x2 @x1 @x3))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(280,41-280,57)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___260
             (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right uu___260 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(279,20-279,53); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
           (BoxBool_proj_0
            (Pulse.Lib.Spec.AVLTree.forall_keys
             uu___260
             @x0
             @x2
             (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0) @x1) @x3)))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(279,57-279,79); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___260
             (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right uu___260 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(280,20-280,78); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(280,20-280,78); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.forall_keys
                  uu___260
                  @x0
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___260
                   (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_right uu___260 @x0 @x2))
                  (ApplyTT
                   (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0) @x1)
                   @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(278,49-282,8); use=Pulse.Lib.Spec.AVLTree.fst(281,10-282,8)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(278,49-282,8); use=Pulse.Lib.Spec.AVLTree.fst(281,10-282,8)
             (and
              (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___260 @x0 @x2))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___260
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left uu___260 @x0 @x2)))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 @x0)
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(281,4-284,61)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(278,49-282,28); use=Pulse.Lib.Spec.AVLTree.fst(281,10-282,28)
                           (=
                            @x2
                            (Pulse.Lib.Spec.AVLTree.Node
                             uu___260
                             @x0
                             @x5
                             (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x6 @x7 @x8)
                             @x9)))
                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(283,6-283,12)
                          (and
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(283,13-283,61); use=Pulse.Lib.Spec.AVLTree.fst(283,6-283,12)
                           (or
                            label_5
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(283,13-283,61); use=Pulse.Lib.Spec.AVLTree.fst(283,6-283,12)
                            (BoxBool_proj_0
                             (Pulse.Lib.Spec.AVLTree.forall_keys
                              uu___260
                              @x0
                              (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x6 @x7 @x8)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0)
                                @x1)
                               @x3))))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(283,6-283,12)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Prims.unit)
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(283,13-283,61); use=Pulse.Lib.Spec.AVLTree.fst(283,6-283,12)
                               (BoxBool_proj_0
                                (Pulse.Lib.Spec.AVLTree.forall_keys
                                 uu___260
                                 @x0
                                 (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x6 @x7 @x8)
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0)
                                   @x1)
                                  @x3))))
                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(284,6-284,12)
                              (and
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(284,13-284,61); use=Pulse.Lib.Spec.AVLTree.fst(284,6-284,12)
                               (or
                                label_6
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(284,13-284,61); use=Pulse.Lib.Spec.AVLTree.fst(284,6-284,12)
                                (BoxBool_proj_0
                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                  uu___260
                                  @x0
                                  (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x5 @x8 @x9)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0)
                                    @x1)
                                   @x3))))
                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(284,6-284,12)
                               (forall ((@x11 Term))
                                (! (implies
                                  (and
                                   (HasType @x11 Prims.unit)
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(284,13-284,61); use=Pulse.Lib.Spec.AVLTree.fst(284,6-284,12)
                                   (BoxBool_proj_0
                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                     uu___260
                                     @x0
                                     (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x5 @x8 @x9)
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___260) @x0)
                                       @x1)
                                      @x3))))
                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(284,6-284,12)
                                  (Valid
                                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(284,6-284,12)
                                   (ApplyTT @x4 @x11)))
                                 :qid @query.10))))
                             :qid @query.9))))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_right_key_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___260 () Universe)
(declare-fun label_6 () Bool)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_f5c1305ca98b8e6d7eef49f285dfa6ac))
  :named @kick_partial_app_f5c1305ca98b8e6d7eef49f285dfa6ac))
(declare-fun Tm_refine_9a2cc64f0984a493623f8e92aa82b248 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(287,20-287,80); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_9a2cc64f0984a493623f8e92aa82b248 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9a2cc64f0984a493623f8e92aa82b248 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9a2cc64f0984a493623f8e92aa82b248))
  :named refinement_kinding_Tm_refine_9a2cc64f0984a493623f8e92aa82b248))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(287,20-287,80); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9a2cc64f0984a493623f8e92aa82b248 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(287,20-287,54); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
      (BoxBool_proj_0
       (Pulse.Lib.Spec.AVLTree.forall_keys
        @u2
        @x3
        @x4
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u2) @x3) @x5) @x6)))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(287,58-287,80); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_right @u2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_9a2cc64f0984a493623f8e92aa82b248 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_9a2cc64f0984a493623f8e92aa82b248))
  :named refinement_interpretation_Tm_refine_9a2cc64f0984a493623f8e92aa82b248))
; haseq for Tm_refine_9a2cc64f0984a493623f8e92aa82b248
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(287,20-287,80); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9a2cc64f0984a493623f8e92aa82b248 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9a2cc64f0984a493623f8e92aa82b248 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_9a2cc64f0984a493623f8e92aa82b248))
  :named haseqTm_refine_9a2cc64f0984a493623f8e92aa82b248))






; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a) (root: a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_right r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_right r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;       Some? (Pulse.Lib.Spec.AVLTree.rotate_right r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.rotate_right r).v
;             (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.left) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r == Pulse.Lib.Spec.AVLTree.Node b (Pulse.Lib.Spec.AVLTree.Node b b b) b ==>
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;             (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                     (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;                   p pure_result))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_right_key_right’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___260))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___260 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_9a2cc64f0984a493623f8e92aa82b248 uu___260 @x0 @x2 @x1 @x3))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(288,41-288,57)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___260
             (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right uu___260 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(287,20-287,54); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
           (BoxBool_proj_0
            (Pulse.Lib.Spec.AVLTree.forall_keys
             uu___260
             @x0
             @x2
             (ApplyTT
              (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0) @x1)
              @x3)))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(287,58-287,80); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___260
             (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right uu___260 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(288,20-288,79); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(288,20-288,79); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.forall_keys
                  uu___260
                  @x0
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___260
                   (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_right uu___260 @x0 @x2))
                  (ApplyTT
                   (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0) @x1)
                   @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(286,50-290,8); use=Pulse.Lib.Spec.AVLTree.fst(289,10-290,8)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(286,50-290,8); use=Pulse.Lib.Spec.AVLTree.fst(289,10-290,8)
             (and
              (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___260 @x0 @x2))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___260
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left uu___260 @x0 @x2)))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 @x0)
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(289,4-292,62)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___260 @x0))
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(286,50-290,28); use=Pulse.Lib.Spec.AVLTree.fst(289,10-290,28)
                           (=
                            @x2
                            (Pulse.Lib.Spec.AVLTree.Node
                             uu___260
                             @x0
                             @x5
                             (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x6 @x7 @x8)
                             @x9)))
                          ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(291,6-291,12)
                          (and
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(291,13-291,62); use=Pulse.Lib.Spec.AVLTree.fst(291,6-291,12)
                           (or
                            label_5
                            ;; def=Pulse.Lib.Spec.AVLTree.fst(291,13-291,62); use=Pulse.Lib.Spec.AVLTree.fst(291,6-291,12)
                            (BoxBool_proj_0
                             (Pulse.Lib.Spec.AVLTree.forall_keys
                              uu___260
                              @x0
                              (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x6 @x7 @x8)
                              (ApplyTT
                               (ApplyTT
                                (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0)
                                @x1)
                               @x3))))
                           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(291,6-291,12)
                           (forall ((@x10 Term))
                            (! (implies
                              (and
                               (HasType @x10 Prims.unit)
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(291,13-291,62); use=Pulse.Lib.Spec.AVLTree.fst(291,6-291,12)
                               (BoxBool_proj_0
                                (Pulse.Lib.Spec.AVLTree.forall_keys
                                 uu___260
                                 @x0
                                 (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x6 @x7 @x8)
                                 (ApplyTT
                                  (ApplyTT
                                   (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0)
                                   @x1)
                                  @x3))))
                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(292,6-292,12)
                              (and
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(292,13-292,62); use=Pulse.Lib.Spec.AVLTree.fst(292,6-292,12)
                               (or
                                label_6
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(292,13-292,62); use=Pulse.Lib.Spec.AVLTree.fst(292,6-292,12)
                                (BoxBool_proj_0
                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                  uu___260
                                  @x0
                                  (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x5 @x8 @x9)
                                  (ApplyTT
                                   (ApplyTT
                                    (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0)
                                    @x1)
                                   @x3))))
                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(292,6-292,12)
                               (forall ((@x11 Term))
                                (! (implies
                                  (and
                                   (HasType @x11 Prims.unit)
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(292,13-292,62); use=Pulse.Lib.Spec.AVLTree.fst(292,6-292,12)
                                   (BoxBool_proj_0
                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                     uu___260
                                     @x0
                                     (Pulse.Lib.Spec.AVLTree.Node uu___260 @x0 @x5 @x8 @x9)
                                     (ApplyTT
                                      (ApplyTT
                                       (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___260) @x0)
                                       @x1)
                                      @x3))))
                                  ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(292,6-292,12)
                                  (Valid
                                   ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(292,6-292,12)
                                   (ApplyTT @x4 @x11)))
                                 :qid @query.10))))
                             :qid @query.9))))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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
(echo "label_6")
(echo "label_5")
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_right_key_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___400 () Universe)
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
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_75408d4829daeb4736581315ff900169))
  :named @kick_partial_app_75408d4829daeb4736581315ff900169))
(declare-fun Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(295,20-295,84); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47))
  :named refinement_kinding_Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(295,20-295,84); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(295,20-295,53); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
      (BoxBool_proj_0
       (Pulse.Lib.Spec.AVLTree.forall_keys
        @u2
        @x3
        @x4
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u2) @x3) @x5) @x6)))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(295,57-295,84); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_right_left @u2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47))
  :named refinement_interpretation_Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47))
; haseq for Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(295,20-295,84); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_24aa2d30b723f8f39fd6bec0424b7f47))
  :named haseqTm_refine_24aa2d30b723f8f39fd6bec0424b7f47))










; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a) (root: a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_right_left r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_right_left r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;       Some? (Pulse.Lib.Spec.AVLTree.rotate_right_left r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.rotate_right_left r).v
;             (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.right && Node? r.right.left) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r ==
;           Pulse.Lib.Spec.AVLTree.Node b
;             b
;             (Pulse.Lib.Spec.AVLTree.Node b (Pulse.Lib.Spec.AVLTree.Node b b b) b) ==>
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b
;                 (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 b)
;             (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b
;                     (Pulse.Lib.Spec.AVLTree.Node b b b)
;                     b)
;                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                     (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;                   (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                       Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                       (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                           Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                           Pulse.Lib.Spec.AVLTree.forall_keys b
;                             (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;                           (forall (pure_result: Prims.unit).
;                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;                               (forall (pure_result: Prims.unit).
;                                   Pulse.Lib.Spec.AVLTree.forall_keys b
;                                     (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;                                   p pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_right_left_key_left’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___400))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___400 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_24aa2d30b723f8f39fd6bec0424b7f47 uu___400 @x0 @x2 @x1 @x3))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(296,41-296,62)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___400
             (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right_left uu___400 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(295,20-295,53); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
           (BoxBool_proj_0
            (Pulse.Lib.Spec.AVLTree.forall_keys
             uu___400
             @x0
             @x2
             (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400) @x0) @x1) @x3)))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(295,57-295,84); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___400
             (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right_left uu___400 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(296,20-296,83); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(296,20-296,83); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.forall_keys
                  uu___400
                  @x0
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___400
                   (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_right_left uu___400 @x0 @x2))
                  (ApplyTT
                   (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400) @x0) @x1)
                   @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(294,54-298,19); use=Pulse.Lib.Spec.AVLTree.fst(297,10-298,19)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(294,54-298,19); use=Pulse.Lib.Spec.AVLTree.fst(297,10-298,19)
             (and
              (BoxBool_proj_0
               (Prims.op_AmpAmp
                (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___400 @x0 @x2)
                (Pulse.Lib.Spec.AVLTree.uu___is_Node
                 uu___400
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right uu___400 @x0 @x2))))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___400
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left
                 uu___400
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right uu___400 @x0 @x2))))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 @x0)
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
                       (forall ((@x9 Term))
                        (! (implies
                          (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
                          (forall ((@x10 Term))
                           (! (implies
                             (HasType @x10 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType @x11 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(294,54-298,40); use=Pulse.Lib.Spec.AVLTree.fst(297,10-298,40)
                                 (=
                                  @x2
                                  (Pulse.Lib.Spec.AVLTree.Node
                                   uu___400
                                   @x0
                                   @x5
                                   @x6
                                   (Pulse.Lib.Spec.AVLTree.Node
                                    uu___400
                                    @x0
                                    @x7
                                    (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                    @x11))))
                                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(299,4-299,10)
                                (and
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(299,11-299,71); use=Pulse.Lib.Spec.AVLTree.fst(299,4-299,10)
                                 (or
                                  label_5
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(299,11-299,71); use=Pulse.Lib.Spec.AVLTree.fst(299,4-299,10)
                                  (BoxBool_proj_0
                                   (Pulse.Lib.Spec.AVLTree.forall_keys
                                    uu___400
                                    @x0
                                    (Pulse.Lib.Spec.AVLTree.Node
                                     uu___400
                                     @x0
                                     @x7
                                     (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                     @x11)
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400) @x0)
                                      @x1)
                                     @x3))))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(299,4-299,10)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 Prims.unit)
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(299,11-299,71); use=Pulse.Lib.Spec.AVLTree.fst(299,4-299,10)
                                     (BoxBool_proj_0
                                      (Pulse.Lib.Spec.AVLTree.forall_keys
                                       uu___400
                                       @x0
                                       (Pulse.Lib.Spec.AVLTree.Node
                                        uu___400
                                        @x0
                                        @x7
                                        (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                        @x11)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400) @x0)
                                         @x1)
                                        @x3))))
                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(300,4-300,10)
                                    (and
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(300,11-300,59); use=Pulse.Lib.Spec.AVLTree.fst(300,4-300,10)
                                     (or
                                      label_6
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(300,11-300,59); use=Pulse.Lib.Spec.AVLTree.fst(300,4-300,10)
                                      (BoxBool_proj_0
                                       (Pulse.Lib.Spec.AVLTree.forall_keys
                                        uu___400
                                        @x0
                                        (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400)
                                           @x0)
                                          @x1)
                                         @x3))))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(300,4-300,10)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType @x13 Prims.unit)
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(300,11-300,59); use=Pulse.Lib.Spec.AVLTree.fst(300,4-300,10)
                                         (BoxBool_proj_0
                                          (Pulse.Lib.Spec.AVLTree.forall_keys
                                           uu___400
                                           @x0
                                           (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400)
                                              @x0)
                                             @x1)
                                            @x3))))
                                        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType @x14 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(301,8-301,27); use=Pulse.Lib.Spec.AVLTree.fst(301,8-301,27)
                                            (=
                                             (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x5 @x6 @x9)
                                             @x14))
                                           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(297,4-304,50)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x15
                                                (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(302,8-302,28); use=Pulse.Lib.Spec.AVLTree.fst(302,8-302,28)
                                               (=
                                                (Pulse.Lib.Spec.AVLTree.Node
                                                 uu___400
                                                 @x0
                                                 @x7
                                                 @x10
                                                 @x11)
                                                @x15))
                                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(303,4-303,10)
                                              (and
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(303,11-303,49); use=Pulse.Lib.Spec.AVLTree.fst(303,4-303,10)
                                               (or
                                                label_7
                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(303,11-303,49); use=Pulse.Lib.Spec.AVLTree.fst(303,4-303,10)
                                                (BoxBool_proj_0
                                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                                  uu___400
                                                  @x0
                                                  @x14
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400)
                                                     @x0)
                                                    @x1)
                                                   @x3))))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(303,4-303,10)
                                               (forall ((@x16 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x16 Prims.unit)
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(303,11-303,49); use=Pulse.Lib.Spec.AVLTree.fst(303,4-303,10)
                                                   (BoxBool_proj_0
                                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                                     uu___400
                                                     @x0
                                                     @x14
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                         uu___400)
                                                        @x0)
                                                       @x1)
                                                      @x3))))
                                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(304,4-304,10)
                                                  (and
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(304,11-304,50); use=Pulse.Lib.Spec.AVLTree.fst(304,4-304,10)
                                                   (or
                                                    label_8
                                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(304,11-304,50); use=Pulse.Lib.Spec.AVLTree.fst(304,4-304,10)
                                                    (BoxBool_proj_0
                                                     (Pulse.Lib.Spec.AVLTree.forall_keys
                                                      uu___400
                                                      @x0
                                                      @x15
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                          uu___400)
                                                         @x0)
                                                        @x1)
                                                       @x3))))
                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(304,4-304,10)
                                                   (forall ((@x17 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x17 Prims.unit)
                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(304,11-304,50); use=Pulse.Lib.Spec.AVLTree.fst(304,4-304,10)
                                                       (BoxBool_proj_0
                                                        (Pulse.Lib.Spec.AVLTree.forall_keys
                                                         uu___400
                                                         @x0
                                                         @x15
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                             uu___400)
                                                            @x0)
                                                           @x1)
                                                          @x3))))
                                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(304,4-304,10)
                                                      (Valid
                                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(304,4-304,10)
                                                       (ApplyTT @x4 @x17)))
                                                     :qid @query.16))))
                                                 :qid @query.15))))
                                             :qid @query.14)))
                                          :qid @query.13)))
                                       :qid @query.12))))
                                   :qid @query.11))))
                               :qid @query.10)))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_right_left_key_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___400 () Universe)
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
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_eb25667622ee453b87d6fc8780d3a91f))
  :named @kick_partial_app_eb25667622ee453b87d6fc8780d3a91f))
(declare-fun Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(308,20-308,85); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31))
  :named refinement_kinding_Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(308,20-308,85); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(308,20-308,54); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
      (BoxBool_proj_0
       (Pulse.Lib.Spec.AVLTree.forall_keys
        @u2
        @x3
        @x4
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u2) @x3) @x5) @x6)))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(308,58-308,85); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_right_left @u2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31))
  :named refinement_interpretation_Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31))
; haseq for Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(308,20-308,85); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_c1a6e6fbed7d3ca235108958a1da1a31))
  :named haseqTm_refine_c1a6e6fbed7d3ca235108958a1da1a31))










; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a) (root: a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_right_left r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_right_left r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;       Some? (Pulse.Lib.Spec.AVLTree.rotate_right_left r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.rotate_right_left r).v
;             (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.right && Node? r.right.left) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r ==
;           Pulse.Lib.Spec.AVLTree.Node b
;             b
;             (Pulse.Lib.Spec.AVLTree.Node b (Pulse.Lib.Spec.AVLTree.Node b b b) b) ==>
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b
;                 (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 b)
;             (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b
;                     (Pulse.Lib.Spec.AVLTree.Node b b b)
;                     b)
;                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                     (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;                   (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                       Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                       (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                           Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                           Pulse.Lib.Spec.AVLTree.forall_keys b
;                             (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;                           (forall (pure_result: Prims.unit).
;                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;                               (forall (pure_result: Prims.unit).
;                                   Pulse.Lib.Spec.AVLTree.forall_keys b
;                                     (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;                                   p pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_right_left_key_right’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___400))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___400 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_c1a6e6fbed7d3ca235108958a1da1a31 uu___400 @x0 @x2 @x1 @x3))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(309,41-309,62)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___400
             (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right_left uu___400 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(308,20-308,54); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
           (BoxBool_proj_0
            (Pulse.Lib.Spec.AVLTree.forall_keys
             uu___400
             @x0
             @x2
             (ApplyTT
              (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400) @x0) @x1)
              @x3)))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(308,58-308,85); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___400
             (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_right_left uu___400 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(309,20-309,84); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(309,20-309,84); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.forall_keys
                  uu___400
                  @x0
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___400
                   (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_right_left uu___400 @x0 @x2))
                  (ApplyTT
                   (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400) @x0) @x1)
                   @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(307,55-311,19); use=Pulse.Lib.Spec.AVLTree.fst(310,10-311,19)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(307,55-311,19); use=Pulse.Lib.Spec.AVLTree.fst(310,10-311,19)
             (and
              (BoxBool_proj_0
               (Prims.op_AmpAmp
                (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___400 @x0 @x2)
                (Pulse.Lib.Spec.AVLTree.uu___is_Node
                 uu___400
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right uu___400 @x0 @x2))))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___400
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left
                 uu___400
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right uu___400 @x0 @x2))))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 @x0)
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 @x0)
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
                       (forall ((@x9 Term))
                        (! (implies
                          (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
                          (forall ((@x10 Term))
                           (! (implies
                             (HasType @x10 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType @x11 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(307,55-311,40); use=Pulse.Lib.Spec.AVLTree.fst(310,10-311,40)
                                 (=
                                  @x2
                                  (Pulse.Lib.Spec.AVLTree.Node
                                   uu___400
                                   @x0
                                   @x5
                                   @x6
                                   (Pulse.Lib.Spec.AVLTree.Node
                                    uu___400
                                    @x0
                                    @x7
                                    (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                    @x11))))
                                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(312,4-312,10)
                                (and
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(312,11-312,72); use=Pulse.Lib.Spec.AVLTree.fst(312,4-312,10)
                                 (or
                                  label_5
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(312,11-312,72); use=Pulse.Lib.Spec.AVLTree.fst(312,4-312,10)
                                  (BoxBool_proj_0
                                   (Pulse.Lib.Spec.AVLTree.forall_keys
                                    uu___400
                                    @x0
                                    (Pulse.Lib.Spec.AVLTree.Node
                                     uu___400
                                     @x0
                                     @x7
                                     (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                     @x11)
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400) @x0)
                                      @x1)
                                     @x3))))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(312,4-312,10)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 Prims.unit)
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(312,11-312,72); use=Pulse.Lib.Spec.AVLTree.fst(312,4-312,10)
                                     (BoxBool_proj_0
                                      (Pulse.Lib.Spec.AVLTree.forall_keys
                                       uu___400
                                       @x0
                                       (Pulse.Lib.Spec.AVLTree.Node
                                        uu___400
                                        @x0
                                        @x7
                                        (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                        @x11)
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400)
                                          @x0)
                                         @x1)
                                        @x3))))
                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(313,4-313,10)
                                    (and
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(313,11-313,60); use=Pulse.Lib.Spec.AVLTree.fst(313,4-313,10)
                                     (or
                                      label_6
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(313,11-313,60); use=Pulse.Lib.Spec.AVLTree.fst(313,4-313,10)
                                      (BoxBool_proj_0
                                       (Pulse.Lib.Spec.AVLTree.forall_keys
                                        uu___400
                                        @x0
                                        (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400)
                                           @x0)
                                          @x1)
                                         @x3))))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(313,4-313,10)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType @x13 Prims.unit)
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(313,11-313,60); use=Pulse.Lib.Spec.AVLTree.fst(313,4-313,10)
                                         (BoxBool_proj_0
                                          (Pulse.Lib.Spec.AVLTree.forall_keys
                                           uu___400
                                           @x0
                                           (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400)
                                              @x0)
                                             @x1)
                                            @x3))))
                                        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType @x14 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(314,8-314,27); use=Pulse.Lib.Spec.AVLTree.fst(314,8-314,27)
                                            (=
                                             (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x5 @x6 @x9)
                                             @x14))
                                           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(310,4-317,51)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x15
                                                (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(315,8-315,28); use=Pulse.Lib.Spec.AVLTree.fst(315,8-315,28)
                                               (=
                                                (Pulse.Lib.Spec.AVLTree.Node
                                                 uu___400
                                                 @x0
                                                 @x7
                                                 @x10
                                                 @x11)
                                                @x15))
                                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(316,4-316,10)
                                              (and
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(316,11-316,50); use=Pulse.Lib.Spec.AVLTree.fst(316,4-316,10)
                                               (or
                                                label_7
                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(316,11-316,50); use=Pulse.Lib.Spec.AVLTree.fst(316,4-316,10)
                                                (BoxBool_proj_0
                                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                                  uu___400
                                                  @x0
                                                  @x14
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400)
                                                     @x0)
                                                    @x1)
                                                   @x3))))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(316,4-316,10)
                                               (forall ((@x16 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x16 Prims.unit)
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(316,11-316,50); use=Pulse.Lib.Spec.AVLTree.fst(316,4-316,10)
                                                   (BoxBool_proj_0
                                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                                     uu___400
                                                     @x0
                                                     @x14
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                         uu___400)
                                                        @x0)
                                                       @x1)
                                                      @x3))))
                                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(317,4-317,10)
                                                  (and
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(317,11-317,51); use=Pulse.Lib.Spec.AVLTree.fst(317,4-317,10)
                                                   (or
                                                    label_8
                                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(317,11-317,51); use=Pulse.Lib.Spec.AVLTree.fst(317,4-317,10)
                                                    (BoxBool_proj_0
                                                     (Pulse.Lib.Spec.AVLTree.forall_keys
                                                      uu___400
                                                      @x0
                                                      @x15
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                          uu___400)
                                                         @x0)
                                                        @x1)
                                                       @x3))))
                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(317,4-317,10)
                                                   (forall ((@x17 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x17 Prims.unit)
                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(317,11-317,51); use=Pulse.Lib.Spec.AVLTree.fst(317,4-317,10)
                                                       (BoxBool_proj_0
                                                        (Pulse.Lib.Spec.AVLTree.forall_keys
                                                         uu___400
                                                         @x0
                                                         @x15
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                             uu___400)
                                                            @x0)
                                                           @x1)
                                                          @x3))))
                                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(317,4-317,10)
                                                      (Valid
                                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(317,4-317,10)
                                                       (ApplyTT @x4 @x17)))
                                                     :qid @query.16))))
                                                 :qid @query.15))))
                                             :qid @query.14)))
                                          :qid @query.13)))
                                       :qid @query.12))))
                                   :qid @query.11))))
                               :qid @query.10)))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_right_left_key_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___400 () Universe)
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
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_left @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_75408d4829daeb4736581315ff900169))
  :named @kick_partial_app_75408d4829daeb4736581315ff900169))
(declare-fun Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(320,20-320,84); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f))
  :named refinement_kinding_Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(320,20-320,84); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(320,20-320,53); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
      (BoxBool_proj_0
       (Pulse.Lib.Spec.AVLTree.forall_keys
        @u2
        @x3
        @x4
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok @u2) @x3) @x5) @x6)))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(320,57-320,84); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_left_right @u2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f))
  :named refinement_interpretation_Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f))
; haseq for Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(320,20-320,84); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f))
  :named haseqTm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f))










; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a) (root: a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_left_right r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_left_right r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;       Some? (Pulse.Lib.Spec.AVLTree.rotate_left_right r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.rotate_left_right r).v
;             (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.left && Node? r.left.right) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r ==
;           Pulse.Lib.Spec.AVLTree.Node b
;             (Pulse.Lib.Spec.AVLTree.Node b b (Pulse.Lib.Spec.AVLTree.Node b b b))
;             b ==>
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b
;                 b
;                 (Pulse.Lib.Spec.AVLTree.Node b b b))
;             (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b
;                     b
;                     (Pulse.Lib.Spec.AVLTree.Node b b b))
;                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                     (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;                   (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                       Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                       (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                           Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                           Pulse.Lib.Spec.AVLTree.forall_keys b
;                             (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;                           (forall (pure_result: Prims.unit).
;                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                 (Pulse.Lib.Spec.AVLTree.key_left cmp root) /\
;                               (forall (pure_result: Prims.unit).
;                                   Pulse.Lib.Spec.AVLTree.forall_keys b
;                                     (Pulse.Lib.Spec.AVLTree.key_left cmp root) ==>
;                                   p pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_left_right_key_left’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___400))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___400 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_3bc2b3cb36a92f5c5cc77b7f35b45b6f uu___400 @x0 @x2 @x1 @x3))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(321,41-321,62)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___400
             (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left_right uu___400 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(320,20-320,53); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
           (BoxBool_proj_0
            (Pulse.Lib.Spec.AVLTree.forall_keys
             uu___400
             @x0
             @x2
             (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400) @x0) @x1) @x3)))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(320,57-320,84); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___400
             (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left_right uu___400 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(321,20-321,83); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(321,20-321,83); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.forall_keys
                  uu___400
                  @x0
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___400
                   (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_left_right uu___400 @x0 @x2))
                  (ApplyTT
                   (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400) @x0) @x1)
                   @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(319,54-323,16); use=Pulse.Lib.Spec.AVLTree.fst(322,10-323,16)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(319,54-323,16); use=Pulse.Lib.Spec.AVLTree.fst(322,10-323,16)
             (and
              (BoxBool_proj_0
               (Prims.op_AmpAmp
                (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___400 @x0 @x2)
                (Pulse.Lib.Spec.AVLTree.uu___is_Node
                 uu___400
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left uu___400 @x0 @x2))))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___400
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right
                 uu___400
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left uu___400 @x0 @x2))))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 @x0)
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 @x0)
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
                       (forall ((@x9 Term))
                        (! (implies
                          (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
                          (forall ((@x10 Term))
                           (! (implies
                             (HasType @x10 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType @x11 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(319,54-323,40); use=Pulse.Lib.Spec.AVLTree.fst(322,10-323,40)
                                 (=
                                  @x2
                                  (Pulse.Lib.Spec.AVLTree.Node
                                   uu___400
                                   @x0
                                   @x5
                                   (Pulse.Lib.Spec.AVLTree.Node
                                    uu___400
                                    @x0
                                    @x6
                                    @x7
                                    (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10))
                                   @x11)))
                                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(325,4-325,10)
                                (and
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(325,11-325,71); use=Pulse.Lib.Spec.AVLTree.fst(325,4-325,10)
                                 (or
                                  label_5
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(325,11-325,71); use=Pulse.Lib.Spec.AVLTree.fst(325,4-325,10)
                                  (BoxBool_proj_0
                                   (Pulse.Lib.Spec.AVLTree.forall_keys
                                    uu___400
                                    @x0
                                    (Pulse.Lib.Spec.AVLTree.Node
                                     uu___400
                                     @x0
                                     @x6
                                     @x7
                                     (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10))
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400) @x0)
                                      @x1)
                                     @x3))))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(325,4-325,10)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 Prims.unit)
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(325,11-325,71); use=Pulse.Lib.Spec.AVLTree.fst(325,4-325,10)
                                     (BoxBool_proj_0
                                      (Pulse.Lib.Spec.AVLTree.forall_keys
                                       uu___400
                                       @x0
                                       (Pulse.Lib.Spec.AVLTree.Node
                                        uu___400
                                        @x0
                                        @x6
                                        @x7
                                        (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10))
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400) @x0)
                                         @x1)
                                        @x3))))
                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(326,4-326,10)
                                    (and
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(326,11-326,59); use=Pulse.Lib.Spec.AVLTree.fst(326,4-326,10)
                                     (or
                                      label_6
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(326,11-326,59); use=Pulse.Lib.Spec.AVLTree.fst(326,4-326,10)
                                      (BoxBool_proj_0
                                       (Pulse.Lib.Spec.AVLTree.forall_keys
                                        uu___400
                                        @x0
                                        (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400)
                                           @x0)
                                          @x1)
                                         @x3))))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(326,4-326,10)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType @x13 Prims.unit)
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(326,11-326,59); use=Pulse.Lib.Spec.AVLTree.fst(326,4-326,10)
                                         (BoxBool_proj_0
                                          (Pulse.Lib.Spec.AVLTree.forall_keys
                                           uu___400
                                           @x0
                                           (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400)
                                              @x0)
                                             @x1)
                                            @x3))))
                                        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType @x14 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(327,8-327,27); use=Pulse.Lib.Spec.AVLTree.fst(327,8-327,27)
                                            (=
                                             (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x6 @x7 @x9)
                                             @x14))
                                           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(322,4-331,50)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x15
                                                (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(328,8-328,28); use=Pulse.Lib.Spec.AVLTree.fst(328,8-328,28)
                                               (=
                                                (Pulse.Lib.Spec.AVLTree.Node
                                                 uu___400
                                                 @x0
                                                 @x5
                                                 @x10
                                                 @x11)
                                                @x15))
                                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(330,4-330,10)
                                              (and
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(330,11-330,49); use=Pulse.Lib.Spec.AVLTree.fst(330,4-330,10)
                                               (or
                                                label_7
                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(330,11-330,49); use=Pulse.Lib.Spec.AVLTree.fst(330,4-330,10)
                                                (BoxBool_proj_0
                                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                                  uu___400
                                                  @x0
                                                  @x14
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (Pulse.Lib.Spec.AVLTree.key_left@tok uu___400)
                                                     @x0)
                                                    @x1)
                                                   @x3))))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(330,4-330,10)
                                               (forall ((@x16 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x16 Prims.unit)
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(330,11-330,49); use=Pulse.Lib.Spec.AVLTree.fst(330,4-330,10)
                                                   (BoxBool_proj_0
                                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                                     uu___400
                                                     @x0
                                                     @x14
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                         uu___400)
                                                        @x0)
                                                       @x1)
                                                      @x3))))
                                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(331,4-331,10)
                                                  (and
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(331,11-331,50); use=Pulse.Lib.Spec.AVLTree.fst(331,4-331,10)
                                                   (or
                                                    label_8
                                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(331,11-331,50); use=Pulse.Lib.Spec.AVLTree.fst(331,4-331,10)
                                                    (BoxBool_proj_0
                                                     (Pulse.Lib.Spec.AVLTree.forall_keys
                                                      uu___400
                                                      @x0
                                                      @x15
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                          uu___400)
                                                         @x0)
                                                        @x1)
                                                       @x3))))
                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(331,4-331,10)
                                                   (forall ((@x17 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x17 Prims.unit)
                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(331,11-331,50); use=Pulse.Lib.Spec.AVLTree.fst(331,4-331,10)
                                                       (BoxBool_proj_0
                                                        (Pulse.Lib.Spec.AVLTree.forall_keys
                                                         uu___400
                                                         @x0
                                                         @x15
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (Pulse.Lib.Spec.AVLTree.key_left@tok
                                                             uu___400)
                                                            @x0)
                                                           @x1)
                                                          @x3))))
                                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(331,4-331,10)
                                                      (Valid
                                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(331,4-331,10)
                                                       (ApplyTT @x4 @x17)))
                                                     :qid @query.16))))
                                                 :qid @query.15))))
                                             :qid @query.14)))
                                          :qid @query.13)))
                                       :qid @query.12))))
                                   :qid @query.11))))
                               :qid @query.10)))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_left_right_key_left, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___400 () Universe)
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
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4)
     (ApplyTT
      (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u0) @x1) @x2) @x3)
      @x4))
    :pattern ((Pulse.Lib.Spec.AVLTree.key_right @u0 @x1 @x2 @x3 @x4))
    :qid @kick_partial_app_eb25667622ee453b87d6fc8780d3a91f))
  :named @kick_partial_app_eb25667622ee453b87d6fc8780d3a91f))
(declare-fun Tm_refine_54d2e3dac6183e6008ad4ca123938c64 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(334,20-334,85); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_54d2e3dac6183e6008ad4ca123938c64 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_54d2e3dac6183e6008ad4ca123938c64 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_54d2e3dac6183e6008ad4ca123938c64))
  :named refinement_kinding_Tm_refine_54d2e3dac6183e6008ad4ca123938c64))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(334,20-334,85); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_54d2e3dac6183e6008ad4ca123938c64 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 Prims.unit)
      ;; def=Pulse.Lib.Spec.AVLTree.fst(334,20-334,54); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
      (BoxBool_proj_0
       (Pulse.Lib.Spec.AVLTree.forall_keys
        @u2
        @x3
        @x4
        (ApplyTT (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok @u2) @x3) @x5) @x6)))
      ;; def=Pulse.Lib.Spec.AVLTree.fst(334,58-334,85); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
      (BoxBool_proj_0
       (FStar.Pervasives.Native.uu___is_Some
        @u2
        (Pulse.Lib.Spec.AVLTree.tree @u2 @x3)
        (Pulse.Lib.Spec.AVLTree.rotate_left_right @u2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_54d2e3dac6183e6008ad4ca123938c64 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_54d2e3dac6183e6008ad4ca123938c64))
  :named refinement_interpretation_Tm_refine_54d2e3dac6183e6008ad4ca123938c64))
; haseq for Tm_refine_54d2e3dac6183e6008ad4ca123938c64
;;; Fact-ids: 
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(334,20-334,85); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_54d2e3dac6183e6008ad4ca123938c64 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero Prims.unit)))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_54d2e3dac6183e6008ad4ca123938c64 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_54d2e3dac6183e6008ad4ca123938c64))
  :named haseqTm_refine_54d2e3dac6183e6008ad4ca123938c64))










; Encoding query formula : forall (a: Type) (cmp: Pulse.Lib.Spec.AVLTree.cmp a) (r: Pulse.Lib.Spec.AVLTree.tree a) (root: a).
;   (forall (_:
;       Prims.squash (Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;           Some? (Pulse.Lib.Spec.AVLTree.rotate_left_right r))).
;       (* - Could not prove post-condition *) Some? (Pulse.Lib.Spec.AVLTree.rotate_left_right r)) /\
;   (forall (p: Prims.pure_post Prims.unit).
;       Pulse.Lib.Spec.AVLTree.forall_keys r (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;       Some? (Pulse.Lib.Spec.AVLTree.rotate_left_right r) /\
;       (forall (pure_result: Prims.unit).
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.rotate_left_right r).v
;             (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;           p pure_result) ==>
;       (~(Node? r && Node? r.left && Node? r.left.right) ==> Prims.l_False) /\
;       (forall (b: a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a)
;           (b: Pulse.Lib.Spec.AVLTree.tree a).
;           r ==
;           Pulse.Lib.Spec.AVLTree.Node b
;             (Pulse.Lib.Spec.AVLTree.Node b b (Pulse.Lib.Spec.AVLTree.Node b b b))
;             b ==>
;           Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b
;                 b
;                 (Pulse.Lib.Spec.AVLTree.Node b b b))
;             (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;           (forall (pure_result: Prims.unit).
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b
;                     b
;                     (Pulse.Lib.Spec.AVLTree.Node b b b))
;                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;               Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;               (forall (pure_result: Prims.unit).
;                   Pulse.Lib.Spec.AVLTree.forall_keys (Pulse.Lib.Spec.AVLTree.Node b b b)
;                     (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;                   (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                       Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                       (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                           Pulse.Lib.Spec.AVLTree.Node b b b == b ==>
;                           Pulse.Lib.Spec.AVLTree.forall_keys b
;                             (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;                           (forall (pure_result: Prims.unit).
;                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;                               Pulse.Lib.Spec.AVLTree.forall_keys b
;                                 (Pulse.Lib.Spec.AVLTree.key_right cmp root) /\
;                               (forall (pure_result: Prims.unit).
;                                   Pulse.Lib.Spec.AVLTree.forall_keys b
;                                     (Pulse.Lib.Spec.AVLTree.key_right cmp root) ==>
;                                   p pure_result))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rotate_left_right_key_right’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term))
    (! (implies
      (and
       (HasType @x0 (Tm_type uu___400))
       (HasType @x1 (Pulse.Lib.Spec.AVLTree.cmp uu___400 @x0))
       (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
       (HasType @x3 @x0))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (and
       ;; def=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
       (forall ((@x4 Term))
        (! (implies
          (HasType @x4 (Tm_refine_54d2e3dac6183e6008ad4ca123938c64 uu___400 @x0 @x2 @x1 @x3))
          ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(335,41-335,62)
          (or
           label_1
           ;; def=FStar.Pervasives.Native.fst(33,4-33,8); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___400
             (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left_right uu___400 @x0 @x2)))))
         :qid @query.1))
       ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
       (forall ((@x4 Term))
        (! (implies
          (and
           (HasType @x4 (Prims.pure_post U_zero Prims.unit))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(334,20-334,54); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
           (BoxBool_proj_0
            (Pulse.Lib.Spec.AVLTree.forall_keys
             uu___400
             @x0
             @x2
             (ApplyTT
              (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400) @x0) @x1)
              @x3)))
           ;; def=Pulse.Lib.Spec.AVLTree.fst(334,58-334,85); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
           (BoxBool_proj_0
            (FStar.Pervasives.Native.uu___is_Some
             uu___400
             (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
             (Pulse.Lib.Spec.AVLTree.rotate_left_right uu___400 @x0 @x2)))
           ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
           (forall ((@x5 Term))
            (! (implies
              (and
               (or label_2 (HasType @x5 Prims.unit))
               ;; def=Pulse.Lib.Spec.AVLTree.fst(335,20-335,84); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
               (or
                label_3
                ;; def=Pulse.Lib.Spec.AVLTree.fst(335,20-335,84); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
                (BoxBool_proj_0
                 (Pulse.Lib.Spec.AVLTree.forall_keys
                  uu___400
                  @x0
                  (FStar.Pervasives.Native.__proj__Some__item__v
                   uu___400
                   (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0)
                   (Pulse.Lib.Spec.AVLTree.rotate_left_right uu___400 @x0 @x2))
                  (ApplyTT
                   (ApplyTT (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400) @x0) @x1)
                   @x3)))))
              ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
               (ApplyTT @x4 @x5)))
             :pattern
              (;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
               (Valid
                ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
                (ApplyTT @x4 @x5)))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
          (and
           (implies
            ;; def=Pulse.Lib.Spec.AVLTree.fst(333,55-337,16); use=Pulse.Lib.Spec.AVLTree.fst(336,10-337,16)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(333,55-337,16); use=Pulse.Lib.Spec.AVLTree.fst(336,10-337,16)
             (and
              (BoxBool_proj_0
               (Prims.op_AmpAmp
                (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___400 @x0 @x2)
                (Pulse.Lib.Spec.AVLTree.uu___is_Node
                 uu___400
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left uu___400 @x0 @x2))))
              (BoxBool_proj_0
               (Pulse.Lib.Spec.AVLTree.uu___is_Node
                uu___400
                @x0
                (Pulse.Lib.Spec.AVLTree.__proj__Node__item__right
                 uu___400
                 @x0
                 (Pulse.Lib.Spec.AVLTree.__proj__Node__item__left uu___400 @x0 @x2))))))
            label_4)
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
           (forall ((@x5 Term))
            (! (implies
              (HasType @x5 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
              (forall ((@x6 Term))
               (! (implies
                 (HasType @x6 @x0)
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
                 (forall ((@x7 Term))
                  (! (implies
                    (HasType @x7 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                    ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
                    (forall ((@x8 Term))
                     (! (implies
                       (HasType @x8 @x0)
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
                       (forall ((@x9 Term))
                        (! (implies
                          (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                          ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
                          (forall ((@x10 Term))
                           (! (implies
                             (HasType @x10 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                             ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
                             (forall ((@x11 Term))
                              (! (implies
                                (and
                                 (HasType @x11 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(333,55-337,40); use=Pulse.Lib.Spec.AVLTree.fst(336,10-337,40)
                                 (=
                                  @x2
                                  (Pulse.Lib.Spec.AVLTree.Node
                                   uu___400
                                   @x0
                                   @x5
                                   (Pulse.Lib.Spec.AVLTree.Node
                                    uu___400
                                    @x0
                                    @x6
                                    @x7
                                    (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10))
                                   @x11)))
                                ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(339,4-339,10)
                                (and
                                 ;; def=Pulse.Lib.Spec.AVLTree.fst(339,11-339,72); use=Pulse.Lib.Spec.AVLTree.fst(339,4-339,10)
                                 (or
                                  label_5
                                  ;; def=Pulse.Lib.Spec.AVLTree.fst(339,11-339,72); use=Pulse.Lib.Spec.AVLTree.fst(339,4-339,10)
                                  (BoxBool_proj_0
                                   (Pulse.Lib.Spec.AVLTree.forall_keys
                                    uu___400
                                    @x0
                                    (Pulse.Lib.Spec.AVLTree.Node
                                     uu___400
                                     @x0
                                     @x6
                                     @x7
                                     (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10))
                                    (ApplyTT
                                     (ApplyTT
                                      (ApplyTT (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400) @x0)
                                      @x1)
                                     @x3))))
                                 ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(339,4-339,10)
                                 (forall ((@x12 Term))
                                  (! (implies
                                    (and
                                     (HasType @x12 Prims.unit)
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(339,11-339,72); use=Pulse.Lib.Spec.AVLTree.fst(339,4-339,10)
                                     (BoxBool_proj_0
                                      (Pulse.Lib.Spec.AVLTree.forall_keys
                                       uu___400
                                       @x0
                                       (Pulse.Lib.Spec.AVLTree.Node
                                        uu___400
                                        @x0
                                        @x6
                                        @x7
                                        (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10))
                                       (ApplyTT
                                        (ApplyTT
                                         (ApplyTT
                                          (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400)
                                          @x0)
                                         @x1)
                                        @x3))))
                                    ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(340,4-340,10)
                                    (and
                                     ;; def=Pulse.Lib.Spec.AVLTree.fst(340,11-340,60); use=Pulse.Lib.Spec.AVLTree.fst(340,4-340,10)
                                     (or
                                      label_6
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(340,11-340,60); use=Pulse.Lib.Spec.AVLTree.fst(340,4-340,10)
                                      (BoxBool_proj_0
                                       (Pulse.Lib.Spec.AVLTree.forall_keys
                                        uu___400
                                        @x0
                                        (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                        (ApplyTT
                                         (ApplyTT
                                          (ApplyTT
                                           (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400)
                                           @x0)
                                          @x1)
                                         @x3))))
                                     ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(340,4-340,10)
                                     (forall ((@x13 Term))
                                      (! (implies
                                        (and
                                         (HasType @x13 Prims.unit)
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(340,11-340,60); use=Pulse.Lib.Spec.AVLTree.fst(340,4-340,10)
                                         (BoxBool_proj_0
                                          (Pulse.Lib.Spec.AVLTree.forall_keys
                                           uu___400
                                           @x0
                                           (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x8 @x9 @x10)
                                           (ApplyTT
                                            (ApplyTT
                                             (ApplyTT
                                              (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400)
                                              @x0)
                                             @x1)
                                            @x3))))
                                        ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
                                        (forall ((@x14 Term))
                                         (! (implies
                                           (and
                                            (HasType @x14 (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                            ;; def=Pulse.Lib.Spec.AVLTree.fst(341,8-341,27); use=Pulse.Lib.Spec.AVLTree.fst(341,8-341,27)
                                            (=
                                             (Pulse.Lib.Spec.AVLTree.Node uu___400 @x0 @x6 @x7 @x9)
                                             @x14))
                                           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(336,4-345,51)
                                           (forall ((@x15 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x15
                                                (Pulse.Lib.Spec.AVLTree.tree uu___400 @x0))
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(342,8-342,28); use=Pulse.Lib.Spec.AVLTree.fst(342,8-342,28)
                                               (=
                                                (Pulse.Lib.Spec.AVLTree.Node
                                                 uu___400
                                                 @x0
                                                 @x5
                                                 @x10
                                                 @x11)
                                                @x15))
                                              ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(344,4-344,10)
                                              (and
                                               ;; def=Pulse.Lib.Spec.AVLTree.fst(344,11-344,50); use=Pulse.Lib.Spec.AVLTree.fst(344,4-344,10)
                                               (or
                                                label_7
                                                ;; def=Pulse.Lib.Spec.AVLTree.fst(344,11-344,50); use=Pulse.Lib.Spec.AVLTree.fst(344,4-344,10)
                                                (BoxBool_proj_0
                                                 (Pulse.Lib.Spec.AVLTree.forall_keys
                                                  uu___400
                                                  @x0
                                                  @x14
                                                  (ApplyTT
                                                   (ApplyTT
                                                    (ApplyTT
                                                     (Pulse.Lib.Spec.AVLTree.key_right@tok uu___400)
                                                     @x0)
                                                    @x1)
                                                   @x3))))
                                               ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(344,4-344,10)
                                               (forall ((@x16 Term))
                                                (! (implies
                                                  (and
                                                   (HasType @x16 Prims.unit)
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(344,11-344,50); use=Pulse.Lib.Spec.AVLTree.fst(344,4-344,10)
                                                   (BoxBool_proj_0
                                                    (Pulse.Lib.Spec.AVLTree.forall_keys
                                                     uu___400
                                                     @x0
                                                     @x14
                                                     (ApplyTT
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                         uu___400)
                                                        @x0)
                                                       @x1)
                                                      @x3))))
                                                  ;; def=Prims.fst(409,29-409,97); use=Pulse.Lib.Spec.AVLTree.fst(345,4-345,10)
                                                  (and
                                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(345,11-345,51); use=Pulse.Lib.Spec.AVLTree.fst(345,4-345,10)
                                                   (or
                                                    label_8
                                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(345,11-345,51); use=Pulse.Lib.Spec.AVLTree.fst(345,4-345,10)
                                                    (BoxBool_proj_0
                                                     (Pulse.Lib.Spec.AVLTree.forall_keys
                                                      uu___400
                                                      @x0
                                                      @x15
                                                      (ApplyTT
                                                       (ApplyTT
                                                        (ApplyTT
                                                         (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                          uu___400)
                                                         @x0)
                                                        @x1)
                                                       @x3))))
                                                   ;; def=Prims.fst(409,36-409,97); use=Pulse.Lib.Spec.AVLTree.fst(345,4-345,10)
                                                   (forall ((@x17 Term))
                                                    (! (implies
                                                      (and
                                                       (HasType @x17 Prims.unit)
                                                       ;; def=Pulse.Lib.Spec.AVLTree.fst(345,11-345,51); use=Pulse.Lib.Spec.AVLTree.fst(345,4-345,10)
                                                       (BoxBool_proj_0
                                                        (Pulse.Lib.Spec.AVLTree.forall_keys
                                                         uu___400
                                                         @x0
                                                         @x15
                                                         (ApplyTT
                                                          (ApplyTT
                                                           (ApplyTT
                                                            (Pulse.Lib.Spec.AVLTree.key_right@tok
                                                             uu___400)
                                                            @x0)
                                                           @x1)
                                                          @x3))))
                                                      ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(345,4-345,10)
                                                      (Valid
                                                       ;; def=Prims.fst(409,83-409,96); use=Pulse.Lib.Spec.AVLTree.fst(345,4-345,10)
                                                       (ApplyTT @x4 @x17)))
                                                     :qid @query.16))))
                                                 :qid @query.15))))
                                             :qid @query.14)))
                                          :qid @query.13)))
                                       :qid @query.12))))
                                   :qid @query.11))))
                               :qid @query.10)))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.7)))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4))))
         :qid @query.2))))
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

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rotate_left_right_key_right, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Pulse.Lib.Spec.AVLTree.is_balanced (Universe Term Term) Term)
; Fuel-instrumented function name
(declare-fun Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented (Fuel Universe Term Term) Term)
; Correspondence of recursive function to instrumented version
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_balanced; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19); use=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.is_balanced @u0 @x1 @x2)
     (Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented MaxFuel @u0 @x1 @x2))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_balanced @u0 @x1 @x2))
    :qid @fuel_correspondence_Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented))
  :named @fuel_correspondence_Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_balanced; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19); use=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (=
     (Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
     (Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented ZFuel @u1 @x2 @x3))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid @fuel_irrelevance_Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented))
  :named @fuel_irrelevance_Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented))
; Equation for fuel-instrumented recursive function: Pulse.Lib.Spec.AVLTree.is_balanced
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_balanced; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19); use=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
     (=
      (Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented (SFuel @u0) @u1 @x2 @x3)
      (let ((@lb4 @x3))
       (ite
        (is-Pulse.Lib.Spec.AVLTree.Leaf @lb4)
        (BoxBool true)
        (ite
         (is-Pulse.Lib.Spec.AVLTree.Node @lb4)
         (Prims.op_AmpAmp
          (Prims.op_AmpAmp
           (Prims.op_LessThanOrEqual
            (FStar.Math.Lib.abs
             (Prims.op_Subtraction
              (Pulse.Lib.Spec.AVLTree.height @u1 @x2 (Pulse.Lib.Spec.AVLTree.Node_@right @lb4))
              (Pulse.Lib.Spec.AVLTree.height @u1 @x2 (Pulse.Lib.Spec.AVLTree.Node_@left @lb4))))
            (BoxInt 1))
           (Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented
            @u0
            @u1
            @x2
            (Pulse.Lib.Spec.AVLTree.Node_@right @lb4)))
          (Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented
           @u0
           @u1
           @x2
           (Pulse.Lib.Spec.AVLTree.Node_@left @lb4)))
         Tm_unit)))))
    :weight 0
    :pattern ((Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented (SFuel @u0) @u1 @x2 @x3))
    :qid equation_with_fuel_Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented))
  :named equation_with_fuel_Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented))
; Typing correspondence of token to term
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_balanced; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19); use=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (implies
     (and (HasType @x2 (Tm_type @u1)) (HasType @x3 (Pulse.Lib.Spec.AVLTree.tree @u1 @x2)))
     (HasType (Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented @u0 @u1 @x2 @x3) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented @u0 @u1 @x2 @x3))
    :qid token_correspondence_Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented))
  :named token_correspondence_Pulse.Lib.Spec.AVLTree.is_balanced.fuel_instrumented))
; free var typing
;;; Fact-ids: Name Pulse.Lib.Spec.AVLTree.is_balanced; Namespace Pulse.Lib.Spec.AVLTree
(assert
 (! ;; def=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19); use=Pulse.Lib.Spec.AVLTree.fst(158,8-158,19)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and (HasType @x1 (Tm_type @u0)) (HasType @x2 (Pulse.Lib.Spec.AVLTree.tree @u0 @x1)))
     (HasType (Pulse.Lib.Spec.AVLTree.is_balanced @u0 @x1 @x2) Prims.bool))
    :pattern ((Pulse.Lib.Spec.AVLTree.is_balanced @u0 @x1 @x2))
    :qid typing_Pulse.Lib.Spec.AVLTree.is_balanced))
  :named typing_Pulse.Lib.Spec.AVLTree.is_balanced))
(push) ;; push{1
; universe local constant
(declare-fun uu___434 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (a: Type) (x: Pulse.Lib.Spec.AVLTree.tree a).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post (Pulse.Lib.Spec.AVLTree.tree a)).
;     (forall (x: Pulse.Lib.Spec.AVLTree.tree a). {:pattern Prims.guard_free (k x)} k x) ==>
;     (~(Leaf? x) /\ ~(Node? x) ==> Prims.l_False) /\
;     (~(Leaf? x) ==>
;       (forall (b: a) (b: Pulse.Lib.Spec.AVLTree.tree a) (b: Pulse.Lib.Spec.AVLTree.tree a).
;           x == Pulse.Lib.Spec.AVLTree.Node b b b ==>
;           (forall (k: Prims.pure_post (Pulse.Lib.Spec.AVLTree.tree a)).
;               (forall (x: Pulse.Lib.Spec.AVLTree.tree a). {:pattern Prims.guard_free (k x)} k x) ==>
;               ~(Pulse.Lib.Spec.AVLTree.is_balanced x = true) ==>
;               (forall (b: Prims.bool).
;                   Pulse.Lib.Spec.AVLTree.is_balanced x == b ==>
;                   (forall (k: Prims.pure_post (Pulse.Lib.Spec.AVLTree.tree a)).
;                       (forall (x: Pulse.Lib.Spec.AVLTree.tree a). {:pattern Prims.guard_free (k x)}
;                           k x) ==>
;                       (Pulse.Lib.Spec.AVLTree.height b - Pulse.Lib.Spec.AVLTree.height b > 1 == true ==>
;                         (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                             b == b ==> ~(Node? b) ==> Prims.l_False)) /\
;                       (~(Pulse.Lib.Spec.AVLTree.height b - Pulse.Lib.Spec.AVLTree.height b > 1 =
;                           true) ==>
;                         (forall (b: Prims.bool).
;                             Pulse.Lib.Spec.AVLTree.height b - Pulse.Lib.Spec.AVLTree.height b > 1 ==
;                             b ==>
;                             (forall (k: Prims.pure_post (Pulse.Lib.Spec.AVLTree.tree a)).
;                                 (forall (x: Pulse.Lib.Spec.AVLTree.tree a).
;                                     {:pattern Prims.guard_free (k x)}
;                                     k x) ==>
;                                 Pulse.Lib.Spec.AVLTree.height b - Pulse.Lib.Spec.AVLTree.height b <
;                                 -1 ==
;                                 true ==>
;                                 (forall (b: Pulse.Lib.Spec.AVLTree.tree a).
;                                     b == b ==> ~(Node? b) ==> Prims.l_False)))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let rebalance_avl’
(push) ;; push{0
; <fuel='1' ifuel='1'>
;;; Fact-ids: 
(assert (! (= MaxFuel (SFuel ZFuel)) :named @MaxFuel_assumption))
;;; Fact-ids: 
(assert (! (= MaxIFuel (SFuel ZFuel)) :named @MaxIFuel_assumption))
; query
;;; Fact-ids: 
(assert
 (! (not
   (forall ((@x0 Term) (@x1 Term))
    (! (implies
      (and (HasType @x0 (Tm_type uu___434)) (HasType @x1 (Pulse.Lib.Spec.AVLTree.tree uu___434 @x0)))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType @x2 (Prims.pure_post uu___434 (Pulse.Lib.Spec.AVLTree.tree uu___434 @x0)))
          ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
         (and
          (implies
           ;; def=Pulse.Lib.Spec.AVLTree.fst(350,30-350,31); use=Pulse.Lib.Spec.AVLTree.fst(351,10-351,11)
           (and
            ;; def=Pulse.Lib.Spec.AVLTree.fst(350,30-350,31); use=Pulse.Lib.Spec.AVLTree.fst(351,10-351,11)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(350,30-350,31); use=Pulse.Lib.Spec.AVLTree.fst(351,10-351,11)
             (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Leaf uu___434 @x0 @x1)))
            ;; def=Pulse.Lib.Spec.AVLTree.fst(350,30-350,31); use=Pulse.Lib.Spec.AVLTree.fst(351,10-351,11)
            (not
             ;; def=Pulse.Lib.Spec.AVLTree.fst(350,30-350,31); use=Pulse.Lib.Spec.AVLTree.fst(351,10-351,11)
             (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___434 @x0 @x1))))
           label_1)
          (implies
           ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
           (not
            ;; def=Pulse.Lib.Spec.AVLTree.fst(350,30-350,31); use=Pulse.Lib.Spec.AVLTree.fst(351,10-351,11)
            (BoxBool_proj_0 (Pulse.Lib.Spec.AVLTree.uu___is_Leaf uu___434 @x0 @x1)))
           ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
           (forall ((@x3 Term))
            (! (implies
              (HasType @x3 @x0)
              ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
              (forall ((@x4 Term))
               (! (implies
                 (HasType @x4 (Pulse.Lib.Spec.AVLTree.tree uu___434 @x0))
                 ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 (Pulse.Lib.Spec.AVLTree.tree uu___434 @x0))
                     ;; def=Pulse.Lib.Spec.AVLTree.fst(350,30-353,26); use=Pulse.Lib.Spec.AVLTree.fst(351,10-353,26)
                     (= @x1 (Pulse.Lib.Spec.AVLTree.Node uu___434 @x0 @x3 @x4 @x5)))
                    (forall ((@x6 Term))
                     (! (implies
                       (and
                        (HasType
                         @x6
                         (Prims.pure_post uu___434 (Pulse.Lib.Spec.AVLTree.tree uu___434 @x0)))
                        ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                        (forall ((@x7 Term))
                         (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                          (Valid
                           ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                           (ApplyTT @x6 @x7))
                          :pattern ((ApplyTT @x6 @x7))
                          :qid @query.7))
                        ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                        (not
                         ;; def=Pulse.Lib.Spec.AVLTree.fst(355,9-355,22); use=Pulse.Lib.Spec.AVLTree.fst(355,9-355,22)
                         (= (Pulse.Lib.Spec.AVLTree.is_balanced uu___434 @x0 @x1) (BoxBool true))))
                       ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                       (forall ((@x7 Term))
                        (! (implies
                          (and
                           (HasType @x7 Prims.bool)
                           ;; def=Pulse.Lib.Spec.AVLTree.fst(355,9-384,7); use=Pulse.Lib.Spec.AVLTree.fst(355,9-384,7)
                           (= (Pulse.Lib.Spec.AVLTree.is_balanced uu___434 @x0 @x1) @x7))
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType
                               @x8
                               (Prims.pure_post uu___434 (Pulse.Lib.Spec.AVLTree.tree uu___434 @x0)))
                              ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                              (forall ((@x9 Term))
                               (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                                (Valid
                                 ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                                 (ApplyTT @x8 @x9))
                                :pattern ((ApplyTT @x8 @x9))
                                :qid @query.10)))
                             ;; def=Prims.fst(355,2-355,39); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                             (and
                              (implies
                               ;; def=Pulse.Lib.Spec.AVLTree.fst(358,11-358,41); use=Pulse.Lib.Spec.AVLTree.fst(358,11-358,41)
                               (=
                                (Prims.op_GreaterThan
                                 (Prims.op_Subtraction
                                  (Pulse.Lib.Spec.AVLTree.height uu___434 @x0 @x4)
                                  (Pulse.Lib.Spec.AVLTree.height uu___434 @x0 @x5))
                                 (BoxInt 1))
                                (BoxBool true))
                               ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                               (forall ((@x9 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 (Pulse.Lib.Spec.AVLTree.tree uu___434 @x0))
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(353,16-359,37); use=Pulse.Lib.Spec.AVLTree.fst(359,14-359,44)
                                   (= @x4 @x9)
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(359,14-359,37); use=Pulse.Lib.Spec.AVLTree.fst(359,14-359,37)
                                   (not
                                    ;; def=Pulse.Lib.Spec.AVLTree.fst(359,14-359,37); use=Pulse.Lib.Spec.AVLTree.fst(359,14-359,37)
                                    (BoxBool_proj_0
                                     (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___434 @x0 @x9))))
                                  label_2)
                                 :qid @query.11)))
                              (implies
                               ;; def=Prims.fst(355,19-355,21); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                               (not
                                ;; def=Pulse.Lib.Spec.AVLTree.fst(358,11-358,41); use=Pulse.Lib.Spec.AVLTree.fst(358,11-358,41)
                                (=
                                 (Prims.op_GreaterThan
                                  (Prims.op_Subtraction
                                   (Pulse.Lib.Spec.AVLTree.height uu___434 @x0 @x4)
                                   (Pulse.Lib.Spec.AVLTree.height uu___434 @x0 @x5))
                                  (BoxInt 1))
                                 (BoxBool true)))
                               ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                               (forall ((@x9 Term))
                                (! (implies
                                  (and
                                   (HasType @x9 Prims.bool)
                                   ;; def=Pulse.Lib.Spec.AVLTree.fst(358,11-383,9); use=Pulse.Lib.Spec.AVLTree.fst(358,11-383,9)
                                   (=
                                    (Prims.op_GreaterThan
                                     (Prims.op_Subtraction
                                      (Pulse.Lib.Spec.AVLTree.height uu___434 @x0 @x4)
                                      (Pulse.Lib.Spec.AVLTree.height uu___434 @x0 @x5))
                                     (BoxInt 1))
                                    @x9))
                                  (forall ((@x10 Term))
                                   (! (implies
                                     (and
                                      (HasType
                                       @x10
                                       (Prims.pure_post
                                        uu___434
                                        (Pulse.Lib.Spec.AVLTree.tree uu___434 @x0)))
                                      ;; def=Prims.fst(368,29-368,90); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                                      (forall ((@x11 Term))
                                       (! ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                                        (Valid
                                         ;; def=Prims.fst(368,86-368,89); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                                         (ApplyTT @x10 @x11))
                                        :pattern ((ApplyTT @x10 @x11))
                                        :qid @query.14))
                                      ;; def=Pulse.Lib.Spec.AVLTree.fst(370,18-370,49); use=Pulse.Lib.Spec.AVLTree.fst(370,18-370,49)
                                      (=
                                       (Prims.op_LessThan
                                        (Prims.op_Subtraction
                                         (Pulse.Lib.Spec.AVLTree.height uu___434 @x0 @x4)
                                         (Pulse.Lib.Spec.AVLTree.height uu___434 @x0 @x5))
                                        (BoxInt -1))
                                       (BoxBool true)))
                                     ;; def=Prims.fst(381,28-381,49); use=Pulse.Lib.Spec.AVLTree.fst(351,4-384,7)
                                     (forall ((@x11 Term))
                                      (! (implies
                                        (and
                                         (HasType @x11 (Pulse.Lib.Spec.AVLTree.tree uu___434 @x0))
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(353,21-371,37); use=Pulse.Lib.Spec.AVLTree.fst(371,14-371,45)
                                         (= @x5 @x11)
                                         ;; def=Pulse.Lib.Spec.AVLTree.fst(371,14-371,37); use=Pulse.Lib.Spec.AVLTree.fst(371,14-371,37)
                                         (not
                                          ;; def=Pulse.Lib.Spec.AVLTree.fst(371,14-371,37); use=Pulse.Lib.Spec.AVLTree.fst(371,14-371,37)
                                          (BoxBool_proj_0
                                           (Pulse.Lib.Spec.AVLTree.uu___is_Node uu___434 @x0 @x11))))
                                        label_3)
                                       :qid @query.15)))
                                    :qid @query.13)))
                                 :qid @query.12)))))
                            :qid @query.9)))
                         :qid @query.8)))
                      :qid @query.6)))
                   :qid @query.5)))
                :qid @query.4)))
             :qid @query.3)))))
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
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (Pulse.Lib.Spec.AVLTree.rebalance_avl, 1)
; STATUS: unsat
