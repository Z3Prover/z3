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
(declare-fun FStar.Integers.Signed (Term) Term)
; Projector
(declare-fun FStar.Integers.Signed_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Integers.Unsigned (Term) Term)
; Projector
(declare-fun FStar.Integers.Unsigned_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Integers.W128 () Term)
; data constructor proxy: FStar.Integers.W128
(declare-fun FStar.Integers.W128@tok () Term)
; Constructor
(declare-fun FStar.Integers.W16 () Term)
; data constructor proxy: FStar.Integers.W16
(declare-fun FStar.Integers.W16@tok () Term)
; Constructor
(declare-fun FStar.Integers.W32 () Term)
; data constructor proxy: FStar.Integers.W32
(declare-fun FStar.Integers.W32@tok () Term)
; Constructor
(declare-fun FStar.Integers.W64 () Term)
; data constructor proxy: FStar.Integers.W64
(declare-fun FStar.Integers.W64@tok () Term)
; Constructor
(declare-fun FStar.Integers.W8 () Term)
; data constructor proxy: FStar.Integers.W8
(declare-fun FStar.Integers.W8@tok () Term)
; Constructor
(declare-fun FStar.Integers.Winfinite () Term)
; data constructor proxy: FStar.Integers.Winfinite
(declare-fun FStar.Integers.Winfinite@tok () Term)
(declare-fun FStar.Integers.fixed_width () Term)
; Constructor
(declare-fun FStar.Integers.signed_width () Term)
; Constructor
(declare-fun FStar.Integers.width () Term)
(declare-fun FStar.Integers.width_of_sw (Term) Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.unit () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
(declare-fun Tm_refine_d12d61266a2f2128b6a00b00566f8446 () Term)
; Discriminator definition
(define-fun is-FStar.Integers.Signed ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 143)
  (= __@x0 (FStar.Integers.Signed (FStar.Integers.Signed_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Integers.Unsigned ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 148)
  (= __@x0 (FStar.Integers.Unsigned (FStar.Integers.Unsigned_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Integers.W128 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 117) (= __@x0 FStar.Integers.W128)))
; Discriminator definition
(define-fun is-FStar.Integers.W16 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 111) (= __@x0 FStar.Integers.W16)))
; Discriminator definition
(define-fun is-FStar.Integers.W32 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 113) (= __@x0 FStar.Integers.W32)))
; Discriminator definition
(define-fun is-FStar.Integers.W64 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 115) (= __@x0 FStar.Integers.W64)))
; Discriminator definition
(define-fun is-FStar.Integers.W8 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 109) (= __@x0 FStar.Integers.W8)))
; Discriminator definition
(define-fun is-FStar.Integers.Winfinite ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 119) (= __@x0 FStar.Integers.Winfinite)))
; Assumption: FStar.Integers.signed_width__uu___haseq
;;; Fact-ids: Name FStar.Integers.signed_width__uu___haseq; Namespace FStar.Integers
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Integers.signed_width))
  :named assumption_FStar.Integers.signed_width__uu___haseq))
; Assumption: FStar.Integers.width__uu___haseq
;;; Fact-ids: Name FStar.Integers.width__uu___haseq; Namespace FStar.Integers
(assert
 (! (Valid (Prims.hasEq U_zero FStar.Integers.width))
  :named assumption_FStar.Integers.width__uu___haseq))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@x0 Term))
   (! (= 143 (Term_constr_id (FStar.Integers.Signed @x0)))
    :pattern ((FStar.Integers.Signed @x0))
    :qid constructor_distinct_FStar.Integers.Signed))
  :named constructor_distinct_FStar.Integers.Signed))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@x0 Term))
   (! (= 148 (Term_constr_id (FStar.Integers.Unsigned @x0)))
    :pattern ((FStar.Integers.Unsigned @x0))
    :qid constructor_distinct_FStar.Integers.Unsigned))
  :named constructor_distinct_FStar.Integers.Unsigned))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 117 (Term_constr_id FStar.Integers.W128)) :named constructor_distinct_FStar.Integers.W128))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 111 (Term_constr_id FStar.Integers.W16)) :named constructor_distinct_FStar.Integers.W16))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 113 (Term_constr_id FStar.Integers.W32)) :named constructor_distinct_FStar.Integers.W32))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 115 (Term_constr_id FStar.Integers.W64)) :named constructor_distinct_FStar.Integers.W64))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 109 (Term_constr_id FStar.Integers.W8)) :named constructor_distinct_FStar.Integers.W8))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 119 (Term_constr_id FStar.Integers.Winfinite))
  :named constructor_distinct_FStar.Integers.Winfinite))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! (= 137 (Term_constr_id FStar.Integers.signed_width))
  :named constructor_distinct_FStar.Integers.signed_width))
; Constructor distinct
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= 103 (Term_constr_id FStar.Integers.width)) :named constructor_distinct_FStar.Integers.width))
; Constructor distinct
;;; Fact-ids: Name Prims.unit; Namespace Prims
(assert
 (! (= 125 (Term_constr_id Prims.unit)) :named constructor_distinct_Prims.unit))
; data constructor typing elim
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width)
     (HasTypeFuel @u0 @x1 FStar.Integers.width))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :qid data_elim_FStar.Integers.Signed))
  :named data_elim_FStar.Integers.Signed))
; data constructor typing elim
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width)
     (HasTypeFuel @u0 @x1 FStar.Integers.fixed_width))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :qid data_elim_FStar.Integers.Unsigned))
  :named data_elim_FStar.Integers.Unsigned))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Integers.width)
     (HasTypeFuel @u0 (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :pattern ((HasTypeFuel @u0 (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :qid data_typing_intro_FStar.Integers.Signed@tok))
  :named data_typing_intro_FStar.Integers.Signed@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Integers.fixed_width)
     (HasTypeFuel @u0 (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :pattern ((HasTypeFuel @u0 (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :qid data_typing_intro_FStar.Integers.Unsigned@tok))
  :named data_typing_intro_FStar.Integers.Unsigned@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(31,4-31,8); use=FStar.Integers.fst(31,4-31,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.W128 FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.W128 FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.W128@tok))
  :named data_typing_intro_FStar.Integers.W128@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(28,4-28,7); use=FStar.Integers.fst(28,4-28,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.W16 FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.W16 FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.W16@tok))
  :named data_typing_intro_FStar.Integers.W16@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(29,4-29,7); use=FStar.Integers.fst(29,4-29,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.W32 FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.W32 FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.W32@tok))
  :named data_typing_intro_FStar.Integers.W32@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(30,4-30,7); use=FStar.Integers.fst(30,4-30,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.W64 FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.W64 FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.W64@tok))
  :named data_typing_intro_FStar.Integers.W64@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(27,4-27,6); use=FStar.Integers.fst(27,4-27,6)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.W8 FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.W8 FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.W8@tok))
  :named data_typing_intro_FStar.Integers.W8@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(32,4-32,13); use=FStar.Integers.fst(32,4-32,13)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Integers.Winfinite FStar.Integers.width)
    :pattern ((HasTypeFuel @u0 FStar.Integers.Winfinite FStar.Integers.width))
    :qid data_typing_intro_FStar.Integers.Winfinite@tok))
  :named data_typing_intro_FStar.Integers.Winfinite@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.W128@tok FStar.Integers.W128) :named equality_tok_FStar.Integers.W128@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.W16@tok FStar.Integers.W16) :named equality_tok_FStar.Integers.W16@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.W32@tok FStar.Integers.W32) :named equality_tok_FStar.Integers.W32@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.W64@tok FStar.Integers.W64) :named equality_tok_FStar.Integers.W64@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.W8@tok FStar.Integers.W8) :named equality_tok_FStar.Integers.W8@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.Winfinite@tok FStar.Integers.Winfinite)
  :named equality_tok_FStar.Integers.Winfinite@tok))
; Equation for FStar.Integers.fixed_width
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! (= FStar.Integers.fixed_width Tm_refine_d12d61266a2f2128b6a00b00566f8446)
  :named equation_FStar.Integers.fixed_width))
; Equation for FStar.Integers.width_of_sw
;;; Fact-ids: Name FStar.Integers.width_of_sw; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(55,4-55,15); use=FStar.Integers.fst(55,4-55,15)
  (forall ((@x0 Term))
   (! (=
     (FStar.Integers.width_of_sw @x0)
     (let ((@lb1 @x0))
      (ite
       (is-FStar.Integers.Signed @lb1)
       (FStar.Integers.Signed_@_0 @lb1)
       (ite (is-FStar.Integers.Unsigned @lb1) (FStar.Integers.Unsigned_@_0 @lb1) Tm_unit))))
    :pattern ((FStar.Integers.width_of_sw @x0))
    :qid equation_FStar.Integers.width_of_sw))
  :named equation_FStar.Integers.width_of_sw))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; inversion axiom
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(50,5-50,17); use=FStar.Integers.fst(50,5-50,17)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Integers.signed_width)
     (or (is-FStar.Integers.Signed @x1) (is-FStar.Integers.Unsigned @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Integers.signed_width))
    :qid fuel_guarded_inversion_FStar.Integers.signed_width))
  :named fuel_guarded_inversion_FStar.Integers.signed_width))
; inversion axiom
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(26,5-26,10); use=FStar.Integers.fst(26,5-26,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Integers.width)
     (or
      (is-FStar.Integers.W8 @x1)
      (is-FStar.Integers.W16 @x1)
      (is-FStar.Integers.W32 @x1)
      (is-FStar.Integers.W64 @x1)
      (is-FStar.Integers.W128 @x1)
      (is-FStar.Integers.Winfinite @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Integers.width))
    :qid fuel_guarded_inversion_FStar.Integers.width))
  :named fuel_guarded_inversion_FStar.Integers.width))
; function token typing
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.fixed_width (Tm_type U_zero))
  :named function_token_typing_FStar.Integers.fixed_width))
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
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
; haseq for Tm_refine_d12d61266a2f2128b6a00b00566f8446
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_d12d61266a2f2128b6a00b00566f8446))
   (Valid (Prims.hasEq U_zero FStar.Integers.width)))
  :named haseqTm_refine_d12d61266a2f2128b6a00b00566f8446))
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.signed_width (Tm_type U_zero))
  :named kinding_FStar.Integers.signed_width@tok))
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.width (Tm_type U_zero)) :named kinding_FStar.Integers.width@tok))
; Projection inverse
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.Signed_@_0 (FStar.Integers.Signed @x0)) @x0)
    :pattern ((FStar.Integers.Signed @x0))
    :qid projection_inverse_FStar.Integers.Signed_@_0))
  :named projection_inverse_FStar.Integers.Signed_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.Unsigned_@_0 (FStar.Integers.Unsigned @x0)) @x0)
    :pattern ((FStar.Integers.Unsigned @x0))
    :qid projection_inverse_FStar.Integers.Unsigned_@_0))
  :named projection_inverse_FStar.Integers.Unsigned_@_0))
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
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(43,18-43,41); use=FStar.Integers.fst(43,18-43,41)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_d12d61266a2f2128b6a00b00566f8446)
     (and
      (HasTypeFuel @u0 @x1 FStar.Integers.width)
      ;; def=FStar.Integers.fst(43,26-43,40); use=FStar.Integers.fst(43,26-43,40)
      (not (= @x1 FStar.Integers.Winfinite@tok))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_d12d61266a2f2128b6a00b00566f8446))
    :qid refinement_interpretation_Tm_refine_d12d61266a2f2128b6a00b00566f8446))
  :named refinement_interpretation_Tm_refine_d12d61266a2f2128b6a00b00566f8446))
; refinement kinding
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (HasType Tm_refine_9d6af3f3535473623f7aec2f0501897f (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_9d6af3f3535473623f7aec2f0501897f))
; refinement kinding
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! (HasType Tm_refine_d12d61266a2f2128b6a00b00566f8446 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_d12d61266a2f2128b6a00b00566f8446))
; subterm ordering
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(51,4-51,10); use=FStar.Integers.fst(51,4-51,10)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Integers.Signed @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Signed @x1) FStar.Integers.signed_width))
    :qid subterm_ordering_FStar.Integers.Signed))
  :named subterm_ordering_FStar.Integers.Signed))
; subterm ordering
;;; Fact-ids: Name FStar.Integers.signed_width; Namespace FStar.Integers; Name FStar.Integers.Signed; Namespace FStar.Integers; Name FStar.Integers.Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Integers.Unsigned @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Integers.Unsigned @x1) FStar.Integers.signed_width))
    :qid subterm_ordering_FStar.Integers.Unsigned))
  :named subterm_ordering_FStar.Integers.Unsigned))
; free var typing
;;; Fact-ids: Name FStar.Integers.fixed_width; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.fixed_width (Tm_type U_zero)) :named typing_FStar.Integers.fixed_width))
; free var typing
;;; Fact-ids: Name FStar.Integers.width_of_sw; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(55,4-55,15); use=FStar.Integers.fst(55,4-55,15)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.signed_width)
     (HasType (FStar.Integers.width_of_sw @x0) FStar.Integers.width))
    :pattern ((FStar.Integers.width_of_sw @x0))
    :qid typing_FStar.Integers.width_of_sw))
  :named typing_FStar.Integers.width_of_sw))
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
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.W128@tok FStar.Integers.width) :named typing_tok_FStar.Integers.W128@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.W16@tok FStar.Integers.width) :named typing_tok_FStar.Integers.W16@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.W32@tok FStar.Integers.width) :named typing_tok_FStar.Integers.W32@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.W64@tok FStar.Integers.width) :named typing_tok_FStar.Integers.W64@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.W8@tok FStar.Integers.width) :named typing_tok_FStar.Integers.W8@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Integers.width; Namespace FStar.Integers; Name FStar.Integers.W8; Namespace FStar.Integers; Name FStar.Integers.W16; Namespace FStar.Integers; Name FStar.Integers.W32; Namespace FStar.Integers; Name FStar.Integers.W64; Namespace FStar.Integers; Name FStar.Integers.W128; Namespace FStar.Integers; Name FStar.Integers.Winfinite; Namespace FStar.Integers
(assert
 (! (HasType FStar.Integers.Winfinite@tok FStar.Integers.width)
  :named typing_tok_FStar.Integers.Winfinite@tok))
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
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (s: FStar.Integers.signed_width).
;   Prims.hasEq FStar.Integers.width /\
;   (FStar.Integers.width_of_sw s <> FStar.Integers.Winfinite ==> Prims.hasEq FStar.Integers.width)
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let sw’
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
      (HasType @x0 FStar.Integers.signed_width)
      ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fsti(32,24-33,30)
      (and
       ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(32,24-32,35)
       (or
        label_1
        ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(32,24-32,35)
        (Valid
         ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(32,24-32,35)
         (Prims.hasEq U_zero FStar.Integers.width)))
       (implies
        ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(32,24-32,50)
        (not (= (FStar.Integers.width_of_sw @x0) FStar.Integers.Winfinite@tok))
        ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(33,26-33,30)
        (or
         label_2
         ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(33,26-33,30)
         (Valid
          ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(33,26-33,30)
          (Prims.hasEq U_zero FStar.Integers.width))))))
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

; QUERY ID: (FStar.ConstantTime.Integers.sw, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ConstantTime.Integers.hide (Universe Term Term Term Term) Term)
(declare-fun FStar.ConstantTime.Integers.reveal (Universe Term Term Term Term) Term)
(declare-fun FStar.ConstantTime.Integers.secret_int (Universe Term Term Term) Term)
(declare-fun FStar.ConstantTime.Integers.sw () Term)
(declare-fun FStar.Ghost.erased (Universe Term) Term)
(declare-fun FStar.Ghost.hide (Universe Term Term) Term)
(declare-fun FStar.Ghost.reveal (Universe Term Term) Term)
; Constructor
(declare-fun FStar.IFC.SemiLattice (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.IFC.SemiLattice_@0 (Term) Universe)
; Projector
(declare-fun FStar.IFC.SemiLattice_@carrier (Term) Term)
; Projector
(declare-fun FStar.IFC.SemiLattice_@lub (Term) Term)
; Projector
(declare-fun FStar.IFC.SemiLattice_@top (Term) Term)
(declare-fun FStar.IFC.__proj__SemiLattice__item__carrier (Universe Term) Term)
(declare-fun FStar.IFC.associative (Universe Term Term) Term)
(declare-fun FStar.IFC.commutative (Universe Term Term) Term)
(declare-fun FStar.IFC.hide (Universe Universe Term Term Term Term) Term)
(declare-fun FStar.IFC.idempotent (Universe Term Term) Term)
(declare-fun FStar.IFC.lattice_element (Universe Term) Term)
(declare-fun FStar.IFC.protected (Universe Universe Term Term Term) Term)
(declare-fun FStar.IFC.reveal (Universe Universe Term Term Term Term) Term)
; Constructor
(declare-fun FStar.IFC.semilattice (Universe) Term)
(declare-fun FStar.IFC.sl (Universe) Term)
(declare-fun FStar.Int.fits (Term Term) Term)
(declare-fun FStar.Int.int_t (Term) Term)
(declare-fun FStar.Int.max_int (Term) Term)
(declare-fun FStar.Int.min_int (Term) Term)
(declare-fun FStar.Int.size (Term Term) Term)
(declare-fun FStar.Int128.int_to_t (Term) Term)
(declare-fun FStar.Int128.t (Dummy_sort) Term)
(declare-fun FStar.Int128.v (Term) Term)
(declare-fun FStar.Int16.int_to_t (Term) Term)
(declare-fun FStar.Int16.t (Dummy_sort) Term)
(declare-fun FStar.Int16.v (Term) Term)
(declare-fun FStar.Int32.int_to_t (Term) Term)
(declare-fun FStar.Int32.t (Dummy_sort) Term)
(declare-fun FStar.Int32.v (Term) Term)
(declare-fun FStar.Int64.int_to_t (Term) Term)
(declare-fun FStar.Int64.t (Dummy_sort) Term)
(declare-fun FStar.Int64.v (Term) Term)
(declare-fun FStar.Int8.int_to_t (Term) Term)
(declare-fun FStar.Int8.t (Dummy_sort) Term)
(declare-fun FStar.Int8.v (Term) Term)
(declare-fun FStar.Integers.int_t (Term) Term)
(declare-fun FStar.Integers.nat_of_width (Term) Term)
(declare-fun FStar.Integers.u (Term Term) Term)
(declare-fun FStar.Integers.v (Term Term) Term)
(declare-fun FStar.Integers.within_bounds_ (Term Term) Term)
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
; Constructor
(declare-fun FStar.Pervasives.Native.option (Universe Term) Term)
; token
(declare-fun FStar.Pervasives.Native.option@tok (Universe) Term)
(declare-fun FStar.Pervasives.Native.uu___is_None (Universe Term Term) Term)
(declare-fun FStar.Pervasives.Native.uu___is_Some (Universe Term Term) Term)
(declare-fun FStar.UInt.fits (Term Term) Term)
(declare-fun FStar.UInt.max_int (Term) Term)
(declare-fun FStar.UInt.min_int (Term) Term)
(declare-fun FStar.UInt.size (Term Term) Term)
(declare-fun FStar.UInt.uint_t (Term) Term)
(declare-fun FStar.UInt128.n (Dummy_sort) Term)
(declare-fun FStar.UInt128.t (Dummy_sort) Term)
(declare-fun FStar.UInt128.uint_to_t (Term) Term)
(declare-fun FStar.UInt128.v (Term) Term)
(declare-fun FStar.UInt16.t (Dummy_sort) Term)
(declare-fun FStar.UInt16.uint_to_t (Term) Term)
(declare-fun FStar.UInt16.v (Term) Term)
(declare-fun FStar.UInt32.t (Dummy_sort) Term)
(declare-fun FStar.UInt32.uint_to_t (Term) Term)
(declare-fun FStar.UInt32.v (Term) Term)
(declare-fun FStar.UInt64.t (Dummy_sort) Term)
(declare-fun FStar.UInt64.uint_to_t (Term) Term)
(declare-fun FStar.UInt64.v (Term) Term)
(declare-fun FStar.UInt8.t (Dummy_sort) Term)
(declare-fun FStar.UInt8.uint_to_t (Term) Term)
(declare-fun FStar.UInt8.v (Term) Term)
(declare-fun Prims.b2t (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eq2 (Universe Term Term Term) Term)
(declare-fun Prims.int () Term)
(declare-fun Prims.l_Forall (Universe Term Term) Term)
(declare-fun Prims.l_True () Term)
(declare-fun Prims.nat () Term)
(declare-fun Prims.op_AmpAmp (Term Term) Term)
(declare-fun Prims.op_LessThanOrEqual (Term Term) Term)
(declare-fun Prims.op_Minus (Term) Term)
(declare-fun Prims.op_Star (Term Term) Term)
(declare-fun Prims.op_Subtraction (Term Term) Term)
(declare-fun Prims.pos () Term)
(declare-fun Prims.pow2 (Term) Term)
; Fuel-instrumented function name
(declare-fun Prims.pow2.fuel_instrumented (Fuel Term) Term)
(declare-fun Tm_abs_05431aabec0e0df0542bb859ffa7b48e (Term Universe Term Term) Term)
(declare-fun Tm_abs_6f638d66e8e936f7df8061da26416397 (Term Universe Term) Term)
(declare-fun Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 (Term Universe Term Term) Term)
(declare-fun Tm_abs_aae8e44e94204ab25237f29d76e45f99 (Term Universe Term) Term)
(declare-fun Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 (Term Universe Term Term Term) Term)
(declare-fun Tm_abs_da729e4fae31bc411d2d9a03e4540e23 (Term Universe Term) Term)
; _: a -> _: a -> a
(declare-fun Tm_arrow_d64d4275ed8e577d65d5c1671754751b (Term Universe) Term)
; _: a -> Prims.GTot prop
(declare-fun Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 (Term Universe) Term)
(declare-fun Tm_refine_0b3002bc3dc72f8010903870137438f8 (Universe Term) Term)
(declare-fun Tm_refine_0ea1fba779ad5718e28476faeef94d56 (Term) Term)
(declare-fun Tm_refine_1c542551ece6a20679e1a0f39d22881b (Term) Term)
(declare-fun Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb (Term Term) Term)
(declare-fun Tm_refine_20b9727bfb368ca1ad6e64242df43812 (Term) Term)
(declare-fun Tm_refine_25c72d704900d626b30894312c325451 (Term) Term)
(declare-fun Tm_refine_3d5525dd50da96925771e0566aa2cb99 (Term) Term)
(declare-fun Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 (Term) Term)
(declare-fun Tm_refine_542f9d4f129664613f2483a6c88bc7c2 () Term)
(declare-fun Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 (Term) Term)
(declare-fun Tm_refine_627483b23b11d5a071fe1ff3a43454b1 (Term) Term)
(declare-fun Tm_refine_627e9f1cc724efa294bbc10092665eb4 (Term) Term)
(declare-fun Tm_refine_774ba3f728d91ead8ef40be66c9802e5 () Term)
(declare-fun Tm_refine_c156ecc6eab05d1687a383ef171435eb (Term) Term)
(declare-fun Tm_refine_c4143e90309307eaf17156a5cc6d7525 () Term)
(declare-fun Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b (Term) Term)
(declare-fun Tm_refine_f13070840248fced9d9d60d77bdae3ec (Term) Term)
(declare-fun Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 (Term) Term)
; Discriminator definition
(define-fun is-FStar.IFC.SemiLattice ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 146)
  (=
   __@x0
   (FStar.IFC.SemiLattice
    (FStar.IFC.SemiLattice_@0 __@x0)
    (FStar.IFC.SemiLattice_@carrier __@x0)
    (FStar.IFC.SemiLattice_@top __@x0)
    (FStar.IFC.SemiLattice_@lub __@x0)))))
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
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (= (Prims.pow2 @x0) (Prims.pow2.fuel_instrumented MaxFuel @x0))
    :pattern ((Prims.pow2 @x0))
    :qid @fuel_correspondence_Prims.pow2.fuel_instrumented))
  :named @fuel_correspondence_Prims.pow2.fuel_instrumented))
; Fuel irrelevance
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (= (Prims.pow2.fuel_instrumented (SFuel @u0) @x1) (Prims.pow2.fuel_instrumented ZFuel @x1))
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid @fuel_irrelevance_Prims.pow2.fuel_instrumented))
  :named @fuel_irrelevance_Prims.pow2.fuel_instrumented))
; interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,17-40,18); use=FStar.IFC.fsti(40,24-40,35)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2))
     (and
      ;; def=FStar.IFC.fsti(40,17-40,18); use=FStar.IFC.fsti(40,24-40,35)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and (HasType @x3 @x1) (HasType @x4 @x1))
         (HasType (ApplyTT (ApplyTT @x0 @x3) @x4) @x1))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.IFC_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.1))
      (IsTotFun @x0)
      ;; def=FStar.IFC.fsti(40,17-40,18); use=FStar.IFC.fsti(40,24-40,35)
      (forall ((@x3 Term))
       (! (implies (HasType @x3 @x1) (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.IFC_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u2)))
    :qid FStar.IFC_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named FStar.IFC_interpretation_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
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
;;; Fact-ids: Name FStar.Ghost.erased; Namespace FStar.Ghost
(assert
 (! ;; def=FStar.Ghost.fsti(49,4-49,10); use=FStar.Ghost.fsti(49,4-49,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 103 (Term_constr_id (FStar.Ghost.erased @u0 @x1)))
    :pattern ((FStar.Ghost.erased @u0 @x1))
    :qid constructor_distinct_FStar.Ghost.erased))
  :named constructor_distinct_FStar.Ghost.erased))
; Constructor distinct
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 146 (Term_constr_id (FStar.IFC.SemiLattice @u0 @x1 @x2 @x3)))
    :pattern ((FStar.IFC.SemiLattice @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.IFC.SemiLattice))
  :named constructor_distinct_FStar.IFC.SemiLattice))
; Constructor distinct
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(54,5-54,16); use=FStar.IFC.fsti(54,5-54,16)
  (forall ((@u0 Universe))
   (! (= 137 (Term_constr_id (FStar.IFC.semilattice @u0)))
    :pattern ((FStar.IFC.semilattice @u0))
    :qid constructor_distinct_FStar.IFC.semilattice))
  :named constructor_distinct_FStar.IFC.semilattice))
; Constructor distinct
;;; Fact-ids: Name FStar.Int128.t; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(27,8-27,9); use=FStar.Int128.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int128.t @u0)))
    :pattern ((FStar.Int128.t @u0))
    :qid constructor_distinct_FStar.Int128.t))
  :named constructor_distinct_FStar.Int128.t))
; Constructor distinct
;;; Fact-ids: Name FStar.Int16.t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(27,8-27,9); use=FStar.Int16.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int16.t @u0)))
    :pattern ((FStar.Int16.t @u0))
    :qid constructor_distinct_FStar.Int16.t))
  :named constructor_distinct_FStar.Int16.t))
; Constructor distinct
;;; Fact-ids: Name FStar.Int32.t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(27,8-27,9); use=FStar.Int32.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int32.t @u0)))
    :pattern ((FStar.Int32.t @u0))
    :qid constructor_distinct_FStar.Int32.t))
  :named constructor_distinct_FStar.Int32.t))
; Constructor distinct
;;; Fact-ids: Name FStar.Int64.t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(27,8-27,9); use=FStar.Int64.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int64.t @u0)))
    :pattern ((FStar.Int64.t @u0))
    :qid constructor_distinct_FStar.Int64.t))
  :named constructor_distinct_FStar.Int64.t))
; Constructor distinct
;;; Fact-ids: Name FStar.Int8.t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(27,8-27,9); use=FStar.Int8.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.Int8.t @u0)))
    :pattern ((FStar.Int8.t @u0))
    :qid constructor_distinct_FStar.Int8.t))
  :named constructor_distinct_FStar.Int8.t))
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
;;; Fact-ids: Name FStar.UInt16.t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(47,8-47,9); use=FStar.UInt16.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt16.t @u0)))
    :pattern ((FStar.UInt16.t @u0))
    :qid constructor_distinct_FStar.UInt16.t))
  :named constructor_distinct_FStar.UInt16.t))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt32.t @u0)))
    :pattern ((FStar.UInt32.t @u0))
    :qid constructor_distinct_FStar.UInt32.t))
  :named constructor_distinct_FStar.UInt32.t))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt64.t @u0)))
    :pattern ((FStar.UInt64.t @u0))
    :qid constructor_distinct_FStar.UInt64.t))
  :named constructor_distinct_FStar.UInt64.t))
; Constructor distinct
;;; Fact-ids: Name FStar.UInt8.t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(47,8-47,9); use=FStar.UInt8.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (= 101 (Term_constr_id (FStar.UInt8.t @u0)))
    :pattern ((FStar.UInt8.t @u0))
    :qid constructor_distinct_FStar.UInt8.t))
  :named constructor_distinct_FStar.UInt8.t))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.int; Namespace Prims
(assert
 (! (= 298 (Term_constr_id Prims.int)) :named constructor_distinct_Prims.int))
; data constructor typing elim
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1))
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u1 @x2))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1)))
    :qid data_elim_FStar.IFC.SemiLattice))
  :named data_elim_FStar.IFC.SemiLattice))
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
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (Tm_type @u1))
      (HasTypeFuel @u0 @x3 @x2)
      (HasTypeFuel @u0 @x4 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u1 @x2)))
     (HasTypeFuel @u0 (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1)))
    :pattern ((HasTypeFuel @u0 (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1)))
    :qid data_typing_intro_FStar.IFC.SemiLattice@tok))
  :named data_typing_intro_FStar.IFC.SemiLattice@tok))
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
; Equation for FStar.IFC.associative
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,4-40,15); use=FStar.IFC.fsti(40,4-40,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IFC.associative @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u0 @x2)))
    :pattern ((FStar.IFC.associative @u0 @x1 @x2))
    :qid defn_equation_FStar.IFC.associative))
  :named defn_equation_FStar.IFC.associative))
; Equation for FStar.IFC.commutative
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,4-43,15); use=FStar.IFC.fsti(43,4-43,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IFC.commutative @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2)))
    :pattern ((FStar.IFC.commutative @u0 @x1 @x2))
    :qid defn_equation_FStar.IFC.commutative))
  :named defn_equation_FStar.IFC.commutative))
; Equation for FStar.IFC.idempotent
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,4-46,14); use=FStar.IFC.fsti(46,4-46,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.IFC.idempotent @u0 @x1 @x2)
     (Prims.l_Forall @u0 @x1 (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x1 @u0 @x2)))
    :pattern ((FStar.IFC.idempotent @u0 @x1 @x2))
    :qid defn_equation_FStar.IFC.idempotent))
  :named defn_equation_FStar.IFC.idempotent))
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
; Eq2 interpretation
;;; Fact-ids: Name Prims.eq2; Namespace Prims
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff (= @x2 @x3) (Valid (Prims.eq2 @u0 @x1 @x2 @x3)))
    :pattern ((Prims.eq2 @u0 @x1 @x2 @x3))
    :qid eq2-interp))
  :named eq2-interp))
; Equation for FStar.ConstantTime.Integers.hide
;;; Fact-ids: Name FStar.ConstantTime.Integers.hide; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(46,4-46,8); use=FStar.ConstantTime.Integers.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.ConstantTime.Integers.hide @u0 @x1 @x2 @x3 @x4)
     (FStar.IFC.hide @u0 U_zero @x1 @x2 (FStar.Integers.int_t @x3) (FStar.Integers.u @x3 @x4)))
    :pattern ((FStar.ConstantTime.Integers.hide @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.ConstantTime.Integers.hide))
  :named equation_FStar.ConstantTime.Integers.hide))
; Equation for FStar.ConstantTime.Integers.reveal
;;; Fact-ids: Name FStar.ConstantTime.Integers.reveal; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(38,4-38,10); use=FStar.ConstantTime.Integers.fst(38,4-38,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.ConstantTime.Integers.reveal @u0 @x1 @x2 @x3 @x4)
     (FStar.Integers.v @x3 (FStar.IFC.reveal @u0 U_zero @x1 @x2 (FStar.Integers.int_t @x3) @x4)))
    :pattern ((FStar.ConstantTime.Integers.reveal @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.ConstantTime.Integers.reveal))
  :named equation_FStar.ConstantTime.Integers.reveal))
; Equation for FStar.ConstantTime.Integers.secret_int
;;; Fact-ids: Name FStar.ConstantTime.Integers.secret_int; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(32,4-32,14); use=FStar.ConstantTime.Integers.fst(32,4-32,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3)
     (FStar.IFC.protected @u0 U_zero @x1 @x2 (FStar.Integers.int_t @x3)))
    :pattern ((FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3))
    :qid equation_FStar.ConstantTime.Integers.secret_int))
  :named equation_FStar.ConstantTime.Integers.secret_int))
; Equation for FStar.ConstantTime.Integers.sw
;;; Fact-ids: Name FStar.ConstantTime.Integers.sw; Namespace FStar.ConstantTime.Integers
(assert
 (! (= FStar.ConstantTime.Integers.sw Tm_refine_c4143e90309307eaf17156a5cc6d7525)
  :named equation_FStar.ConstantTime.Integers.sw))
; Equation for FStar.IFC.associative
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,4-40,15); use=FStar.IFC.fsti(40,4-40,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.IFC.associative @u0 @x1 @x2))
     ;; def=FStar.IFC.fsti(40,40-40,80); use=FStar.IFC.fsti(40,40-40,80)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1) (HasType @x5 @x1))
        ;; def=FStar.IFC.fsti(40,54-40,80); use=FStar.IFC.fsti(40,54-40,80)
        (=
         (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)
         (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))))
       :qid equation_FStar.IFC.associative.1)))
    :pattern ((FStar.IFC.associative @u0 @x1 @x2))
    :qid equation_FStar.IFC.associative))
  :named equation_FStar.IFC.associative))
; Equation for FStar.IFC.commutative
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,4-43,15); use=FStar.IFC.fsti(43,4-43,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.IFC.commutative @u0 @x1 @x2))
     ;; def=FStar.IFC.fsti(43,40-43,66); use=FStar.IFC.fsti(43,40-43,66)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.IFC.fsti(43,52-43,66); use=FStar.IFC.fsti(43,52-43,66)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid equation_FStar.IFC.commutative.1)))
    :pattern ((FStar.IFC.commutative @u0 @x1 @x2))
    :qid equation_FStar.IFC.commutative))
  :named equation_FStar.IFC.commutative))
; Equation for FStar.IFC.idempotent
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,4-46,14); use=FStar.IFC.fsti(46,4-46,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (=
     (Valid (FStar.IFC.idempotent @u0 @x1 @x2))
     ;; def=FStar.IFC.fsti(46,39-46,59); use=FStar.IFC.fsti(46,39-46,59)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.IFC.fsti(46,49-46,59); use=FStar.IFC.fsti(46,49-46,59)
        (= (ApplyTT (ApplyTT @x2 @x3) @x3) @x3))
       :qid equation_FStar.IFC.idempotent.1)))
    :pattern ((FStar.IFC.idempotent @u0 @x1 @x2))
    :qid equation_FStar.IFC.idempotent))
  :named equation_FStar.IFC.idempotent))
; Equation for FStar.IFC.lattice_element
;;; Fact-ids: Name FStar.IFC.lattice_element; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(66,4-66,19); use=FStar.IFC.fsti(66,4-66,19)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.lattice_element @u0 @x1)
     (FStar.Ghost.erased
      @u0
      (FStar.IFC.__proj__SemiLattice__item__carrier
       @u0
       (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))))
    :pattern ((FStar.IFC.lattice_element @u0 @x1))
    :qid equation_FStar.IFC.lattice_element))
  :named equation_FStar.IFC.lattice_element))
; Equation for FStar.IFC.sl
;;; Fact-ids: Name FStar.IFC.sl; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(63,4-63,6); use=FStar.IFC.fsti(63,4-63,6)
  (forall ((@u0 Universe))
   (! (= (FStar.IFC.sl @u0) (FStar.Ghost.erased (U_succ @u0) (FStar.IFC.semilattice @u0)))
    :pattern ((FStar.IFC.sl @u0))
    :qid equation_FStar.IFC.sl))
  :named equation_FStar.IFC.sl))
; Equation for FStar.Int.fits
;;; Fact-ids: Name FStar.Int.fits; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(43,4-43,8); use=FStar.Int.fsti(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Int.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.Int.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.Int.max_int @x1))))
    :pattern ((FStar.Int.fits @x0 @x1))
    :qid equation_FStar.Int.fits))
  :named equation_FStar.Int.fits))
; Equation for FStar.Int.int_t
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,5-47,10); use=FStar.Int.fsti(47,5-47,10)
  (forall ((@x0 Term))
   (! (= (FStar.Int.int_t @x0) (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0))
    :pattern ((FStar.Int.int_t @x0))
    :qid equation_FStar.Int.int_t))
  :named equation_FStar.Int.int_t))
; Equation for FStar.Int.max_int
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,4-40,11); use=FStar.Int.fsti(40,4-40,11)
  (forall ((@x0 Term))
   (! (=
     (FStar.Int.max_int @x0)
     (Prims.op_Subtraction (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1))) (BoxInt 1)))
    :pattern ((FStar.Int.max_int @x0))
    :qid equation_FStar.Int.max_int))
  :named equation_FStar.Int.max_int))
; Equation for FStar.Int.min_int
;;; Fact-ids: Name FStar.Int.min_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(41,4-41,11); use=FStar.Int.fsti(41,4-41,11)
  (forall ((@x0 Term))
   (! (= (FStar.Int.min_int @x0) (Prims.op_Minus (Prims.pow2 (Prims.op_Subtraction @x0 (BoxInt 1)))))
    :pattern ((FStar.Int.min_int @x0))
    :qid equation_FStar.Int.min_int))
  :named equation_FStar.Int.min_int))
; Equation for FStar.Int.size
;;; Fact-ids: Name FStar.Int.size; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(44,4-44,8); use=FStar.Int.fsti(44,4-44,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Int.size @x0 @x1) (Prims.b2t (FStar.Int.fits @x0 @x1)))
    :pattern ((FStar.Int.size @x0 @x1))
    :qid equation_FStar.Int.size))
  :named equation_FStar.Int.size))
; Equation for FStar.Integers.int_t
;;; Fact-ids: Name FStar.Integers.int_t; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(62,4-62,9); use=FStar.Integers.fst(62,4-62,9)
  (forall ((@x0 Term))
   (! (=
     (FStar.Integers.int_t @x0)
     (let ((@lb1 @x0))
      (ite
       (and
        (is-FStar.Integers.Unsigned @lb1)
        (is-FStar.Integers.W8 (FStar.Integers.Unsigned_@_0 @lb1)))
       (FStar.UInt8.t Dummy_value)
       (ite
        (and
         (is-FStar.Integers.Unsigned @lb1)
         (is-FStar.Integers.W16 (FStar.Integers.Unsigned_@_0 @lb1)))
        (FStar.UInt16.t Dummy_value)
        (ite
         (and
          (is-FStar.Integers.Unsigned @lb1)
          (is-FStar.Integers.W32 (FStar.Integers.Unsigned_@_0 @lb1)))
         (FStar.UInt32.t Dummy_value)
         (ite
          (and
           (is-FStar.Integers.Unsigned @lb1)
           (is-FStar.Integers.W64 (FStar.Integers.Unsigned_@_0 @lb1)))
          (FStar.UInt64.t Dummy_value)
          (ite
           (and
            (is-FStar.Integers.Unsigned @lb1)
            (is-FStar.Integers.W128 (FStar.Integers.Unsigned_@_0 @lb1)))
           (FStar.UInt128.t Dummy_value)
           (ite
            (and
             (is-FStar.Integers.Signed @lb1)
             (is-FStar.Integers.Winfinite (FStar.Integers.Signed_@_0 @lb1)))
            Prims.int
            (ite
             (and
              (is-FStar.Integers.Signed @lb1)
              (is-FStar.Integers.W8 (FStar.Integers.Signed_@_0 @lb1)))
             (FStar.Int8.t Dummy_value)
             (ite
              (and
               (is-FStar.Integers.Signed @lb1)
               (is-FStar.Integers.W16 (FStar.Integers.Signed_@_0 @lb1)))
              (FStar.Int16.t Dummy_value)
              (ite
               (and
                (is-FStar.Integers.Signed @lb1)
                (is-FStar.Integers.W32 (FStar.Integers.Signed_@_0 @lb1)))
               (FStar.Int32.t Dummy_value)
               (ite
                (and
                 (is-FStar.Integers.Signed @lb1)
                 (is-FStar.Integers.W64 (FStar.Integers.Signed_@_0 @lb1)))
                (FStar.Int64.t Dummy_value)
                (ite
                 (and
                  (is-FStar.Integers.Signed @lb1)
                  (is-FStar.Integers.W128 (FStar.Integers.Signed_@_0 @lb1)))
                 (FStar.Int128.t Dummy_value)
                 Tm_unit)))))))))))))
    :pattern ((FStar.Integers.int_t @x0))
    :qid equation_FStar.Integers.int_t))
  :named equation_FStar.Integers.int_t))
; Equation for FStar.Integers.nat_of_width
;;; Fact-ids: Name FStar.Integers.nat_of_width; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(35,4-35,16); use=FStar.Integers.fst(35,4-35,16)
  (forall ((@x0 Term))
   (! (=
     (FStar.Integers.nat_of_width @x0)
     (let ((@lb1 @x0))
      (ite
       (is-FStar.Integers.W8 @lb1)
       (FStar.Pervasives.Native.Some U_zero Prims.int (BoxInt 8))
       (ite
        (is-FStar.Integers.W16 @lb1)
        (FStar.Pervasives.Native.Some U_zero Prims.int (BoxInt 16))
        (ite
         (is-FStar.Integers.W32 @lb1)
         (FStar.Pervasives.Native.Some U_zero Prims.int (BoxInt 32))
         (ite
          (is-FStar.Integers.W64 @lb1)
          (FStar.Pervasives.Native.Some U_zero Prims.int (BoxInt 64))
          (ite
           (is-FStar.Integers.W128 @lb1)
           (FStar.Pervasives.Native.Some U_zero Prims.int (BoxInt 128))
           (ite
            (is-FStar.Integers.Winfinite @lb1)
            (FStar.Pervasives.Native.None U_zero Prims.int)
            Tm_unit))))))))
    :pattern ((FStar.Integers.nat_of_width @x0))
    :qid equation_FStar.Integers.nat_of_width))
  :named equation_FStar.Integers.nat_of_width))
; Equation for FStar.Integers.u
;;; Fact-ids: Name FStar.Integers.u; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(113,4-113,5); use=FStar.Integers.fst(113,4-113,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Integers.u @x0 @x1)
     (let ((@lb2 @x0))
      (ite
       (is-FStar.Integers.Unsigned @lb2)
       (let ((@lb3 (FStar.Integers.Unsigned_@_0 @lb2)))
        (ite
         (is-FStar.Integers.W8 @lb3)
         (FStar.UInt8.uint_to_t @x1)
         (ite
          (is-FStar.Integers.W16 @lb3)
          (FStar.UInt16.uint_to_t @x1)
          (ite
           (is-FStar.Integers.W32 @lb3)
           (FStar.UInt32.uint_to_t @x1)
           (ite
            (is-FStar.Integers.W64 @lb3)
            (FStar.UInt64.uint_to_t @x1)
            (ite (is-FStar.Integers.W128 @lb3) (FStar.UInt128.uint_to_t @x1) Tm_unit))))))
       (ite
        (is-FStar.Integers.Signed @lb2)
        (let ((@lb3 (FStar.Integers.Signed_@_0 @lb2)))
         (ite
          (is-FStar.Integers.Winfinite @lb3)
          @x1
          (ite
           (is-FStar.Integers.W8 @lb3)
           (FStar.Int8.int_to_t @x1)
           (ite
            (is-FStar.Integers.W16 @lb3)
            (FStar.Int16.int_to_t @x1)
            (ite
             (is-FStar.Integers.W32 @lb3)
             (FStar.Int32.int_to_t @x1)
             (ite
              (is-FStar.Integers.W64 @lb3)
              (FStar.Int64.int_to_t @x1)
              (ite (is-FStar.Integers.W128 @lb3) (FStar.Int128.int_to_t @x1) Tm_unit)))))))
        Tm_unit))))
    :pattern ((FStar.Integers.u @x0 @x1))
    :qid equation_FStar.Integers.u))
  :named equation_FStar.Integers.u))
; Equation for FStar.Integers.v
;;; Fact-ids: Name FStar.Integers.v; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(91,4-91,5); use=FStar.Integers.fst(91,4-91,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Integers.v @x0 @x1)
     (let ((@lb2 @x0))
      (ite
       (is-FStar.Integers.Unsigned @lb2)
       (let ((@lb3 (FStar.Integers.Unsigned_@_0 @lb2)))
        (ite
         (is-FStar.Integers.W8 @lb3)
         (FStar.UInt8.v @x1)
         (ite
          (is-FStar.Integers.W16 @lb3)
          (FStar.UInt16.v @x1)
          (ite
           (is-FStar.Integers.W32 @lb3)
           (FStar.UInt32.v @x1)
           (ite
            (is-FStar.Integers.W64 @lb3)
            (FStar.UInt64.v @x1)
            (ite (is-FStar.Integers.W128 @lb3) (FStar.UInt128.v @x1) Tm_unit))))))
       (ite
        (is-FStar.Integers.Signed @lb2)
        (let ((@lb3 (FStar.Integers.Signed_@_0 @lb2)))
         (ite
          (is-FStar.Integers.Winfinite @lb3)
          @x1
          (ite
           (is-FStar.Integers.W8 @lb3)
           (FStar.Int8.v @x1)
           (ite
            (is-FStar.Integers.W16 @lb3)
            (FStar.Int16.v @x1)
            (ite
             (is-FStar.Integers.W32 @lb3)
             (FStar.Int32.v @x1)
             (ite
              (is-FStar.Integers.W64 @lb3)
              (FStar.Int64.v @x1)
              (ite (is-FStar.Integers.W128 @lb3) (FStar.Int128.v @x1) Tm_unit)))))))
        Tm_unit))))
    :pattern ((FStar.Integers.v @x0 @x1))
    :qid equation_FStar.Integers.v))
  :named equation_FStar.Integers.v))
; Equation for FStar.Integers.within_bounds'
;;; Fact-ids: Name FStar.Integers.within_bounds'; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(79,4-79,18); use=FStar.Integers.fst(79,4-79,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.Integers.within_bounds_ @x0 @x1)
     (let
       ((@lb2
         (FStar.Pervasives.Native.Mktuple2
          U_zero
          U_zero
          FStar.Integers.signed_width
          (FStar.Pervasives.Native.option U_zero Prims.int)
          @x0
          (FStar.Integers.nat_of_width (FStar.Integers.width_of_sw @x0)))))
      (ite
       (and
        (is-FStar.Integers.Signed (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
        (is-FStar.Pervasives.Native.None (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
       Prims.l_True
       (ite
        (and
         (is-FStar.Integers.Signed (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
         (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
        (FStar.Int.size
         @x1
         (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
        (ite
         (and
          (is-FStar.Integers.Unsigned (FStar.Pervasives.Native.Mktuple2_@_1 @lb2))
          (is-FStar.Pervasives.Native.Some (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
         (FStar.UInt.size
          @x1
          (FStar.Pervasives.Native.Some_@v (FStar.Pervasives.Native.Mktuple2_@_2 @lb2)))
         Tm_unit)))))
    :pattern ((FStar.Integers.within_bounds_ @x0 @x1))
    :qid equation_FStar.Integers.within_bounds_))
  :named equation_FStar.Integers.within_bounds_))
; Equation for FStar.UInt.fits
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (=
     (FStar.UInt.fits @x0 @x1)
     (Prims.op_AmpAmp
      (Prims.op_LessThanOrEqual (FStar.UInt.min_int @x1) @x0)
      (Prims.op_LessThanOrEqual @x0 (FStar.UInt.max_int @x1))))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid equation_FStar.UInt.fits))
  :named equation_FStar.UInt.fits))
; Equation for FStar.UInt.max_int
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.max_int @x0) (Prims.op_Subtraction (Prims.pow2 @x0) (BoxInt 1)))
    :pattern ((FStar.UInt.max_int @x0))
    :qid equation_FStar.UInt.max_int))
  :named equation_FStar.UInt.max_int))
; Equation for FStar.UInt.min_int
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.min_int @x0) (BoxInt 0))
    :pattern ((FStar.UInt.min_int @x0))
    :qid equation_FStar.UInt.min_int))
  :named equation_FStar.UInt.min_int))
; Equation for FStar.UInt.size
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt.size @x0 @x1) (Prims.b2t (FStar.UInt.fits @x0 @x1)))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid equation_FStar.UInt.size))
  :named equation_FStar.UInt.size))
; Equation for FStar.UInt.uint_t
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (= (FStar.UInt.uint_t @x0) (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid equation_FStar.UInt.uint_t))
  :named equation_FStar.UInt.uint_t))
; Equation for FStar.UInt128.n
;;; Fact-ids: Name FStar.UInt128.n; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
  (forall ((@u0 Dummy_sort))
   (! (=
     ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
     (FStar.UInt128.n @u0)
     (BoxInt 128))
    :pattern
     (;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
      (FStar.UInt128.n @u0))
    :qid equation_FStar.UInt128.n))
  :named equation_FStar.UInt128.n))
; Equation for Prims.nat
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (= Prims.nat Tm_refine_542f9d4f129664613f2483a6c88bc7c2) :named equation_Prims.nat))
; Equation for Prims.pos
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (= Prims.pos Tm_refine_774ba3f728d91ead8ef40be66c9802e5) :named equation_Prims.pos))
; Equation for fuel-instrumented recursive function: Prims.pow2
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasType @x1 Prims.nat)
     (=
      (Prims.pow2.fuel_instrumented (SFuel @u0) @x1)
      (let ((@lb2 @x1))
       (ite
        (= @lb2 (BoxInt 0))
        (BoxInt 1)
        (Prims.op_Star
         (BoxInt 2)
         (Prims.pow2.fuel_instrumented @u0 (Prims.op_Subtraction @x1 (BoxInt 1))))))))
    :weight 0
    :pattern ((Prims.pow2.fuel_instrumented (SFuel @u0) @x1))
    :qid equation_with_fuel_Prims.pow2.fuel_instrumented))
  :named equation_with_fuel_Prims.pow2.fuel_instrumented))
; fresh token
;;; Fact-ids: Name FStar.Pervasives.Native.option; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.None; Namespace FStar.Pervasives.Native; Name FStar.Pervasives.Native.Some; Namespace FStar.Pervasives.Native
(assert
 (! (forall ((@u0 Universe))
   (! (= 102 (Term_constr_id (FStar.Pervasives.Native.option@tok @u0)))
    :pattern ((FStar.Pervasives.Native.option@tok @u0))
    :qid fresh_token_FStar.Pervasives.Native.option@tok))
  :named fresh_token_FStar.Pervasives.Native.option@tok))
; inversion axiom
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(54,5-54,16); use=FStar.IFC.fsti(54,5-54,16)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel @u0 @x1 (FStar.IFC.semilattice @u2))
     (and (is-FStar.IFC.SemiLattice @x1) (= @u2 (FStar.IFC.SemiLattice_@0 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (FStar.IFC.semilattice @u2)))
    :qid fuel_guarded_inversion_FStar.IFC.semilattice))
  :named fuel_guarded_inversion_FStar.IFC.semilattice))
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
;;; Fact-ids: Name FStar.ConstantTime.Integers.sw; Namespace FStar.ConstantTime.Integers
(assert
 (! (HasType FStar.ConstantTime.Integers.sw (Tm_type U_zero))
  :named function_token_typing_FStar.ConstantTime.Integers.sw))
; function token typing
;;; Fact-ids: Name FStar.IFC.sl; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(63,4-63,6); use=FStar.IFC.fsti(63,4-63,6)
  (forall ((@u0 Universe))
   (! (HasType (FStar.IFC.sl @u0) (Tm_type (U_succ @u0)))
    :pattern ((FStar.IFC.sl @u0))
    :qid function_token_typing_FStar.IFC.sl))
  :named function_token_typing_FStar.IFC.sl))
; function token typing
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (HasType Prims.bool Prims.eqtype) :named function_token_typing_Prims.bool))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named function_token_typing_Prims.pos))
; haseq for Tm_refine_0b3002bc3dc72f8010903870137438f8
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u0 @x1))))
    :qid haseqTm_refine_0b3002bc3dc72f8010903870137438f8))
  :named haseqTm_refine_0b3002bc3dc72f8010903870137438f8))
; haseq for Tm_refine_0ea1fba779ad5718e28476faeef94d56
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0))))
    :qid haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named haseqTm_refine_0ea1fba779ad5718e28476faeef94d56))
; haseq for Tm_refine_1c542551ece6a20679e1a0f39d22881b
;;; Fact-ids: Name FStar.Int128.int_to_t; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(33,32-33,33); use=FStar.Int128.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1c542551ece6a20679e1a0f39d22881b @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int128.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1c542551ece6a20679e1a0f39d22881b @x0))))
    :qid haseqTm_refine_1c542551ece6a20679e1a0f39d22881b))
  :named haseqTm_refine_1c542551ece6a20679e1a0f39d22881b))
; haseq for Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb
;;; Fact-ids: Name FStar.Integers.u; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(115,8-115,39); use=FStar.Integers.fst(115,8-115,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Integers.int_t @x1))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb @x0 @x1))))
    :qid haseqTm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb))
  :named haseqTm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb))
; haseq for Tm_refine_20b9727bfb368ca1ad6e64242df43812
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,32-33,33); use=FStar.Int64.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0))))
    :qid haseqTm_refine_20b9727bfb368ca1ad6e64242df43812))
  :named haseqTm_refine_20b9727bfb368ca1ad6e64242df43812))
; haseq for Tm_refine_25c72d704900d626b30894312c325451
;;; Fact-ids: Name FStar.UInt8.uint_to_t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(57,34-57,35); use=FStar.UInt8.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_25c72d704900d626b30894312c325451 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt8.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_25c72d704900d626b30894312c325451 @x0))))
    :qid haseqTm_refine_25c72d704900d626b30894312c325451))
  :named haseqTm_refine_25c72d704900d626b30894312c325451))
; haseq for Tm_refine_3d5525dd50da96925771e0566aa2cb99
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,32-33,33); use=FStar.Int16.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int16.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0))))
    :qid haseqTm_refine_3d5525dd50da96925771e0566aa2cb99))
  :named haseqTm_refine_3d5525dd50da96925771e0566aa2cb99))
; haseq for Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0))))
    :qid haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named haseqTm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; haseq for Tm_refine_542f9d4f129664613f2483a6c88bc7c2
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_542f9d4f129664613f2483a6c88bc7c2))
; haseq for Tm_refine_5e8afe5488805949b2c6333b5c9e0e16
;;; Fact-ids: Name FStar.UInt128.uint_to_t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(32,34-32,35); use=FStar.UInt128.fsti(32,34-32,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt128.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x0))))
    :qid haseqTm_refine_5e8afe5488805949b2c6333b5c9e0e16))
  :named haseqTm_refine_5e8afe5488805949b2c6333b5c9e0e16))
; haseq for Tm_refine_627483b23b11d5a071fe1ff3a43454b1
;;; Fact-ids: Name FStar.Int8.int_to_t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(33,32-33,33); use=FStar.Int8.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int8.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x0))))
    :qid haseqTm_refine_627483b23b11d5a071fe1ff3a43454b1))
  :named haseqTm_refine_627483b23b11d5a071fe1ff3a43454b1))
; haseq for Tm_refine_627e9f1cc724efa294bbc10092665eb4
;;; Fact-ids: Name FStar.Int32.int_to_t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(33,32-33,33); use=FStar.Int32.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.Int32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x0))))
    :qid haseqTm_refine_627e9f1cc724efa294bbc10092665eb4))
  :named haseqTm_refine_627e9f1cc724efa294bbc10092665eb4))
; haseq for Tm_refine_774ba3f728d91ead8ef40be66c9802e5
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_774ba3f728d91ead8ef40be66c9802e5))
; haseq for Tm_refine_c156ecc6eab05d1687a383ef171435eb
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0))))
    :qid haseqTm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named haseqTm_refine_c156ecc6eab05d1687a383ef171435eb))
; haseq for Tm_refine_c4143e90309307eaf17156a5cc6d7525
;;; Fact-ids: Name FStar.ConstantTime.Integers.sw; Namespace FStar.ConstantTime.Integers
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_c4143e90309307eaf17156a5cc6d7525))
   (Valid (Prims.hasEq U_zero FStar.Integers.signed_width)))
  :named haseqTm_refine_c4143e90309307eaf17156a5cc6d7525))
; haseq for Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b
;;; Fact-ids: Name FStar.Integers.v; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(92,8-92,56); use=FStar.Integers.fst(92,8-92,56)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x0)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite@tok)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x0))))
    :qid haseqTm_refine_e21cb9f71b4a17800ae5217ae0735f6b))
  :named haseqTm_refine_e21cb9f71b4a17800ae5217ae0735f6b))
; haseq for Tm_refine_f13070840248fced9d9d60d77bdae3ec
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0)))
     (Valid (Prims.hasEq U_zero Prims.int)))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0))))
    :qid haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named haseqTm_refine_f13070840248fced9d9d60d77bdae3ec))
; haseq for Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,34-57,35); use=FStar.UInt16.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0)))
     (Valid (Prims.hasEq U_zero (FStar.UInt16.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0))))
    :qid haseqTm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
  :named haseqTm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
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
; interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,49-43,66); use=FStar.IFC.fsti(43,49-43,66)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x4) @x0)
     (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x4) @x0) (ApplyTT (ApplyTT @x3 @x0) @x4)))
    :pattern ((ApplyTT (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
  :named interpretation_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
; interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,49-43,66); use=FStar.IFC.fsti(43,49-43,66)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397))
  :named interpretation_Tm_abs_6f638d66e8e936f7df8061da26416397))
; interpretation_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,51-40,80); use=FStar.IFC.fsti(40,51-40,80)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (=
     (ApplyTT (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x1 @u2 @x3 @x4) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x1 @u2 @x3 @x4 @x0)))
    :pattern ((ApplyTT (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x1 @u2 @x3 @x4) @x0))
    :qid interpretation_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
  :named interpretation_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
; interpretation_Tm_abs_aae8e44e94204ab25237f29d76e45f99
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,49-40,80); use=FStar.IFC.fsti(40,49-40,80)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u2 @x3) @x0)
     (Prims.l_Forall @u2 @x1 (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x1 @u2 @x3 @x0)))
    :pattern ((ApplyTT (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
  :named interpretation_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
; interpretation_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,51-40,80); use=FStar.IFC.fsti(40,51-40,80)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (ApplyTT (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x1 @u2 @x3 @x4 @x5) @x0)
     (Prims.eq2
      @u2
      @x1
      (ApplyTT (ApplyTT @x3 (ApplyTT (ApplyTT @x3 @x4) @x5)) @x0)
      (ApplyTT (ApplyTT @x3 @x4) (ApplyTT (ApplyTT @x3 @x5) @x0))))
    :pattern ((ApplyTT (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x1 @u2 @x3 @x4 @x5) @x0))
    :qid interpretation_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
  :named interpretation_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
; interpretation_Tm_abs_da729e4fae31bc411d2d9a03e4540e23
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,39-46,59); use=FStar.IFC.fsti(46,39-46,59)
  (forall ((@x0 Term) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (=
     (ApplyTT (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x1 @u2 @x3) @x0)
     (Prims.eq2 @u2 @x1 (ApplyTT (ApplyTT @x3 @x0) @x0) @x0))
    :pattern ((ApplyTT (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x1 @u2 @x3) @x0))
    :qid interpretation_Tm_abs_da729e4fae31bc411d2d9a03e4540e23))
  :named interpretation_Tm_abs_da729e4fae31bc411d2d9a03e4540e23))
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(54,5-54,16); use=FStar.IFC.fsti(54,5-54,16)
  (forall ((@u0 Universe))
   (! (HasType (FStar.IFC.semilattice @u0) (Tm_type (U_succ @u0)))
    :pattern ((FStar.IFC.semilattice @u0))
    :qid kinding_FStar.IFC.semilattice@tok))
  :named kinding_FStar.IFC.semilattice@tok))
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
; kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,17-40,18); use=FStar.IFC.fsti(40,24-40,35)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
  :named kinding_Tm_arrow_d64d4275ed8e577d65d5c1671754751b))
; kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45
;;; Fact-ids: Name Prims.l_Forall; Namespace Prims
(assert
 (! ;; def=Prims.fst(264,22-264,73); use=Prims.fst(264,59-264,73)
  (forall ((@x0 Term) (@u1 Universe))
   (! (HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1))
    :pattern ((HasType (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1) (Tm_type @u1)))
    :qid kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
  :named kinding_Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,40-40,80); use=FStar.IFC.fsti(40,40-40,80)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u0 @x2)))
     ;; def=FStar.IFC.fsti(40,40-40,80); use=FStar.IFC.fsti(40,40-40,80)
     (forall ((@x3 Term) (@x4 Term) (@x5 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1) (HasType @x5 @x1))
        ;; def=FStar.IFC.fsti(40,54-40,80); use=FStar.IFC.fsti(40,54-40,80)
        (=
         (ApplyTT (ApplyTT @x2 (ApplyTT (ApplyTT @x2 @x3) @x4)) @x5)
         (ApplyTT (ApplyTT @x2 @x3) (ApplyTT (ApplyTT @x2 @x4) @x5))))
       :qid l_quant_interp_a63d6ce84371dae30eee063f4c362968.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x1 @u0 @x2))))
    :qid l_quant_interp_a63d6ce84371dae30eee063f4c362968))
  :named l_quant_interp_a63d6ce84371dae30eee063f4c362968))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,39-46,59); use=FStar.IFC.fsti(46,39-46,59)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x1 @u0 @x2)))
     ;; def=FStar.IFC.fsti(46,39-46,59); use=FStar.IFC.fsti(46,39-46,59)
     (forall ((@x3 Term))
      (! (implies
        (HasType @x3 @x1)
        ;; def=FStar.IFC.fsti(46,49-46,59); use=FStar.IFC.fsti(46,49-46,59)
        (= (ApplyTT (ApplyTT @x2 @x3) @x3) @x3))
       :qid l_quant_interp_b33bdd09fa8d8ae128057ef474dbb0df.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x1 @u0 @x2))))
    :qid l_quant_interp_b33bdd09fa8d8ae128057ef474dbb0df))
  :named l_quant_interp_b33bdd09fa8d8ae128057ef474dbb0df))
; Interpretation of deeply embedded quantifier
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,40-43,66); use=FStar.IFC.fsti(43,40-43,66)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2)))
     ;; def=FStar.IFC.fsti(43,40-43,66); use=FStar.IFC.fsti(43,40-43,66)
     (forall ((@x3 Term) (@x4 Term))
      (! (implies
        (and (HasType @x3 @x1) (HasType @x4 @x1))
        ;; def=FStar.IFC.fsti(43,52-43,66); use=FStar.IFC.fsti(43,52-43,66)
        (= (ApplyTT (ApplyTT @x2 @x3) @x4) (ApplyTT (ApplyTT @x2 @x4) @x3)))
       :qid l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe.1)))
    :pattern
     ((Valid (Prims.l_Forall @u0 @x1 (Tm_abs_6f638d66e8e936f7df8061da26416397 @x1 @u0 @x2))))
    :qid l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe))
  :named l_quant_interp_fe7cbe0eba5e963b806d0b759694fdbe))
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
; Lemma: FStar.IFC.hide_reveal
;;; Fact-ids: Name FStar.IFC.hide_reveal; Namespace FStar.IFC
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (FStar.IFC.protected @u0 @u1 @x2 @x3 @x4)))
     ;; def=FStar.IFC.fsti(93,12-93,34); use=FStar.IFC.fsti(93,12-93,34)
     (= (FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 (FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 @x5)) @x5))
    :pattern ((FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.IFC.hide_reveal))
  :named lemma_FStar.IFC.hide_reveal))
; Lemma: FStar.IFC.reveal_hide
;;; Fact-ids: Name FStar.IFC.reveal_hide; Namespace FStar.IFC
(assert
 (! (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 @x4))
     ;; def=FStar.IFC.fsti(90,45-90,73); use=FStar.IFC.fsti(90,45-90,73)
     (= (FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 (FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 @x5)) @x5))
    :pattern ((FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 @x5))
    :qid lemma_FStar.IFC.reveal_hide))
  :named lemma_FStar.IFC.reveal_hide))
; Lemma: FStar.Int.pow2_values
;;; Fact-ids: Name FStar.Int.pow2_values; Namespace FStar.Int
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.Int.fsti(27,11-27,14); use=FStar.Int.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.Int.fsti(28,11-28,14); use=FStar.Int.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.Int.fsti(29,11-29,16); use=FStar.Int.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.Int.fsti(30,11-30,18); use=FStar.Int.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.Int.fsti(31,11-31,23); use=FStar.Int.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.Int.fsti(32,11-32,23); use=FStar.Int.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.Int.fsti(33,11-33,32); use=FStar.Int.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (implies
              (= @lb1 (BoxInt 64))
              ;; def=FStar.Int.fsti(34,11-34,33); use=FStar.Int.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.Int.pow2_values))
  :named lemma_FStar.Int.pow2_values))
; Lemma: FStar.Int128.uv_inv
;;; Fact-ids: Name FStar.Int128.uv_inv; Namespace FStar.Int128
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int128.t Dummy_value))
     ;; def=FStar.Int128.fsti(38,11-38,32); use=FStar.Int128.fsti(38,11-38,32)
     (= (FStar.Int128.int_to_t (FStar.Int128.v @x0)) @x0))
    :pattern ((FStar.Int128.v @x0))
    :qid lemma_FStar.Int128.uv_inv))
  :named lemma_FStar.Int128.uv_inv))
; Lemma: FStar.Int128.vu_inv
;;; Fact-ids: Name FStar.Int128.vu_inv; Namespace FStar.Int128
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 128)))
     ;; def=FStar.Int128.fsti(42,11-42,32); use=FStar.Int128.fsti(42,11-42,32)
     (= (FStar.Int128.v (FStar.Int128.int_to_t @x0)) @x0))
    :pattern ((FStar.Int128.int_to_t @x0))
    :qid lemma_FStar.Int128.vu_inv))
  :named lemma_FStar.Int128.vu_inv))
; Lemma: FStar.Int16.uv_inv
;;; Fact-ids: Name FStar.Int16.uv_inv; Namespace FStar.Int16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int16.t Dummy_value))
     ;; def=FStar.Int16.fsti(38,11-38,32); use=FStar.Int16.fsti(38,11-38,32)
     (= (FStar.Int16.int_to_t (FStar.Int16.v @x0)) @x0))
    :pattern ((FStar.Int16.v @x0))
    :qid lemma_FStar.Int16.uv_inv))
  :named lemma_FStar.Int16.uv_inv))
; Lemma: FStar.Int16.vu_inv
;;; Fact-ids: Name FStar.Int16.vu_inv; Namespace FStar.Int16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 16)))
     ;; def=FStar.Int16.fsti(42,11-42,32); use=FStar.Int16.fsti(42,11-42,32)
     (= (FStar.Int16.v (FStar.Int16.int_to_t @x0)) @x0))
    :pattern ((FStar.Int16.int_to_t @x0))
    :qid lemma_FStar.Int16.vu_inv))
  :named lemma_FStar.Int16.vu_inv))
; Lemma: FStar.Int32.uv_inv
;;; Fact-ids: Name FStar.Int32.uv_inv; Namespace FStar.Int32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int32.t Dummy_value))
     ;; def=FStar.Int32.fsti(38,11-38,32); use=FStar.Int32.fsti(38,11-38,32)
     (= (FStar.Int32.int_to_t (FStar.Int32.v @x0)) @x0))
    :pattern ((FStar.Int32.v @x0))
    :qid lemma_FStar.Int32.uv_inv))
  :named lemma_FStar.Int32.uv_inv))
; Lemma: FStar.Int32.vu_inv
;;; Fact-ids: Name FStar.Int32.vu_inv; Namespace FStar.Int32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 32)))
     ;; def=FStar.Int32.fsti(42,11-42,32); use=FStar.Int32.fsti(42,11-42,32)
     (= (FStar.Int32.v (FStar.Int32.int_to_t @x0)) @x0))
    :pattern ((FStar.Int32.int_to_t @x0))
    :qid lemma_FStar.Int32.vu_inv))
  :named lemma_FStar.Int32.vu_inv))
; Lemma: FStar.Int64.uv_inv
;;; Fact-ids: Name FStar.Int64.uv_inv; Namespace FStar.Int64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int64.t Dummy_value))
     ;; def=FStar.Int64.fsti(38,11-38,32); use=FStar.Int64.fsti(38,11-38,32)
     (= (FStar.Int64.int_to_t (FStar.Int64.v @x0)) @x0))
    :pattern ((FStar.Int64.v @x0))
    :qid lemma_FStar.Int64.uv_inv))
  :named lemma_FStar.Int64.uv_inv))
; Lemma: FStar.Int64.vu_inv
;;; Fact-ids: Name FStar.Int64.vu_inv; Namespace FStar.Int64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 64)))
     ;; def=FStar.Int64.fsti(42,11-42,32); use=FStar.Int64.fsti(42,11-42,32)
     (= (FStar.Int64.v (FStar.Int64.int_to_t @x0)) @x0))
    :pattern ((FStar.Int64.int_to_t @x0))
    :qid lemma_FStar.Int64.vu_inv))
  :named lemma_FStar.Int64.vu_inv))
; Lemma: FStar.Int8.uv_inv
;;; Fact-ids: Name FStar.Int8.uv_inv; Namespace FStar.Int8
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int8.t Dummy_value))
     ;; def=FStar.Int8.fsti(38,11-38,32); use=FStar.Int8.fsti(38,11-38,32)
     (= (FStar.Int8.int_to_t (FStar.Int8.v @x0)) @x0))
    :pattern ((FStar.Int8.v @x0))
    :qid lemma_FStar.Int8.uv_inv))
  :named lemma_FStar.Int8.uv_inv))
; Lemma: FStar.Int8.vu_inv
;;; Fact-ids: Name FStar.Int8.vu_inv; Namespace FStar.Int8
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 8)))
     ;; def=FStar.Int8.fsti(42,11-42,32); use=FStar.Int8.fsti(42,11-42,32)
     (= (FStar.Int8.v (FStar.Int8.int_to_t @x0)) @x0))
    :pattern ((FStar.Int8.int_to_t @x0))
    :qid lemma_FStar.Int8.vu_inv))
  :named lemma_FStar.Int8.vu_inv))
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
; Lemma: FStar.UInt.pow2_values
;;; Fact-ids: Name FStar.UInt.pow2_values; Namespace FStar.UInt
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 Prims.nat)
     (let ((@lb1 @x0))
      (ite
       (= @lb1 (BoxInt 0))
       ;; def=FStar.UInt.fsti(27,11-27,14); use=FStar.UInt.fsti(27,11-27,14)
       (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 1))
       (ite
        (= @lb1 (BoxInt 1))
        ;; def=FStar.UInt.fsti(28,11-28,14); use=FStar.UInt.fsti(28,11-28,14)
        (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2))
        (ite
         (= @lb1 (BoxInt 8))
         ;; def=FStar.UInt.fsti(29,11-29,16); use=FStar.UInt.fsti(29,11-29,16)
         (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 256))
         (ite
          (= @lb1 (BoxInt 16))
          ;; def=FStar.UInt.fsti(30,11-30,18); use=FStar.UInt.fsti(30,11-30,18)
          (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 65536))
          (ite
           (= @lb1 (BoxInt 31))
           ;; def=FStar.UInt.fsti(31,11-31,23); use=FStar.UInt.fsti(31,11-31,23)
           (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 2147483648))
           (ite
            (= @lb1 (BoxInt 32))
            ;; def=FStar.UInt.fsti(32,11-32,23); use=FStar.UInt.fsti(32,11-32,23)
            (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 4294967296))
            (ite
             (= @lb1 (BoxInt 63))
             ;; def=FStar.UInt.fsti(33,11-33,32); use=FStar.UInt.fsti(33,11-33,32)
             (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 9223372036854775808))
             (ite
              (= @lb1 (BoxInt 64))
              ;; def=FStar.UInt.fsti(34,11-34,33); use=FStar.UInt.fsti(34,11-34,33)
              (= (Prims.pow2.fuel_instrumented ZFuel @x0) (BoxInt 18446744073709551616))
              (implies
               (= @lb1 (BoxInt 128))
               ;; def=FStar.UInt.fsti(35,12-35,49); use=FStar.UInt.fsti(35,12-35,49)
               (=
                (Prims.pow2.fuel_instrumented ZFuel @x0)
                (BoxInt 340282366920938463463374607431768211456)))))))))))))
    :pattern ((Prims.pow2.fuel_instrumented ZFuel @x0))
    :qid lemma_FStar.UInt.pow2_values))
  :named lemma_FStar.UInt.pow2_values))
; Lemma: FStar.UInt16.uv_inv
;;; Fact-ids: Name FStar.UInt16.uv_inv; Namespace FStar.UInt16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt16.t Dummy_value))
     ;; def=FStar.UInt16.fsti(63,11-63,33); use=FStar.UInt16.fsti(63,11-63,33)
     (= (FStar.UInt16.uint_to_t (FStar.UInt16.v @x0)) @x0))
    :pattern ((FStar.UInt16.v @x0))
    :qid lemma_FStar.UInt16.uv_inv))
  :named lemma_FStar.UInt16.uv_inv))
; Lemma: FStar.UInt16.vu_inv
;;; Fact-ids: Name FStar.UInt16.vu_inv; Namespace FStar.UInt16
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 16)))
     ;; def=FStar.UInt16.fsti(68,11-68,33); use=FStar.UInt16.fsti(68,11-68,33)
     (= (FStar.UInt16.v (FStar.UInt16.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt16.uint_to_t @x0))
    :qid lemma_FStar.UInt16.vu_inv))
  :named lemma_FStar.UInt16.vu_inv))
; Lemma: FStar.UInt32.uv_inv
;;; Fact-ids: Name FStar.UInt32.uv_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     ;; def=FStar.UInt32.fsti(63,11-63,33); use=FStar.UInt32.fsti(63,11-63,33)
     (= (FStar.UInt32.uint_to_t (FStar.UInt32.v @x0)) @x0))
    :pattern ((FStar.UInt32.v @x0))
    :qid lemma_FStar.UInt32.uv_inv))
  :named lemma_FStar.UInt32.uv_inv))
; Lemma: FStar.UInt32.vu_inv
;;; Fact-ids: Name FStar.UInt32.vu_inv; Namespace FStar.UInt32
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     ;; def=FStar.UInt32.fsti(68,11-68,33); use=FStar.UInt32.fsti(68,11-68,33)
     (= (FStar.UInt32.v (FStar.UInt32.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid lemma_FStar.UInt32.vu_inv))
  :named lemma_FStar.UInt32.vu_inv))
; Lemma: FStar.UInt64.uv_inv
;;; Fact-ids: Name FStar.UInt64.uv_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     ;; def=FStar.UInt64.fsti(63,11-63,33); use=FStar.UInt64.fsti(63,11-63,33)
     (= (FStar.UInt64.uint_to_t (FStar.UInt64.v @x0)) @x0))
    :pattern ((FStar.UInt64.v @x0))
    :qid lemma_FStar.UInt64.uv_inv))
  :named lemma_FStar.UInt64.uv_inv))
; Lemma: FStar.UInt64.vu_inv
;;; Fact-ids: Name FStar.UInt64.vu_inv; Namespace FStar.UInt64
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     ;; def=FStar.UInt64.fsti(68,11-68,33); use=FStar.UInt64.fsti(68,11-68,33)
     (= (FStar.UInt64.v (FStar.UInt64.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid lemma_FStar.UInt64.vu_inv))
  :named lemma_FStar.UInt64.vu_inv))
; Lemma: FStar.UInt8.uv_inv
;;; Fact-ids: Name FStar.UInt8.uv_inv; Namespace FStar.UInt8
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt8.t Dummy_value))
     ;; def=FStar.UInt8.fsti(63,11-63,33); use=FStar.UInt8.fsti(63,11-63,33)
     (= (FStar.UInt8.uint_to_t (FStar.UInt8.v @x0)) @x0))
    :pattern ((FStar.UInt8.v @x0))
    :qid lemma_FStar.UInt8.uv_inv))
  :named lemma_FStar.UInt8.uv_inv))
; Lemma: FStar.UInt8.vu_inv
;;; Fact-ids: Name FStar.UInt8.vu_inv; Namespace FStar.UInt8
(assert
 (! (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 8)))
     ;; def=FStar.UInt8.fsti(68,11-68,33); use=FStar.UInt8.fsti(68,11-68,33)
     (= (FStar.UInt8.v (FStar.UInt8.uint_to_t @x0)) @x0))
    :pattern ((FStar.UInt8.uint_to_t @x0))
    :qid lemma_FStar.UInt8.vu_inv))
  :named lemma_FStar.UInt8.vu_inv))
;;; Fact-ids: Name Prims.op_AmpAmp; Namespace Prims
(assert
 (! ;; def=Prims.fst(490,4-490,13); use=Prims.fst(490,4-490,13)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_AmpAmp @x0 @x1) (BoxBool (and (BoxBool_proj_0 @x0) (BoxBool_proj_0 @x1))))
    :pattern ((Prims.op_AmpAmp @x0 @x1))
    :qid primitive_Prims.op_AmpAmp))
  :named primitive_Prims.op_AmpAmp))
;;; Fact-ids: Name Prims.op_LessThanOrEqual; Namespace Prims
(assert
 (! ;; def=Prims.fst(532,4-532,22); use=Prims.fst(532,4-532,22)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_LessThanOrEqual @x0 @x1) (BoxBool (<= (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_LessThanOrEqual @x0 @x1))
    :qid primitive_Prims.op_LessThanOrEqual))
  :named primitive_Prims.op_LessThanOrEqual))
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (= (Prims.op_Minus @x0) (BoxInt (- (BoxInt_proj_0 @x0))))
    :pattern ((Prims.op_Minus @x0))
    :qid primitive_Prims.op_Minus))
  :named primitive_Prims.op_Minus))
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Star @x0 @x1) (BoxInt (* (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid primitive_Prims.op_Star))
  :named primitive_Prims.op_Star))
;;; Fact-ids: Name Prims.op_Subtraction; Namespace Prims
(assert
 (! ;; def=Prims.fst(514,4-514,18); use=Prims.fst(514,4-514,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Subtraction @x0 @x1) (BoxInt (- (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Subtraction @x0 @x1))
    :qid primitive_Prims.op_Subtraction))
  :named primitive_Prims.op_Subtraction))
; Projector equation
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__carrier; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(56,7-56,14); use=FStar.IFC.fsti(56,7-56,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.IFC.__proj__SemiLattice__item__carrier @u0 @x1) (FStar.IFC.SemiLattice_@carrier @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__carrier @u0 @x1))
    :qid proj_equation_FStar.IFC.SemiLattice_@carrier))
  :named proj_equation_FStar.IFC.SemiLattice_@carrier))
; Projection inverse
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.IFC.SemiLattice_@0 (FStar.IFC.SemiLattice @u0 @x1 @x2 @x3)) @u0)
    :pattern ((FStar.IFC.SemiLattice @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.IFC.SemiLattice_@0))
  :named projection_inverse_FStar.IFC.SemiLattice_@0))
; Projection inverse
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.IFC.SemiLattice_@carrier (FStar.IFC.SemiLattice @u0 @x1 @x2 @x3)) @x1)
    :pattern ((FStar.IFC.SemiLattice @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.IFC.SemiLattice_@carrier))
  :named projection_inverse_FStar.IFC.SemiLattice_@carrier))
; Projection inverse
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.IFC.SemiLattice_@lub (FStar.IFC.SemiLattice @u0 @x1 @x2 @x3)) @x3)
    :pattern ((FStar.IFC.SemiLattice @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.IFC.SemiLattice_@lub))
  :named projection_inverse_FStar.IFC.SemiLattice_@lub))
; Projection inverse
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= (FStar.IFC.SemiLattice_@top (FStar.IFC.SemiLattice @u0 @x1 @x2 @x3)) @x2)
    :pattern ((FStar.IFC.SemiLattice @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.IFC.SemiLattice_@top))
  :named projection_inverse_FStar.IFC.SemiLattice_@top))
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
; refinement_interpretation
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x3 @u2))
      ;; def=FStar.IFC.fsti(58,47-58,60); use=FStar.IFC.fsti(58,47-58,60)
      (Valid
       ;; def=FStar.IFC.fsti(58,47-58,60); use=FStar.IFC.fsti(58,47-58,60)
       (FStar.IFC.associative @u2 @x3 @x1))
      ;; def=FStar.IFC.fsti(58,64-58,77); use=FStar.IFC.fsti(58,64-58,77)
      (Valid
       ;; def=FStar.IFC.fsti(58,64-58,77); use=FStar.IFC.fsti(58,64-58,77)
       (FStar.IFC.commutative @u2 @x3 @x1))
      ;; def=FStar.IFC.fsti(58,81-58,93); use=FStar.IFC.fsti(58,81-58,93)
      (Valid
       ;; def=FStar.IFC.fsti(58,81-58,93); use=FStar.IFC.fsti(58,81-58,93)
       (FStar.IFC.idempotent @u2 @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_0b3002bc3dc72f8010903870137438f8))
  :named refinement_interpretation_Tm_refine_0b3002bc3dc72f8010903870137438f8))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(59,21-59,28); use=FStar.UInt32.fsti(59,21-59,28)
      (= (FStar.UInt32.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x2)))
    :qid refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_interpretation_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int128.int_to_t; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(33,32-33,33); use=FStar.Int128.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1c542551ece6a20679e1a0f39d22881b @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int128.t Dummy_value))
      ;; def=FStar.Int128.fsti(35,21-35,28); use=FStar.Int128.fsti(35,21-35,28)
      (= (FStar.Int128.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1c542551ece6a20679e1a0f39d22881b @x2)))
    :qid refinement_interpretation_Tm_refine_1c542551ece6a20679e1a0f39d22881b))
  :named refinement_interpretation_Tm_refine_1c542551ece6a20679e1a0f39d22881b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Integers.u; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(115,8-115,39); use=FStar.Integers.fst(115,8-115,39)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Integers.int_t @x3))
      ;; def=FStar.Integers.fst(115,25-115,37); use=FStar.Integers.fst(115,25-115,37)
      (= @x2 (FStar.Integers.v @x3 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb))
  :named refinement_interpretation_Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,32-33,33); use=FStar.Int64.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int64.fsti(35,21-35,28); use=FStar.Int64.fsti(35,21-35,28)
      (= (FStar.Int64.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x2)))
    :qid refinement_interpretation_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
  :named refinement_interpretation_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt8.uint_to_t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(57,34-57,35); use=FStar.UInt8.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_25c72d704900d626b30894312c325451 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.UInt8.fsti(59,21-59,28); use=FStar.UInt8.fsti(59,21-59,28)
      (= (FStar.UInt8.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_25c72d704900d626b30894312c325451 @x2)))
    :qid refinement_interpretation_Tm_refine_25c72d704900d626b30894312c325451))
  :named refinement_interpretation_Tm_refine_25c72d704900d626b30894312c325451))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,32-33,33); use=FStar.Int16.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int16.fsti(35,21-35,28); use=FStar.Int16.fsti(35,21-35,28)
      (= (FStar.Int16.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x2)))
    :qid refinement_interpretation_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
  :named refinement_interpretation_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(59,21-59,28); use=FStar.UInt64.fsti(59,21-59,28)
      (= (FStar.UInt64.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x2)))
    :qid refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_interpretation_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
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
;;; Fact-ids: Name FStar.UInt128.uint_to_t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(32,34-32,35); use=FStar.UInt128.fsti(32,34-32,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt128.t Dummy_value))
      ;; def=FStar.UInt128.fsti(34,21-34,28); use=FStar.UInt128.fsti(34,21-34,28)
      (= (FStar.UInt128.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x2)))
    :qid refinement_interpretation_Tm_refine_5e8afe5488805949b2c6333b5c9e0e16))
  :named refinement_interpretation_Tm_refine_5e8afe5488805949b2c6333b5c9e0e16))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int8.int_to_t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(33,32-33,33); use=FStar.Int8.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int8.t Dummy_value))
      ;; def=FStar.Int8.fsti(35,21-35,28); use=FStar.Int8.fsti(35,21-35,28)
      (= (FStar.Int8.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x2)))
    :qid refinement_interpretation_Tm_refine_627483b23b11d5a071fe1ff3a43454b1))
  :named refinement_interpretation_Tm_refine_627483b23b11d5a071fe1ff3a43454b1))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int32.int_to_t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(33,32-33,33); use=FStar.Int32.fsti(33,32-33,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int32.t Dummy_value))
      ;; def=FStar.Int32.fsti(35,21-35,28); use=FStar.Int32.fsti(35,21-35,28)
      (= (FStar.Int32.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x2)))
    :qid refinement_interpretation_Tm_refine_627e9f1cc724efa294bbc10092665eb4))
  :named refinement_interpretation_Tm_refine_627e9f1cc724efa294bbc10092665eb4))
; refinement_interpretation
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! ;; def=Prims.fst(645,11-645,24); use=Prims.fst(645,11-645,24)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(645,18-645,23); use=Prims.fst(645,18-645,23)
      (> (BoxInt_proj_0 @x1) (BoxInt_proj_0 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
    :qid refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
  :named refinement_interpretation_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(47,27-47,35)
      (Valid
       ;; def=FStar.Int.fsti(47,27-47,35); use=FStar.Int.fsti(47,27-47,35)
       (FStar.Int.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x2)))
    :qid refinement_interpretation_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_interpretation_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
; refinement_interpretation
;;; Fact-ids: Name FStar.ConstantTime.Integers.sw; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(32,9-33,31); use=FStar.ConstantTime.Integers.fsti(32,9-33,31)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_c4143e90309307eaf17156a5cc6d7525)
     (and
      (HasTypeFuel @u0 @x1 FStar.Integers.signed_width)
      ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(32,24-32,50)
      (not (= (FStar.Integers.width_of_sw @x1) FStar.Integers.Winfinite@tok))
      ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(33,9-33,30)
      (not (= (FStar.Integers.width_of_sw @x1) FStar.Integers.W128@tok))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_c4143e90309307eaf17156a5cc6d7525))
    :qid refinement_interpretation_Tm_refine_c4143e90309307eaf17156a5cc6d7525))
  :named refinement_interpretation_Tm_refine_c4143e90309307eaf17156a5cc6d7525))
; refinement_interpretation
;;; Fact-ids: Name FStar.Integers.v; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(92,8-92,56); use=FStar.Integers.fst(92,8-92,56)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite@tok)))
      ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.Integers.fst(92,36-92,49)
      (Valid
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.Integers.fst(92,36-92,49)
       (FStar.Integers.within_bounds_ @x2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x2)))
    :qid refinement_interpretation_Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b))
  :named refinement_interpretation_Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2))
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
      (Valid
       ;; def=FStar.UInt.fsti(53,28-53,36); use=FStar.UInt.fsti(53,28-53,36)
       (FStar.UInt.size @x1 @x2))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x2)))
    :qid refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_interpretation_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,34-57,35); use=FStar.UInt16.fsti(57,34-57,35)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.UInt16.fsti(59,21-59,28); use=FStar.UInt16.fsti(59,21-59,28)
      (= (FStar.UInt16.v @x1) @x2)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x2)))
    :qid refinement_interpretation_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
  :named refinement_interpretation_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
; refinement kinding
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_0b3002bc3dc72f8010903870137438f8 @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_0b3002bc3dc72f8010903870137438f8))
  :named refinement_kinding_Tm_refine_0b3002bc3dc72f8010903870137438f8))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,34-57,35); use=FStar.UInt32.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
  :named refinement_kinding_Tm_refine_0ea1fba779ad5718e28476faeef94d56))
; refinement kinding
;;; Fact-ids: Name FStar.Int128.int_to_t; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(33,32-33,33); use=FStar.Int128.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_1c542551ece6a20679e1a0f39d22881b @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1c542551ece6a20679e1a0f39d22881b @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1c542551ece6a20679e1a0f39d22881b))
  :named refinement_kinding_Tm_refine_1c542551ece6a20679e1a0f39d22881b))
; refinement kinding
;;; Fact-ids: Name FStar.Integers.u; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(115,8-115,39); use=FStar.Integers.fst(115,8-115,39)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb))
  :named refinement_kinding_Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb))
; refinement kinding
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,32-33,33); use=FStar.Int64.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
  :named refinement_kinding_Tm_refine_20b9727bfb368ca1ad6e64242df43812))
; refinement kinding
;;; Fact-ids: Name FStar.UInt8.uint_to_t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(57,34-57,35); use=FStar.UInt8.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_25c72d704900d626b30894312c325451 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_25c72d704900d626b30894312c325451 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_25c72d704900d626b30894312c325451))
  :named refinement_kinding_Tm_refine_25c72d704900d626b30894312c325451))
; refinement kinding
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,32-33,33); use=FStar.Int16.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
  :named refinement_kinding_Tm_refine_3d5525dd50da96925771e0566aa2cb99))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,34-57,35); use=FStar.UInt64.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
  :named refinement_kinding_Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4))
; refinement kinding
;;; Fact-ids: Name Prims.nat; Namespace Prims
(assert
 (! (HasType Tm_refine_542f9d4f129664613f2483a6c88bc7c2 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_542f9d4f129664613f2483a6c88bc7c2))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.uint_to_t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(32,34-32,35); use=FStar.UInt128.fsti(32,34-32,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5e8afe5488805949b2c6333b5c9e0e16))
  :named refinement_kinding_Tm_refine_5e8afe5488805949b2c6333b5c9e0e16))
; refinement kinding
;;; Fact-ids: Name FStar.Int8.int_to_t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(33,32-33,33); use=FStar.Int8.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_627483b23b11d5a071fe1ff3a43454b1))
  :named refinement_kinding_Tm_refine_627483b23b11d5a071fe1ff3a43454b1))
; refinement kinding
;;; Fact-ids: Name FStar.Int32.int_to_t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(33,32-33,33); use=FStar.Int32.fsti(33,32-33,33)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_627e9f1cc724efa294bbc10092665eb4))
  :named refinement_kinding_Tm_refine_627e9f1cc724efa294bbc10092665eb4))
; refinement kinding
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Tm_refine_774ba3f728d91ead8ef40be66c9802e5 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_774ba3f728d91ead8ef40be66c9802e5))
; refinement kinding
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,21-47,36); use=FStar.Int.fsti(47,21-47,36)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c156ecc6eab05d1687a383ef171435eb @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
  :named refinement_kinding_Tm_refine_c156ecc6eab05d1687a383ef171435eb))
; refinement kinding
;;; Fact-ids: Name FStar.ConstantTime.Integers.sw; Namespace FStar.ConstantTime.Integers
(assert
 (! (HasType Tm_refine_c4143e90309307eaf17156a5cc6d7525 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_c4143e90309307eaf17156a5cc6d7525))
; refinement kinding
;;; Fact-ids: Name FStar.Integers.v; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(92,8-92,56); use=FStar.Integers.fst(92,8-92,56)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b))
  :named refinement_kinding_Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b))
; refinement kinding
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,22-53,37); use=FStar.UInt.fsti(53,22-53,37)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f13070840248fced9d9d60d77bdae3ec @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
  :named refinement_kinding_Tm_refine_f13070840248fced9d9d60d77bdae3ec))
; refinement kinding
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,34-57,35); use=FStar.UInt16.fsti(57,34-57,35)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
  :named refinement_kinding_Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091))
; subterm ordering
;;; Fact-ids: Name FStar.IFC.semilattice; Namespace FStar.IFC; Name FStar.IFC.SemiLattice; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel (SFuel @u0) (FStar.IFC.SemiLattice @u1 @x2 @x3 @x4) (FStar.IFC.semilattice @u1)))
    :qid subterm_ordering_FStar.IFC.SemiLattice))
  :named subterm_ordering_FStar.IFC.SemiLattice))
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
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasType @x1 Prims.nat) (HasType (Prims.pow2.fuel_instrumented @u0 @x1) Prims.pos))
    :pattern ((Prims.pow2.fuel_instrumented @u0 @x1))
    :qid token_correspondence_Prims.pow2.fuel_instrumented))
  :named token_correspondence_Prims.pow2.fuel_instrumented))
; True interpretation
;;; Fact-ids: Name Prims.l_True; Namespace Prims
(assert (! (Valid Prims.l_True) :named true_interp))
; free var typing
;;; Fact-ids: Name FStar.ConstantTime.Integers.hide; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(46,4-46,8); use=FStar.ConstantTime.Integers.fst(46,4-46,8)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (FStar.IFC.sl @u0))
      (HasType @x2 (FStar.IFC.lattice_element @u0 @x1))
      (HasType @x3 FStar.ConstantTime.Integers.sw)
      (HasType @x4 (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x3)))
     (HasType
      (FStar.ConstantTime.Integers.hide @u0 @x1 @x2 @x3 @x4)
      (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3)))
    :pattern ((FStar.ConstantTime.Integers.hide @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.ConstantTime.Integers.hide))
  :named typing_FStar.ConstantTime.Integers.hide))
; free var typing
;;; Fact-ids: Name FStar.ConstantTime.Integers.reveal; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(38,4-38,10); use=FStar.ConstantTime.Integers.fst(38,4-38,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (FStar.IFC.sl @u0))
      (HasType @x2 (FStar.IFC.lattice_element @u0 @x1))
      (HasType @x3 FStar.ConstantTime.Integers.sw)
      (HasType @x4 (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.ConstantTime.Integers.reveal @u0 @x1 @x2 @x3 @x4)
      (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x3)))
    :pattern ((FStar.ConstantTime.Integers.reveal @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.ConstantTime.Integers.reveal))
  :named typing_FStar.ConstantTime.Integers.reveal))
; free var typing
;;; Fact-ids: Name FStar.ConstantTime.Integers.secret_int; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(32,4-32,14); use=FStar.ConstantTime.Integers.fst(32,4-32,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (implies
     (and
      (HasType @x1 (FStar.IFC.sl @u0))
      (HasType @x2 (FStar.IFC.lattice_element @u0 @x1))
      (HasType @x3 FStar.ConstantTime.Integers.sw))
     (HasType (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :pattern ((FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3))
    :qid typing_FStar.ConstantTime.Integers.secret_int))
  :named typing_FStar.ConstantTime.Integers.secret_int))
; free var typing
;;; Fact-ids: Name FStar.ConstantTime.Integers.sw; Namespace FStar.ConstantTime.Integers
(assert
 (! (HasType FStar.ConstantTime.Integers.sw (Tm_type U_zero))
  :named typing_FStar.ConstantTime.Integers.sw))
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
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__carrier; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(56,7-56,14); use=FStar.IFC.fsti(56,7-56,14)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (FStar.IFC.semilattice @u0))
     (HasType (FStar.IFC.__proj__SemiLattice__item__carrier @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__carrier @u0 @x1))
    :qid typing_FStar.IFC.__proj__SemiLattice__item__carrier))
  :named typing_FStar.IFC.__proj__SemiLattice__item__carrier))
; free var typing
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,4-40,15); use=FStar.IFC.fsti(40,4-40,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (FStar.IFC.associative @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.IFC.associative @u0 @x1 @x2))
    :qid typing_FStar.IFC.associative))
  :named typing_FStar.IFC.associative))
; free var typing
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,4-43,15); use=FStar.IFC.fsti(43,4-43,15)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (FStar.IFC.commutative @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.IFC.commutative @u0 @x1 @x2))
    :qid typing_FStar.IFC.commutative))
  :named typing_FStar.IFC.commutative))
; free var typing
;;; Fact-ids: Name FStar.IFC.hide; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(87,4-87,8); use=FStar.IFC.fsti(87,4-87,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 @x4))
     (HasType (FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 @x5) (FStar.IFC.protected @u0 @u1 @x2 @x3 @x4)))
    :pattern ((FStar.IFC.hide @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.IFC.hide))
  :named typing_FStar.IFC.hide))
; free var typing
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,4-46,14); use=FStar.IFC.fsti(46,4-46,14)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x1 (Tm_type @u0))
      (HasType @x2 (Tm_arrow_d64d4275ed8e577d65d5c1671754751b @x1 @u0)))
     (HasType (FStar.IFC.idempotent @u0 @x1 @x2) Prims.prop))
    :pattern ((FStar.IFC.idempotent @u0 @x1 @x2))
    :qid typing_FStar.IFC.idempotent))
  :named typing_FStar.IFC.idempotent))
; free var typing
;;; Fact-ids: Name FStar.IFC.lattice_element; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(66,4-66,19); use=FStar.IFC.fsti(66,4-66,19)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (FStar.IFC.sl @u0))
     (HasType (FStar.IFC.lattice_element @u0 @x1) (Tm_type @u0)))
    :pattern ((FStar.IFC.lattice_element @u0 @x1))
    :qid typing_FStar.IFC.lattice_element))
  :named typing_FStar.IFC.lattice_element))
; free var typing
;;; Fact-ids: Name FStar.IFC.protected; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(78,4-78,13); use=FStar.IFC.fsti(78,4-78,13)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (Tm_type @u1)))
     (HasType (FStar.IFC.protected @u0 @u1 @x2 @x3 @x4) (Tm_type @u1)))
    :pattern ((FStar.IFC.protected @u0 @u1 @x2 @x3 @x4))
    :qid typing_FStar.IFC.protected))
  :named typing_FStar.IFC.protected))
; free var typing
;;; Fact-ids: Name FStar.IFC.reveal; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(81,4-81,10); use=FStar.IFC.fsti(81,4-81,10)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (FStar.IFC.protected @u0 @u1 @x2 @x3 @x4)))
     (HasType (FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 @x5) @x4))
    :pattern ((FStar.IFC.reveal @u0 @u1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.IFC.reveal))
  :named typing_FStar.IFC.reveal))
; free var typing
;;; Fact-ids: Name FStar.IFC.sl; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(63,4-63,6); use=FStar.IFC.fsti(63,4-63,6)
  (forall ((@u0 Universe))
   (! (HasType (FStar.IFC.sl @u0) (Tm_type (U_succ @u0)))
    :pattern ((FStar.IFC.sl @u0))
    :qid typing_FStar.IFC.sl))
  :named typing_FStar.IFC.sl))
; free var typing
;;; Fact-ids: Name FStar.Int.fits; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(43,4-43,8); use=FStar.Int.fsti(43,4-43,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType (FStar.Int.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.Int.fits @x0 @x1))
    :qid typing_FStar.Int.fits))
  :named typing_FStar.Int.fits))
; free var typing
;;; Fact-ids: Name FStar.Int.int_t; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(47,5-47,10); use=FStar.Int.fsti(47,5-47,10)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.int_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.Int.int_t @x0))
    :qid typing_FStar.Int.int_t))
  :named typing_FStar.Int.int_t))
; free var typing
;;; Fact-ids: Name FStar.Int.max_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(40,4-40,11); use=FStar.Int.fsti(40,4-40,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.max_int @x0) Prims.int))
    :pattern ((FStar.Int.max_int @x0))
    :qid typing_FStar.Int.max_int))
  :named typing_FStar.Int.max_int))
; free var typing
;;; Fact-ids: Name FStar.Int.min_int; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(41,4-41,11); use=FStar.Int.fsti(41,4-41,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.pos) (HasType (FStar.Int.min_int @x0) Prims.int))
    :pattern ((FStar.Int.min_int @x0))
    :qid typing_FStar.Int.min_int))
  :named typing_FStar.Int.min_int))
; free var typing
;;; Fact-ids: Name FStar.Int.size; Namespace FStar.Int
(assert
 (! ;; def=FStar.Int.fsti(44,4-44,8); use=FStar.Int.fsti(44,4-44,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.pos))
     (HasType (FStar.Int.size @x0 @x1) Prims.prop))
    :pattern ((FStar.Int.size @x0 @x1))
    :qid typing_FStar.Int.size))
  :named typing_FStar.Int.size))
; free var typing
;;; Fact-ids: Name FStar.Int128.int_to_t; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(33,4-33,12); use=FStar.Int128.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 128)))
     (HasType (FStar.Int128.int_to_t @x0) (Tm_refine_1c542551ece6a20679e1a0f39d22881b @x0)))
    :pattern ((FStar.Int128.int_to_t @x0))
    :qid typing_FStar.Int128.int_to_t))
  :named typing_FStar.Int128.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int128.t; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(27,8-27,9); use=FStar.Int128.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int128.t @u0) Prims.eqtype)
    :pattern ((FStar.Int128.t @u0))
    :qid typing_FStar.Int128.t))
  :named typing_FStar.Int128.t))
; free var typing
;;; Fact-ids: Name FStar.Int128.v; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(29,4-29,5); use=FStar.Int128.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int128.t Dummy_value))
     (HasType (FStar.Int128.v @x0) (FStar.Int.int_t (BoxInt 128))))
    :pattern ((FStar.Int128.v @x0))
    :qid typing_FStar.Int128.v))
  :named typing_FStar.Int128.v))
; free var typing
;;; Fact-ids: Name FStar.Int16.int_to_t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(33,4-33,12); use=FStar.Int16.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 16)))
     (HasType (FStar.Int16.int_to_t @x0) (Tm_refine_3d5525dd50da96925771e0566aa2cb99 @x0)))
    :pattern ((FStar.Int16.int_to_t @x0))
    :qid typing_FStar.Int16.int_to_t))
  :named typing_FStar.Int16.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int16.t; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(27,8-27,9); use=FStar.Int16.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int16.t @u0) Prims.eqtype)
    :pattern ((FStar.Int16.t @u0))
    :qid typing_FStar.Int16.t))
  :named typing_FStar.Int16.t))
; free var typing
;;; Fact-ids: Name FStar.Int16.v; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(29,4-29,5); use=FStar.Int16.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int16.t Dummy_value))
     (HasType (FStar.Int16.v @x0) (FStar.Int.int_t (BoxInt 16))))
    :pattern ((FStar.Int16.v @x0))
    :qid typing_FStar.Int16.v))
  :named typing_FStar.Int16.v))
; free var typing
;;; Fact-ids: Name FStar.Int32.int_to_t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(33,4-33,12); use=FStar.Int32.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 32)))
     (HasType (FStar.Int32.int_to_t @x0) (Tm_refine_627e9f1cc724efa294bbc10092665eb4 @x0)))
    :pattern ((FStar.Int32.int_to_t @x0))
    :qid typing_FStar.Int32.int_to_t))
  :named typing_FStar.Int32.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int32.t; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(27,8-27,9); use=FStar.Int32.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int32.t @u0) Prims.eqtype)
    :pattern ((FStar.Int32.t @u0))
    :qid typing_FStar.Int32.t))
  :named typing_FStar.Int32.t))
; free var typing
;;; Fact-ids: Name FStar.Int32.v; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(29,4-29,5); use=FStar.Int32.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int32.t Dummy_value))
     (HasType (FStar.Int32.v @x0) (FStar.Int.int_t (BoxInt 32))))
    :pattern ((FStar.Int32.v @x0))
    :qid typing_FStar.Int32.v))
  :named typing_FStar.Int32.v))
; free var typing
;;; Fact-ids: Name FStar.Int64.int_to_t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(33,4-33,12); use=FStar.Int64.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 64)))
     (HasType (FStar.Int64.int_to_t @x0) (Tm_refine_20b9727bfb368ca1ad6e64242df43812 @x0)))
    :pattern ((FStar.Int64.int_to_t @x0))
    :qid typing_FStar.Int64.int_to_t))
  :named typing_FStar.Int64.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int64.t; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(27,8-27,9); use=FStar.Int64.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int64.t @u0) Prims.eqtype)
    :pattern ((FStar.Int64.t @u0))
    :qid typing_FStar.Int64.t))
  :named typing_FStar.Int64.t))
; free var typing
;;; Fact-ids: Name FStar.Int64.v; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(29,4-29,5); use=FStar.Int64.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int64.t Dummy_value))
     (HasType (FStar.Int64.v @x0) (FStar.Int.int_t (BoxInt 64))))
    :pattern ((FStar.Int64.v @x0))
    :qid typing_FStar.Int64.v))
  :named typing_FStar.Int64.v))
; free var typing
;;; Fact-ids: Name FStar.Int8.int_to_t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(33,4-33,12); use=FStar.Int8.fsti(33,4-33,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int.int_t (BoxInt 8)))
     (HasType (FStar.Int8.int_to_t @x0) (Tm_refine_627483b23b11d5a071fe1ff3a43454b1 @x0)))
    :pattern ((FStar.Int8.int_to_t @x0))
    :qid typing_FStar.Int8.int_to_t))
  :named typing_FStar.Int8.int_to_t))
; free var typing
;;; Fact-ids: Name FStar.Int8.t; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(27,8-27,9); use=FStar.Int8.fsti(27,8-27,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.Int8.t @u0) Prims.eqtype)
    :pattern ((FStar.Int8.t @u0))
    :qid typing_FStar.Int8.t))
  :named typing_FStar.Int8.t))
; free var typing
;;; Fact-ids: Name FStar.Int8.v; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(29,4-29,5); use=FStar.Int8.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.Int8.t Dummy_value))
     (HasType (FStar.Int8.v @x0) (FStar.Int.int_t (BoxInt 8))))
    :pattern ((FStar.Int8.v @x0))
    :qid typing_FStar.Int8.v))
  :named typing_FStar.Int8.v))
; free var typing
;;; Fact-ids: Name FStar.Integers.int_t; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(62,4-62,9); use=FStar.Integers.fst(62,4-62,9)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.signed_width)
     (HasType (FStar.Integers.int_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.Integers.int_t @x0))
    :qid typing_FStar.Integers.int_t))
  :named typing_FStar.Integers.int_t))
; free var typing
;;; Fact-ids: Name FStar.Integers.nat_of_width; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(35,4-35,16); use=FStar.Integers.fst(35,4-35,16)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.width)
     (HasType (FStar.Integers.nat_of_width @x0) (FStar.Pervasives.Native.option U_zero Prims.int)))
    :pattern ((FStar.Integers.nat_of_width @x0))
    :qid typing_FStar.Integers.nat_of_width))
  :named typing_FStar.Integers.nat_of_width))
; free var typing
;;; Fact-ids: Name FStar.Integers.u; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(113,4-113,5); use=FStar.Integers.fst(113,4-113,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Integers.signed_width)
      (HasType @x1 (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x0)))
     (HasType (FStar.Integers.u @x0 @x1) (Tm_refine_1ee8edf94b8a4d0fd2b75ce1aa5594cb @x1 @x0)))
    :pattern ((FStar.Integers.u @x0 @x1))
    :qid typing_FStar.Integers.u))
  :named typing_FStar.Integers.u))
; free var typing
;;; Fact-ids: Name FStar.Integers.v; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(91,4-91,5); use=FStar.Integers.fst(91,4-91,5)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Integers.signed_width) (HasType @x1 (FStar.Integers.int_t @x0)))
     (HasType (FStar.Integers.v @x0 @x1) (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x0)))
    :pattern ((FStar.Integers.v @x0 @x1))
    :qid typing_FStar.Integers.v))
  :named typing_FStar.Integers.v))
; free var typing
;;; Fact-ids: Name FStar.Integers.within_bounds'; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(79,4-79,18); use=FStar.Integers.fst(79,4-79,18)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 FStar.Integers.signed_width) (HasType @x1 Prims.int))
     (HasType (FStar.Integers.within_bounds_ @x0 @x1) Prims.prop))
    :pattern ((FStar.Integers.within_bounds_ @x0 @x1))
    :qid typing_FStar.Integers.within_bounds_))
  :named typing_FStar.Integers.within_bounds_))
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
;;; Fact-ids: Name FStar.UInt.fits; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(48,4-48,8); use=FStar.UInt.fsti(48,4-48,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.fits @x0 @x1) Prims.bool))
    :pattern ((FStar.UInt.fits @x0 @x1))
    :qid typing_FStar.UInt.fits))
  :named typing_FStar.UInt.fits))
; free var typing
;;; Fact-ids: Name FStar.UInt.max_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(45,4-45,11); use=FStar.UInt.fsti(45,4-45,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.max_int @x0) Prims.int))
    :pattern ((FStar.UInt.max_int @x0))
    :qid typing_FStar.UInt.max_int))
  :named typing_FStar.UInt.max_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.min_int; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(46,4-46,11); use=FStar.UInt.fsti(46,4-46,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.min_int @x0) Prims.int))
    :pattern ((FStar.UInt.min_int @x0))
    :qid typing_FStar.UInt.min_int))
  :named typing_FStar.UInt.min_int))
; free var typing
;;; Fact-ids: Name FStar.UInt.size; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(49,4-49,8); use=FStar.UInt.fsti(49,4-49,8)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nat))
     (HasType (FStar.UInt.size @x0 @x1) Prims.prop))
    :pattern ((FStar.UInt.size @x0 @x1))
    :qid typing_FStar.UInt.size))
  :named typing_FStar.UInt.size))
; free var typing
;;; Fact-ids: Name FStar.UInt.uint_t; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(53,5-53,11); use=FStar.UInt.fsti(53,5-53,11)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (FStar.UInt.uint_t @x0) (Tm_type U_zero)))
    :pattern ((FStar.UInt.uint_t @x0))
    :qid typing_FStar.UInt.uint_t))
  :named typing_FStar.UInt.uint_t))
; free var typing
;;; Fact-ids: Name FStar.UInt128.n; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(24,4-24,5); use=FStar.UInt128.fsti(24,4-24,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.n @u0) Prims.int)
    :pattern ((FStar.UInt128.n @u0))
    :qid typing_FStar.UInt128.n))
  :named typing_FStar.UInt128.n))
; free var typing
;;; Fact-ids: Name FStar.UInt128.t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(26,4-26,5); use=FStar.UInt128.fsti(26,4-26,5)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt128.t @u0) Tm_refine_9d6af3f3535473623f7aec2f0501897f)
    :pattern ((FStar.UInt128.t @u0))
    :qid typing_FStar.UInt128.t))
  :named typing_FStar.UInt128.t))
; free var typing
;;; Fact-ids: Name FStar.UInt128.uint_to_t; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(32,4-32,13); use=FStar.UInt128.fsti(32,4-32,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value)))
     (HasType (FStar.UInt128.uint_to_t @x0) (Tm_refine_5e8afe5488805949b2c6333b5c9e0e16 @x0)))
    :pattern ((FStar.UInt128.uint_to_t @x0))
    :qid typing_FStar.UInt128.uint_to_t))
  :named typing_FStar.UInt128.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt128.v; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(29,4-29,5); use=FStar.UInt128.fsti(29,4-29,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt128.t Dummy_value))
     (HasType (FStar.UInt128.v @x0) (FStar.UInt.uint_t (FStar.UInt128.n Dummy_value))))
    :pattern ((FStar.UInt128.v @x0))
    :qid typing_FStar.UInt128.v))
  :named typing_FStar.UInt128.v))
; free var typing
;;; Fact-ids: Name FStar.UInt16.t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(47,8-47,9); use=FStar.UInt16.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt16.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt16.t @u0))
    :qid typing_FStar.UInt16.t))
  :named typing_FStar.UInt16.t))
; free var typing
;;; Fact-ids: Name FStar.UInt16.uint_to_t; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(57,4-57,13); use=FStar.UInt16.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 16)))
     (HasType (FStar.UInt16.uint_to_t @x0) (Tm_refine_f2a41cd0b7a1b87e64e4bdabfc823091 @x0)))
    :pattern ((FStar.UInt16.uint_to_t @x0))
    :qid typing_FStar.UInt16.uint_to_t))
  :named typing_FStar.UInt16.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt16.v; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(51,4-51,5); use=FStar.UInt16.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt16.t Dummy_value))
     (HasType (FStar.UInt16.v @x0) (FStar.UInt.uint_t (BoxInt 16))))
    :pattern ((FStar.UInt16.v @x0))
    :qid typing_FStar.UInt16.v))
  :named typing_FStar.UInt16.v))
; free var typing
;;; Fact-ids: Name FStar.UInt32.t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(47,8-47,9); use=FStar.UInt32.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt32.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt32.t @u0))
    :qid typing_FStar.UInt32.t))
  :named typing_FStar.UInt32.t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.uint_to_t; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(57,4-57,13); use=FStar.UInt32.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 32)))
     (HasType (FStar.UInt32.uint_to_t @x0) (Tm_refine_0ea1fba779ad5718e28476faeef94d56 @x0)))
    :pattern ((FStar.UInt32.uint_to_t @x0))
    :qid typing_FStar.UInt32.uint_to_t))
  :named typing_FStar.UInt32.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt32.v; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(51,4-51,5); use=FStar.UInt32.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt32.t Dummy_value))
     (HasType (FStar.UInt32.v @x0) (FStar.UInt.uint_t (BoxInt 32))))
    :pattern ((FStar.UInt32.v @x0))
    :qid typing_FStar.UInt32.v))
  :named typing_FStar.UInt32.v))
; free var typing
;;; Fact-ids: Name FStar.UInt64.t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(47,8-47,9); use=FStar.UInt64.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt64.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt64.t @u0))
    :qid typing_FStar.UInt64.t))
  :named typing_FStar.UInt64.t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.uint_to_t; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(57,4-57,13); use=FStar.UInt64.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 64)))
     (HasType (FStar.UInt64.uint_to_t @x0) (Tm_refine_48c1b5b4c02ad49f0760911a9d4b1fb4 @x0)))
    :pattern ((FStar.UInt64.uint_to_t @x0))
    :qid typing_FStar.UInt64.uint_to_t))
  :named typing_FStar.UInt64.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt64.v; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(51,4-51,5); use=FStar.UInt64.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt64.t Dummy_value))
     (HasType (FStar.UInt64.v @x0) (FStar.UInt.uint_t (BoxInt 64))))
    :pattern ((FStar.UInt64.v @x0))
    :qid typing_FStar.UInt64.v))
  :named typing_FStar.UInt64.v))
; free var typing
;;; Fact-ids: Name FStar.UInt8.t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(47,8-47,9); use=FStar.UInt8.fsti(47,8-47,9)
  (forall ((@u0 Dummy_sort))
   (! (HasType (FStar.UInt8.t @u0) Prims.eqtype)
    :pattern ((FStar.UInt8.t @u0))
    :qid typing_FStar.UInt8.t))
  :named typing_FStar.UInt8.t))
; free var typing
;;; Fact-ids: Name FStar.UInt8.uint_to_t; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(57,4-57,13); use=FStar.UInt8.fsti(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt.uint_t (BoxInt 8)))
     (HasType (FStar.UInt8.uint_to_t @x0) (Tm_refine_25c72d704900d626b30894312c325451 @x0)))
    :pattern ((FStar.UInt8.uint_to_t @x0))
    :qid typing_FStar.UInt8.uint_to_t))
  :named typing_FStar.UInt8.uint_to_t))
; free var typing
;;; Fact-ids: Name FStar.UInt8.v; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(51,4-51,5); use=FStar.UInt8.fsti(51,4-51,5)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 (FStar.UInt8.t Dummy_value))
     (HasType (FStar.UInt8.v @x0) (FStar.UInt.uint_t (BoxInt 8))))
    :pattern ((FStar.UInt8.v @x0))
    :qid typing_FStar.UInt8.v))
  :named typing_FStar.UInt8.v))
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
;;; Fact-ids: Name Prims.op_Minus; Namespace Prims
(assert
 (! ;; def=Prims.fst(526,4-526,12); use=Prims.fst(526,4-526,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.int) (HasType (Prims.op_Minus @x0) Prims.int))
    :pattern ((Prims.op_Minus @x0))
    :qid typing_Prims.op_Minus))
  :named typing_Prims.op_Minus))
; free var typing
;;; Fact-ids: Name Prims.op_Star; Namespace Prims
(assert
 (! ;; def=Prims.fst(508,4-508,11); use=Prims.fst(508,4-508,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.int))
     (HasType (Prims.op_Star @x0 @x1) Prims.int))
    :pattern ((Prims.op_Star @x0 @x1))
    :qid typing_Prims.op_Star))
  :named typing_Prims.op_Star))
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
;;; Fact-ids: Name Prims.pos; Namespace Prims
(assert
 (! (HasType Prims.pos (Tm_type U_zero)) :named typing_Prims.pos))
; free var typing
;;; Fact-ids: Name Prims.pow2; Namespace Prims
(assert
 (! ;; def=Prims.fst(670,8-670,12); use=Prims.fst(670,8-670,12)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.nat) (HasType (Prims.pow2 @x0) Prims.pos))
    :pattern ((Prims.pow2 @x0))
    :qid typing_Prims.pow2))
  :named typing_Prims.pow2))
; typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,49-43,66); use=FStar.IFC.fsti(43,49-43,66)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_05431aabec0e0df0542bb859ffa7b48e @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
  :named typing_Tm_abs_05431aabec0e0df0542bb859ffa7b48e))
; typing_Tm_abs_6f638d66e8e936f7df8061da26416397
;;; Fact-ids: Name FStar.IFC.commutative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(43,49-43,66); use=FStar.IFC.fsti(43,49-43,66)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_6f638d66e8e936f7df8061da26416397 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_6f638d66e8e936f7df8061da26416397 @x0 @u1 @x2))
    :qid typing_Tm_abs_6f638d66e8e936f7df8061da26416397))
  :named typing_Tm_abs_6f638d66e8e936f7df8061da26416397))
; typing_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,51-40,80); use=FStar.IFC.fsti(40,51-40,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term))
   (! (HasType
     (Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x0 @u1 @x2 @x3)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_a5b155c160e0351d85fe12536fe7f7f1 @x0 @u1 @x2 @x3))
    :qid typing_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
  :named typing_Tm_abs_a5b155c160e0351d85fe12536fe7f7f1))
; typing_Tm_abs_aae8e44e94204ab25237f29d76e45f99
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,49-40,80); use=FStar.IFC.fsti(40,49-40,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_aae8e44e94204ab25237f29d76e45f99 @x0 @u1 @x2))
    :qid typing_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
  :named typing_Tm_abs_aae8e44e94204ab25237f29d76e45f99))
; typing_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03
;;; Fact-ids: Name FStar.IFC.associative; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(40,51-40,80); use=FStar.IFC.fsti(40,51-40,80)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType
     (Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x0 @u1 @x2 @x3 @x4)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03 @x0 @u1 @x2 @x3 @x4))
    :qid typing_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
  :named typing_Tm_abs_d75822d9937ad3bd4bf563d62b3c5d03))
; typing_Tm_abs_da729e4fae31bc411d2d9a03e4540e23
;;; Fact-ids: Name FStar.IFC.idempotent; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(46,39-46,59); use=FStar.IFC.fsti(46,39-46,59)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (HasType
     (Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x0 @u1 @x2)
     (Tm_arrow_eb6b0d19c4d8aa97d1954ddb31b16d45 @x0 @u1))
    :pattern ((Tm_abs_da729e4fae31bc411d2d9a03e4540e23 @x0 @u1 @x2))
    :qid typing_Tm_abs_da729e4fae31bc411d2d9a03e4540e23))
  :named typing_Tm_abs_da729e4fae31bc411d2d9a03e4540e23))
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
(declare-fun uu___69 () Universe)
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
 (! ;; def=FStar.ConstantTime.Integers.fsti(64,4-64,42); use=FStar.ConstantTime.Integers.fsti(64,4-64,9)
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

(declare-fun Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(46,11-63,40); use=FStar.ConstantTime.Integers.fsti(64,10-64,42)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
  :named refinement_kinding_Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(46,11-63,40); use=FStar.ConstantTime.Integers.fsti(64,10-64,42)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite@tok)))
      ;; def=FStar.ConstantTime.Integers.fsti(46,17-63,40); use=FStar.ConstantTime.Integers.fsti(64,10-64,42)
      (or
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,11-64,17)
       (Valid
        ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,11-64,17)
        (FStar.Integers.within_bounds_ @x2 @x1))
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,40-64,41)
       (Valid
        ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,40-64,41)
        (FStar.Integers.within_bounds_ @x2 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x2)))
    :qid refinement_interpretation_Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
  :named refinement_interpretation_Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
; haseq for Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(46,11-63,40); use=FStar.ConstantTime.Integers.fsti(64,10-64,42)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x0)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite@tok)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x0))))
    :qid haseqTm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
  :named haseqTm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
; Encoding query formula : forall (sl: FStar.IFC.sl)
;   (l: FStar.IFC.lattice_element sl)
;   (s: FStar.ConstantTime.Integers.sw)
;   (x:
;   FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite)
;     {FStar.Integers.within_bounds' s x})
;   (_: Prims.squash Prims.l_True).
;   (* - Could not prove post-condition *)
;   forall (any_result:
;     y:
;     FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite)
;       {FStar.Integers.within_bounds' s y}).
;     FStar.ConstantTime.Integers.reveal (FStar.ConstantTime.Integers.hide x) == any_result ==>
;     (FStar.Integers.within_bounds' s
;         (FStar.ConstantTime.Integers.reveal (FStar.ConstantTime.Integers.hide x)) ==>
;       FStar.Integers.within_bounds' s
;         (FStar.ConstantTime.Integers.reveal (FStar.ConstantTime.Integers.hide x)) \/
;       FStar.Integers.within_bounds' s
;         (FStar.ConstantTime.Integers.reveal (FStar.ConstantTime.Integers.hide x))) /\
;     (forall (return_val:
;         y:
;         FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite)
;           {FStar.Integers.within_bounds' s y \/ FStar.Integers.within_bounds' s y}).
;         return_val == FStar.ConstantTime.Integers.reveal (FStar.ConstantTime.Integers.hide x) ==>
;         FStar.ConstantTime.Integers.reveal (FStar.ConstantTime.Integers.hide x) == return_val ==>
;         FStar.Integers.within_bounds' s x ==>
;         FStar.Integers.within_bounds' s x \/ FStar.Integers.within_bounds' s x)
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.ConstantTime.Integers.reveal_hide’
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
   ;; def=FStar.ConstantTime.Integers.fsti(60,0-64,42); use=FStar.ConstantTime.Integers.fsti(60,0-64,42)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.IFC.sl uu___69))
       (HasType @x1 (FStar.IFC.lattice_element uu___69 @x0))
       (HasType @x2 FStar.ConstantTime.Integers.sw)
       (HasType @x3 (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x2))
       (HasType @x4 Tm_refine_4fe5a88d1a1dcab567f82d246dbcb5b9))
      ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(64,10-64,42)
      (forall ((@x5 Term))
       (! (implies
         (and
          (HasType @x5 (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x2))
          ;; def=FStar.ConstantTime.Integers.fsti(46,11-64,36); use=FStar.ConstantTime.Integers.fsti(64,10-64,42)
          (=
           (FStar.ConstantTime.Integers.reveal
            uu___69
            @x0
            @x1
            @x2
            (FStar.ConstantTime.Integers.hide uu___69 @x0 @x1 @x2 @x3))
           @x5))
         ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(64,10-64,42)
         (and
          (implies
           ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,11-64,36)
           (Valid
            ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,11-64,36)
            (FStar.Integers.within_bounds_
             @x2
             (FStar.ConstantTime.Integers.reveal
              uu___69
              @x0
              @x1
              @x2
              (FStar.ConstantTime.Integers.hide uu___69 @x0 @x1 @x2 @x3))))
           ;; def=FStar.ConstantTime.Integers.fsti(46,17-63,40); use=FStar.ConstantTime.Integers.fsti(64,11-64,36)
           (or
            label_1
            ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,11-64,17)
            (Valid
             ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,11-64,17)
             (FStar.Integers.within_bounds_
              @x2
              (FStar.ConstantTime.Integers.reveal
               uu___69
               @x0
               @x1
               @x2
               (FStar.ConstantTime.Integers.hide uu___69 @x0 @x1 @x2 @x3))))
            ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,11-64,36)
            (Valid
             ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,11-64,36)
             (FStar.Integers.within_bounds_
              @x2
              (FStar.ConstantTime.Integers.reveal
               uu___69
               @x0
               @x1
               @x2
               (FStar.ConstantTime.Integers.hide uu___69 @x0 @x1 @x2 @x3))))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.ConstantTime.Integers.fsti(64,10-64,42)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x2))
              ;; def=Prims.fst(322,26-322,41); use=FStar.ConstantTime.Integers.fsti(64,10-64,42)
              (=
               @x6
               (FStar.ConstantTime.Integers.reveal
                uu___69
                @x0
                @x1
                @x2
                (FStar.ConstantTime.Integers.hide uu___69 @x0 @x1 @x2 @x3)))
              ;; def=Prims.fst(160,41-160,42); use=FStar.ConstantTime.Integers.fsti(64,10-64,42)
              (=
               (FStar.ConstantTime.Integers.reveal
                uu___69
                @x0
                @x1
                @x2
                (FStar.ConstantTime.Integers.hide uu___69 @x0 @x1 @x2 @x3))
               @x6)
              ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,40-64,41)
              (Valid
               ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,40-64,41)
               (FStar.Integers.within_bounds_ @x2 @x3)))
             ;; def=FStar.ConstantTime.Integers.fsti(46,17-63,40); use=FStar.ConstantTime.Integers.fsti(64,40-64,41)
             (or
              label_2
              ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,40-64,41)
              (Valid
               ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,40-64,41)
               (FStar.Integers.within_bounds_ @x2 @x3))
              ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,40-64,41)
              (Valid
               ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(64,40-64,41)
               (FStar.Integers.within_bounds_ @x2 @x3))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ConstantTime.Integers.reveal_hide, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.pure_post (Universe Term) Term)
(declare-fun Prims.pure_post_ (Universe Term Term) Term)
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
(push) ;; push{1
; universe local constant
(declare-fun uu___69 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (sl: FStar.IFC.sl)
;   (l: FStar.IFC.lattice_element sl)
;   (s: FStar.ConstantTime.Integers.sw)
;   (x:
;   FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite)
;     {FStar.Integers.within_bounds' s x}).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.ConstantTime.Integers.reveal (FStar.ConstantTime.Integers.hide x) == x ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let reveal_hide’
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
       (HasType @x0 (FStar.IFC.sl uu___69))
       (HasType @x1 (FStar.IFC.lattice_element uu___69 @x0))
       (HasType @x2 FStar.ConstantTime.Integers.sw)
       (HasType @x3 (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.ConstantTime.Integers.fst(50,30-50,32)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.ConstantTime.Integers.fsti(64,10-64,42); use=FStar.ConstantTime.Integers.fst(50,30-50,32)
              (or
               label_2
               ;; def=FStar.ConstantTime.Integers.fsti(64,10-64,42); use=FStar.ConstantTime.Integers.fst(50,30-50,32)
               (=
                (FStar.ConstantTime.Integers.reveal
                 uu___69
                 @x0
                 @x1
                 @x2
                 (FStar.ConstantTime.Integers.hide uu___69 @x0 @x1 @x2 @x3))
                @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.ConstantTime.Integers.fst(50,30-50,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.ConstantTime.Integers.fst(50,30-50,32)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.ConstantTime.Integers.fst(50,30-50,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.ConstantTime.Integers.fst(50,30-50,32)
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

; QUERY ID: (FStar.ConstantTime.Integers.reveal_hide, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___86 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (sl: FStar.IFC.sl)
;   (l: FStar.IFC.lattice_element sl)
;   (s: FStar.ConstantTime.Integers.sw)
;   (x: FStar.ConstantTime.Integers.secret_int l s).
;   (* - Could not prove post-condition *)
;   forall (p: Prims.pure_post Prims.unit).
;     (forall (pure_result: Prims.unit).
;         FStar.ConstantTime.Integers.hide (FStar.ConstantTime.Integers.reveal x) == x ==>
;         p pure_result) ==>
;     (forall (any_result: Prims.unit). p any_result)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let hide_reveal’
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
       (HasType @x0 (FStar.IFC.sl uu___86))
       (HasType @x1 (FStar.IFC.lattice_element uu___86 @x0))
       (HasType @x2 FStar.ConstantTime.Integers.sw)
       (HasType @x3 (FStar.ConstantTime.Integers.secret_int uu___86 @x0 @x1 @x2)))
      ;; def=Prims.fst(373,4-373,44); use=Prims.fst(398,19-398,32)
      (forall ((@x4 Term))
       (! (implies
         (and
          (HasType @x4 (Prims.pure_post U_zero Prims.unit))
          ;; def=Prims.fst(409,36-409,97); use=FStar.ConstantTime.Integers.fst(51,30-51,32)
          (forall ((@x5 Term))
           (! (implies
             (and
              (or label_1 (HasType @x5 Prims.unit))
              ;; def=FStar.ConstantTime.Integers.fsti(70,10-70,32); use=FStar.ConstantTime.Integers.fst(51,30-51,32)
              (or
               label_2
               ;; def=FStar.ConstantTime.Integers.fsti(70,10-70,32); use=FStar.ConstantTime.Integers.fst(51,30-51,32)
               (=
                (FStar.ConstantTime.Integers.hide
                 uu___86
                 @x0
                 @x1
                 @x2
                 (FStar.ConstantTime.Integers.reveal uu___86 @x0 @x1 @x2 @x3))
                @x3)))
             ;; def=Prims.fst(409,83-409,96); use=FStar.ConstantTime.Integers.fst(51,30-51,32)
             (Valid
              ;; def=Prims.fst(409,83-409,96); use=FStar.ConstantTime.Integers.fst(51,30-51,32)
              (ApplyTT @x4 @x5)))
            :pattern
             (;; def=Prims.fst(409,83-409,96); use=FStar.ConstantTime.Integers.fst(51,30-51,32)
              (Valid
               ;; def=Prims.fst(409,83-409,96); use=FStar.ConstantTime.Integers.fst(51,30-51,32)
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

; QUERY ID: (FStar.ConstantTime.Integers.hide_reveal, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.IFC.__proj__SemiLattice__item__lub (Universe Term) Term)
(declare-fun FStar.IFC.__proj__SemiLattice__item__lub@tok (Universe) Term)
; projectee: semilattice   -> f:     (_: projectee.carrier -> _: projectee.carrier -> projectee.carrier)       {associative f /\ commutative f /\ idempotent f}
(declare-fun Tm_arrow_923d585f3a6afaae5f70fe07ea518962 (Universe) Term)
; _: projectee.carrier -> _: projectee.carrier -> projectee.carrier
(declare-fun Tm_arrow_ab8d29586078169f0e2268468360baa8 (Universe Term) Term)
(declare-fun Tm_refine_e395ab880c61cff9563b630f9d2fa7bd (Universe Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.IFC.op_let_Greater_Greater; Namespace FStar.IFC
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_019790a1ecf8e22297e72b4fb4768cae))
  :named @kick_partial_app_019790a1ecf8e22297e72b4fb4768cae))
; kick_partial_app
;;; Fact-ids: Name FStar.IFC.join; Namespace FStar.IFC
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_4833a8bab4873941c6d485c2732141ae))
  :named @kick_partial_app_4833a8bab4873941c6d485c2732141ae))
; kick_partial_app
;;; Fact-ids: Name FStar.IFC.lub; Namespace FStar.IFC
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_e87b111855a59bfff1a3a557276a530f))
  :named @kick_partial_app_e87b111855a59bfff1a3a557276a530f))
; interpretation_Tm_arrow_923d585f3a6afaae5f70fe07ea518962
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(54,5-58,95); use=FStar.IFC.fsti(54,5-58,95)
  (forall ((@x0 Term) (@u1 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_923d585f3a6afaae5f70fe07ea518962 @u1))
     (and
      ;; def=FStar.IFC.fsti(54,5-58,95); use=FStar.IFC.fsti(54,5-58,95)
      (forall ((@x2 Term))
       (! (implies
         (HasType @x2 (FStar.IFC.semilattice @u1))
         (HasType (ApplyTT @x0 @x2) (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u1 @x2)))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.IFC_interpretation_Tm_arrow_923d585f3a6afaae5f70fe07ea518962.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_923d585f3a6afaae5f70fe07ea518962 @u1)))
    :qid FStar.IFC_interpretation_Tm_arrow_923d585f3a6afaae5f70fe07ea518962))
  :named FStar.IFC_interpretation_Tm_arrow_923d585f3a6afaae5f70fe07ea518962))
; interpretation_Tm_arrow_ab8d29586078169f0e2268468360baa8
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u1 @x2))
     (and
      ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
      (forall ((@x3 Term) (@x4 Term))
       (! (implies
         (and
          (HasType @x3 (FStar.IFC.__proj__SemiLattice__item__carrier @u1 @x2))
          (HasType @x4 (FStar.IFC.__proj__SemiLattice__item__carrier @u1 @x2)))
         (HasType
          (ApplyTT (ApplyTT @x0 @x3) @x4)
          (FStar.IFC.__proj__SemiLattice__item__carrier @u1 @x2)))
        :pattern ((ApplyTT (ApplyTT @x0 @x3) @x4))
        :qid FStar.IFC_interpretation_Tm_arrow_ab8d29586078169f0e2268468360baa8.1))
      (IsTotFun @x0)
      ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
      (forall ((@x3 Term))
       (! (implies
         (HasType @x3 (FStar.IFC.__proj__SemiLattice__item__carrier @u1 @x2))
         (IsTotFun (ApplyTT @x0 @x3)))
        :pattern ((ApplyTT @x0 @x3))
        :qid FStar.IFC_interpretation_Tm_arrow_ab8d29586078169f0e2268468360baa8.2))))
    :pattern ((HasTypeZ @x0 (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u1 @x2)))
    :qid FStar.IFC_interpretation_Tm_arrow_ab8d29586078169f0e2268468360baa8))
  :named FStar.IFC_interpretation_Tm_arrow_ab8d29586078169f0e2268468360baa8))
; function token typing
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,6-58,9); use=FStar.IFC.fsti(58,6-58,9)
  (forall ((@u0 Universe))
   (! (HasType
     (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0)
     (Tm_arrow_923d585f3a6afaae5f70fe07ea518962 @u0))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub@tok @u0))
    :qid function_token_typing_FStar.IFC.__proj__SemiLattice__item__lub))
  :named function_token_typing_FStar.IFC.__proj__SemiLattice__item__lub))
; haseq for Tm_refine_e395ab880c61cff9563b630f9d2fa7bd
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Universe) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u0 @x1)))
     (Valid (Prims.hasEq @u0 (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u0 @x1))))
    :pattern ((Valid (Prims.hasEq @u0 (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u0 @x1))))
    :qid haseqTm_refine_e395ab880c61cff9563b630f9d2fa7bd))
  :named haseqTm_refine_e395ab880c61cff9563b630f9d2fa7bd))
; kinding_Tm_arrow_923d585f3a6afaae5f70fe07ea518962
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(54,5-58,95); use=FStar.IFC.fsti(54,5-58,95)
  (forall ((@u0 Universe))
   (! (HasType (Tm_arrow_923d585f3a6afaae5f70fe07ea518962 @u0) (Tm_type (U_succ @u0)))
    :pattern ((HasType (Tm_arrow_923d585f3a6afaae5f70fe07ea518962 @u0) (Tm_type (U_succ @u0))))
    :qid kinding_Tm_arrow_923d585f3a6afaae5f70fe07ea518962))
  :named kinding_Tm_arrow_923d585f3a6afaae5f70fe07ea518962))
; kinding_Tm_arrow_ab8d29586078169f0e2268468360baa8
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(55,4-55,15); use=FStar.IFC.fsti(55,4-55,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u0 @x1) (Tm_type @u0)))
    :qid kinding_Tm_arrow_ab8d29586078169f0e2268468360baa8))
  :named kinding_Tm_arrow_ab8d29586078169f0e2268468360baa8))
; Lemma: FStar.ConstantTime.Integers.hide_reveal
;;; Fact-ids: Name FStar.ConstantTime.Integers.hide_reveal; Namespace FStar.ConstantTime.Integers
(assert
 (! (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (FStar.IFC.sl @u0))
      (HasType @x2 (FStar.IFC.lattice_element @u0 @x1))
      (HasType @x3 FStar.ConstantTime.Integers.sw)
      (HasType @x4 (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3)))
     ;; def=FStar.ConstantTime.Integers.fsti(70,10-70,32); use=FStar.ConstantTime.Integers.fst(51,4-51,15)
     (=
      (FStar.ConstantTime.Integers.hide
       @u0
       @x1
       @x2
       @x3
       (FStar.ConstantTime.Integers.reveal @u0 @x1 @x2 @x3 @x4))
      @x4))
    :pattern ((FStar.ConstantTime.Integers.reveal @u0 @x1 @x2 @x3 @x4))
    :qid lemma_FStar.ConstantTime.Integers.hide_reveal))
  :named lemma_FStar.ConstantTime.Integers.hide_reveal))
; Projector equation
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,6-58,9); use=FStar.IFC.fsti(58,6-58,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1) (FStar.IFC.SemiLattice_@lub @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid proj_equation_FStar.IFC.SemiLattice_@lub))
  :named proj_equation_FStar.IFC.SemiLattice_@lub))
; refinement_interpretation
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (Tm_arrow_ab8d29586078169f0e2268468360baa8 @u2 @x3))
      ;; def=FStar.IFC.fsti(58,47-58,60); use=FStar.IFC.fsti(58,47-58,60)
      (Valid
       ;; def=FStar.IFC.fsti(58,47-58,60); use=FStar.IFC.fsti(58,47-58,60)
       (FStar.IFC.associative @u2 (FStar.IFC.__proj__SemiLattice__item__carrier @u2 @x3) @x1))
      ;; def=FStar.IFC.fsti(58,64-58,77); use=FStar.IFC.fsti(58,64-58,77)
      (Valid
       ;; def=FStar.IFC.fsti(58,64-58,77); use=FStar.IFC.fsti(58,64-58,77)
       (FStar.IFC.commutative @u2 (FStar.IFC.__proj__SemiLattice__item__carrier @u2 @x3) @x1))
      ;; def=FStar.IFC.fsti(58,81-58,93); use=FStar.IFC.fsti(58,81-58,93)
      (Valid
       ;; def=FStar.IFC.fsti(58,81-58,93); use=FStar.IFC.fsti(58,81-58,93)
       (FStar.IFC.idempotent @u2 (FStar.IFC.__proj__SemiLattice__item__carrier @u2 @x3) @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u2 @x3)))
    :qid refinement_interpretation_Tm_refine_e395ab880c61cff9563b630f9d2fa7bd))
  :named refinement_interpretation_Tm_refine_e395ab880c61cff9563b630f9d2fa7bd))
; refinement kinding
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,11-58,95); use=FStar.IFC.fsti(58,11-58,95)
  (forall ((@u0 Universe) (@x1 Term))
   (! (HasType (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u0 @x1) (Tm_type @u0))
    :pattern ((HasType (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u0 @x1) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_e395ab880c61cff9563b630f9d2fa7bd))
  :named refinement_kinding_Tm_refine_e395ab880c61cff9563b630f9d2fa7bd))
; Name-token correspondence
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,6-58,9); use=FStar.IFC.fsti(58,6-58,9)
  (forall ((@u0 Universe))
   (! ;; def=FStar.IFC.fsti(58,6-58,9); use=FStar.IFC.fsti(58,6-58,9)
    (forall ((@x1 Term))
     (! (=
       (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1)
       (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
      :pattern ((ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
      :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
      :qid token_correspondence_FStar.IFC.__proj__SemiLattice__item__lub.1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub@tok @u0))
    :qid token_correspondence_FStar.IFC.__proj__SemiLattice__item__lub))
  :named token_correspondence_FStar.IFC.__proj__SemiLattice__item__lub))
; free var typing
;;; Fact-ids: Name FStar.IFC.__proj__SemiLattice__item__lub; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(58,6-58,9); use=FStar.IFC.fsti(58,6-58,9)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (FStar.IFC.semilattice @u0))
     (HasType
      (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
      (Tm_refine_e395ab880c61cff9563b630f9d2fa7bd @u0 @x1)))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid typing_FStar.IFC.__proj__SemiLattice__item__lub))
  :named typing_FStar.IFC.__proj__SemiLattice__item__lub))
(push) ;; push{1
; universe local constant
(declare-fun uu___74 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_80a803e407d7a97f21f4b7b485b382fc))
  :named @kick_partial_app_80a803e407d7a97f21f4b7b485b382fc))




(declare-fun Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 (Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(46,11-46,34); use=FStar.ConstantTime.Integers.fsti(80,8-80,60)
  (forall ((@x0 Term))
   (! (HasType (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x0) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
  :named refinement_kinding_Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(46,11-46,34); use=FStar.ConstantTime.Integers.fsti(80,8-80,60)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x2))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite@tok)))
      ;; def=FStar.ConstantTime.Integers.fsti(46,17-46,34); use=FStar.ConstantTime.Integers.fsti(80,38-80,56)
      (or
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,38-80,44)
       (Valid
        ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,38-80,44)
        (FStar.Integers.within_bounds_ @x2 @x1))
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,50-80,56)
       (Valid
        ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,50-80,56)
        (FStar.Integers.within_bounds_ @x2 @x1)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x2)))
    :qid refinement_interpretation_Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
  :named refinement_interpretation_Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
; haseq for Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(46,11-46,34); use=FStar.ConstantTime.Integers.fsti(80,8-80,60)
  (forall ((@x0 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x0)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite@tok)))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x0))))
    :qid haseqTm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))
  :named haseqTm_refine_0a2c06db2bc62fa2c165ae5a4c921b37))




; Encoding query formula : forall (sl: FStar.IFC.sl)
;   (l0: FStar.IFC.lattice_element sl)
;   (s: FStar.ConstantTime.Integers.sw)
;   (x: FStar.ConstantTime.Integers.secret_int l0 s)
;   (l1: FStar.IFC.lattice_element sl).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (y: FStar.ConstantTime.Integers.secret_int (sl.lub l1 l0) s)
;     (any_result:
;     y:
;     FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite)
;       {FStar.Integers.within_bounds' s y}).
;     FStar.ConstantTime.Integers.reveal y == any_result ==>
;     (FStar.Integers.within_bounds' s (FStar.ConstantTime.Integers.reveal y) ==>
;       FStar.Integers.within_bounds' s (FStar.ConstantTime.Integers.reveal y) \/
;       FStar.Integers.within_bounds' s (FStar.ConstantTime.Integers.reveal y)) /\
;     (forall (return_val:
;         y:
;         FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite)
;           {FStar.Integers.within_bounds' s y \/ FStar.Integers.within_bounds' s y}).
;         return_val == FStar.ConstantTime.Integers.reveal y ==>
;         FStar.ConstantTime.Integers.reveal y == return_val ==>
;         (forall (any_result:
;             y:
;             FStar.Integers.int_t (FStar.Integers.Signed FStar.Integers.Winfinite)
;               {FStar.Integers.within_bounds' s y}).
;             FStar.ConstantTime.Integers.reveal x == any_result ==>
;             FStar.Integers.within_bounds' s (FStar.ConstantTime.Integers.reveal x) ==>
;             FStar.Integers.within_bounds' s (FStar.ConstantTime.Integers.reveal x) \/
;             FStar.Integers.within_bounds' s (FStar.ConstantTime.Integers.reveal x)))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.ConstantTime.Integers.promote’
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
   ;; def=FStar.ConstantTime.Integers.fsti(75,0-80,60); use=FStar.ConstantTime.Integers.fsti(75,0-80,60)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.IFC.sl uu___74))
       (HasType @x1 (FStar.IFC.lattice_element uu___74 @x0))
       (HasType @x2 FStar.ConstantTime.Integers.sw)
       (HasType @x3 (FStar.ConstantTime.Integers.secret_int uu___74 @x0 @x1 @x2))
       (HasType @x4 (FStar.IFC.lattice_element uu___74 @x0)))
      ;; def=FStar.ConstantTime.Integers.fsti(75,17-80,60); use=FStar.ConstantTime.Integers.fsti(75,17-80,60)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType
           @x5
           (FStar.ConstantTime.Integers.secret_int
            uu___74
            @x0
            (FStar.Ghost.hide
             uu___74
             (FStar.IFC.__proj__SemiLattice__item__carrier
              uu___74
              (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___74)
                (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
               (FStar.Ghost.reveal
                uu___74
                (FStar.IFC.__proj__SemiLattice__item__carrier
                 uu___74
                 (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                @x4))
              (FStar.Ghost.reveal
               uu___74
               (FStar.IFC.__proj__SemiLattice__item__carrier
                uu___74
                (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
               @x1)))
            @x2))
          (HasType @x6 (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x2))
          ;; def=FStar.ConstantTime.Integers.fsti(46,11-80,46); use=FStar.ConstantTime.Integers.fsti(80,8-80,60)
          (=
           (FStar.ConstantTime.Integers.reveal
            uu___74
            @x0
            (FStar.Ghost.hide
             uu___74
             (FStar.IFC.__proj__SemiLattice__item__carrier
              uu___74
              (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
             (ApplyTT
              (ApplyTT
               (ApplyTT
                (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___74)
                (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
               (FStar.Ghost.reveal
                uu___74
                (FStar.IFC.__proj__SemiLattice__item__carrier
                 uu___74
                 (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                @x4))
              (FStar.Ghost.reveal
               uu___74
               (FStar.IFC.__proj__SemiLattice__item__carrier
                uu___74
                (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
               @x1)))
            @x2
            @x5)
           @x6))
         ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(80,8-80,60)
         (and
          (implies
           ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,38-80,46)
           (Valid
            ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,38-80,46)
            (FStar.Integers.within_bounds_
             @x2
             (FStar.ConstantTime.Integers.reveal
              uu___74
              @x0
              (FStar.Ghost.hide
               uu___74
               (FStar.IFC.__proj__SemiLattice__item__carrier
                uu___74
                (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
               (ApplyTT
                (ApplyTT
                 (ApplyTT
                  (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___74)
                  (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                 (FStar.Ghost.reveal
                  uu___74
                  (FStar.IFC.__proj__SemiLattice__item__carrier
                   uu___74
                   (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                  @x4))
                (FStar.Ghost.reveal
                 uu___74
                 (FStar.IFC.__proj__SemiLattice__item__carrier
                  uu___74
                  (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                 @x1)))
              @x2
              @x5)))
           ;; def=FStar.ConstantTime.Integers.fsti(46,17-46,34); use=FStar.ConstantTime.Integers.fsti(80,38-80,46)
           (or
            label_1
            ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,38-80,44)
            (Valid
             ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,38-80,44)
             (FStar.Integers.within_bounds_
              @x2
              (FStar.ConstantTime.Integers.reveal
               uu___74
               @x0
               (FStar.Ghost.hide
                uu___74
                (FStar.IFC.__proj__SemiLattice__item__carrier
                 uu___74
                 (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___74)
                   (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                  (FStar.Ghost.reveal
                   uu___74
                   (FStar.IFC.__proj__SemiLattice__item__carrier
                    uu___74
                    (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                   @x4))
                 (FStar.Ghost.reveal
                  uu___74
                  (FStar.IFC.__proj__SemiLattice__item__carrier
                   uu___74
                   (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                  @x1)))
               @x2
               @x5)))
            ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,38-80,46)
            (Valid
             ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,38-80,46)
             (FStar.Integers.within_bounds_
              @x2
              (FStar.ConstantTime.Integers.reveal
               uu___74
               @x0
               (FStar.Ghost.hide
                uu___74
                (FStar.IFC.__proj__SemiLattice__item__carrier
                 uu___74
                 (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                (ApplyTT
                 (ApplyTT
                  (ApplyTT
                   (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___74)
                   (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                  (FStar.Ghost.reveal
                   uu___74
                   (FStar.IFC.__proj__SemiLattice__item__carrier
                    uu___74
                    (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                   @x4))
                 (FStar.Ghost.reveal
                  uu___74
                  (FStar.IFC.__proj__SemiLattice__item__carrier
                   uu___74
                   (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                  @x1)))
               @x2
               @x5)))))
          ;; def=Prims.fst(322,2-322,58); use=FStar.ConstantTime.Integers.fsti(80,8-80,60)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (Tm_refine_0a2c06db2bc62fa2c165ae5a4c921b37 @x2))
              ;; def=Prims.fst(322,26-322,41); use=FStar.ConstantTime.Integers.fsti(80,8-80,60)
              (=
               @x7
               (FStar.ConstantTime.Integers.reveal
                uu___74
                @x0
                (FStar.Ghost.hide
                 uu___74
                 (FStar.IFC.__proj__SemiLattice__item__carrier
                  uu___74
                  (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___74)
                    (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                   (FStar.Ghost.reveal
                    uu___74
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___74
                     (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                    @x4))
                  (FStar.Ghost.reveal
                   uu___74
                   (FStar.IFC.__proj__SemiLattice__item__carrier
                    uu___74
                    (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                   @x1)))
                @x2
                @x5))
              ;; def=Prims.fst(160,41-160,42); use=FStar.ConstantTime.Integers.fsti(80,8-80,60)
              (=
               (FStar.ConstantTime.Integers.reveal
                uu___74
                @x0
                (FStar.Ghost.hide
                 uu___74
                 (FStar.IFC.__proj__SemiLattice__item__carrier
                  uu___74
                  (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___74)
                    (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                   (FStar.Ghost.reveal
                    uu___74
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___74
                     (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                    @x4))
                  (FStar.Ghost.reveal
                   uu___74
                   (FStar.IFC.__proj__SemiLattice__item__carrier
                    uu___74
                    (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
                   @x1)))
                @x2
                @x5)
               @x7))
             ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(80,8-80,60)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 (Tm_refine_e21cb9f71b4a17800ae5217ae0735f6b @x2))
                 ;; def=FStar.ConstantTime.Integers.fsti(46,11-80,58); use=FStar.ConstantTime.Integers.fsti(80,8-80,60)
                 (= (FStar.ConstantTime.Integers.reveal uu___74 @x0 @x1 @x2 @x3) @x8)
                 ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,50-80,58)
                 (Valid
                  ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,50-80,58)
                  (FStar.Integers.within_bounds_
                   @x2
                   (FStar.ConstantTime.Integers.reveal uu___74 @x0 @x1 @x2 @x3))))
                ;; def=FStar.ConstantTime.Integers.fsti(46,17-46,34); use=FStar.ConstantTime.Integers.fsti(80,50-80,58)
                (or
                 label_2
                 ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,50-80,58)
                 (Valid
                  ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,50-80,58)
                  (FStar.Integers.within_bounds_
                   @x2
                   (FStar.ConstantTime.Integers.reveal uu___74 @x0 @x1 @x2 @x3)))
                 ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,50-80,56)
                 (Valid
                  ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(80,50-80,56)
                  (FStar.Integers.within_bounds_
                   @x2
                   (FStar.ConstantTime.Integers.reveal uu___74 @x0 @x1 @x2 @x3)))))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ConstantTime.Integers.promote, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.IFC.join (Universe Universe Term Term Term Term Term) Term)
(declare-fun
 Tm_refine_b020a54f8f5d339cd9d10bd10b895add
 (Universe Universe Term Term Term Term Term)
 Term)
; haseq for Tm_refine_b020a54f8f5d339cd9d10bd10b895add
;;; Fact-ids: Name FStar.IFC.join; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(115,10-115,72); use=FStar.IFC.fsti(115,10-115,72)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (Valid
      (Prims.hasEq @u1 (Tm_refine_b020a54f8f5d339cd9d10bd10b895add @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
     (Valid
      (Prims.hasEq
       @u1
       (FStar.IFC.protected
        @u0
        @u1
        @x2
        (FStar.Ghost.hide
         @u0
         (FStar.IFC.__proj__SemiLattice__item__carrier
          @u0
          (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x2))
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0)
            (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x2))
           (FStar.Ghost.reveal
            @u0
            (FStar.IFC.__proj__SemiLattice__item__carrier
             @u0
             (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x2))
            @x3))
          (FStar.Ghost.reveal
           @u0
           (FStar.IFC.__proj__SemiLattice__item__carrier
            @u0
            (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x2))
           @x4)))
        @x5))))
    :pattern
     ((Valid
       (Prims.hasEq @u1 (Tm_refine_b020a54f8f5d339cd9d10bd10b895add @u0 @u1 @x2 @x3 @x4 @x5 @x6))))
    :qid haseqTm_refine_b020a54f8f5d339cd9d10bd10b895add))
  :named haseqTm_refine_b020a54f8f5d339cd9d10bd10b895add))
; refinement_interpretation
;;; Fact-ids: Name FStar.IFC.join; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(115,10-115,72); use=FStar.IFC.fsti(115,10-115,72)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@x8 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_b020a54f8f5d339cd9d10bd10b895add @u2 @u3 @x4 @x5 @x6 @x7 @x8))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.IFC.protected
        @u2
        @u3
        @x4
        (FStar.Ghost.hide
         @u2
         (FStar.IFC.__proj__SemiLattice__item__carrier
          @u2
          (FStar.Ghost.reveal (U_succ @u2) (FStar.IFC.semilattice @u2) @x4))
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.IFC.__proj__SemiLattice__item__lub@tok @u2)
            (FStar.Ghost.reveal (U_succ @u2) (FStar.IFC.semilattice @u2) @x4))
           (FStar.Ghost.reveal
            @u2
            (FStar.IFC.__proj__SemiLattice__item__carrier
             @u2
             (FStar.Ghost.reveal (U_succ @u2) (FStar.IFC.semilattice @u2) @x4))
            @x5))
          (FStar.Ghost.reveal
           @u2
           (FStar.IFC.__proj__SemiLattice__item__carrier
            @u2
            (FStar.Ghost.reveal (U_succ @u2) (FStar.IFC.semilattice @u2) @x4))
           @x6)))
        @x7))
      ;; def=FStar.IFC.fsti(115,41-115,70); use=FStar.IFC.fsti(115,41-115,70)
      (=
       (FStar.IFC.reveal
        @u2
        @u3
        @x4
        (FStar.Ghost.hide
         @u2
         (FStar.IFC.__proj__SemiLattice__item__carrier
          @u2
          (FStar.Ghost.reveal (U_succ @u2) (FStar.IFC.semilattice @u2) @x4))
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.IFC.__proj__SemiLattice__item__lub@tok @u2)
            (FStar.Ghost.reveal (U_succ @u2) (FStar.IFC.semilattice @u2) @x4))
           (FStar.Ghost.reveal
            @u2
            (FStar.IFC.__proj__SemiLattice__item__carrier
             @u2
             (FStar.Ghost.reveal (U_succ @u2) (FStar.IFC.semilattice @u2) @x4))
            @x5))
          (FStar.Ghost.reveal
           @u2
           (FStar.IFC.__proj__SemiLattice__item__carrier
            @u2
            (FStar.Ghost.reveal (U_succ @u2) (FStar.IFC.semilattice @u2) @x4))
           @x6)))
        @x7
        @x1)
       (FStar.IFC.reveal
        @u2
        @u3
        @x4
        @x6
        @x7
        (FStar.IFC.reveal @u2 @u3 @x4 @x5 (FStar.IFC.protected @u2 @u3 @x4 @x6 @x7) @x8)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_b020a54f8f5d339cd9d10bd10b895add @u2 @u3 @x4 @x5 @x6 @x7 @x8)))
    :qid refinement_interpretation_Tm_refine_b020a54f8f5d339cd9d10bd10b895add))
  :named refinement_interpretation_Tm_refine_b020a54f8f5d339cd9d10bd10b895add))
; refinement kinding
;;; Fact-ids: Name FStar.IFC.join; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(115,10-115,72); use=FStar.IFC.fsti(115,10-115,72)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (HasType
     (Tm_refine_b020a54f8f5d339cd9d10bd10b895add @u0 @u1 @x2 @x3 @x4 @x5 @x6)
     (Tm_type @u1))
    :pattern
     ((HasType
       (Tm_refine_b020a54f8f5d339cd9d10bd10b895add @u0 @u1 @x2 @x3 @x4 @x5 @x6)
       (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_b020a54f8f5d339cd9d10bd10b895add))
  :named refinement_kinding_Tm_refine_b020a54f8f5d339cd9d10bd10b895add))
; free var typing
;;; Fact-ids: Name FStar.IFC.join; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(114,4-114,8); use=FStar.IFC.fsti(114,4-114,8)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (and
      (HasType @x2 (FStar.IFC.sl @u0))
      (HasType @x3 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x4 (FStar.IFC.lattice_element @u0 @x2))
      (HasType @x5 (Tm_type @u1))
      (HasType @x6 (FStar.IFC.protected @u0 @u1 @x2 @x3 (FStar.IFC.protected @u0 @u1 @x2 @x4 @x5))))
     (HasType
      (FStar.IFC.join @u0 @u1 @x2 @x3 @x4 @x5 @x6)
      (Tm_refine_b020a54f8f5d339cd9d10bd10b895add @u0 @u1 @x2 @x3 @x4 @x5 @x6)))
    :pattern ((FStar.IFC.join @u0 @u1 @x2 @x3 @x4 @x5 @x6))
    :qid typing_FStar.IFC.join))
  :named typing_FStar.IFC.join))
(push) ;; push{1
; universe local constant
(declare-fun uu___74 () Universe)
(declare-fun label_1 () Bool)
; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_80a803e407d7a97f21f4b7b485b382fc))
  :named @kick_partial_app_80a803e407d7a97f21f4b7b485b382fc))

; Encoding query formula : forall (sl: FStar.IFC.sl)
;   (l0: FStar.IFC.lattice_element sl)
;   (s: FStar.ConstantTime.Integers.sw)
;   (x: FStar.ConstantTime.Integers.secret_int l0 s)
;   (l1: FStar.IFC.lattice_element sl).
;   (* - Could not prove post-condition *)
;   FStar.IFC.reveal (FStar.IFC.join (FStar.IFC.hide x)) ==
;   FStar.IFC.reveal (FStar.IFC.reveal (FStar.IFC.hide x)) ==>
;   FStar.ConstantTime.Integers.reveal (FStar.IFC.join (FStar.IFC.hide x)) ==
;   FStar.ConstantTime.Integers.reveal x
; Context: While encoding a query
; While typechecking the top-level declaration ‘let promote’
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
       (HasType @x0 (FStar.IFC.sl uu___74))
       (HasType @x1 (FStar.IFC.lattice_element uu___74 @x0))
       (HasType @x2 FStar.ConstantTime.Integers.sw)
       (HasType @x3 (FStar.ConstantTime.Integers.secret_int uu___74 @x0 @x1 @x2))
       (HasType @x4 (FStar.IFC.lattice_element uu___74 @x0))
       ;; def=FStar.IFC.fsti(115,41-115,70); use=FStar.ConstantTime.Integers.fst(54,4-54,44)
       (=
        (FStar.IFC.reveal
         uu___74
         U_zero
         @x0
         (FStar.Ghost.hide
          uu___74
          (FStar.IFC.__proj__SemiLattice__item__carrier
           uu___74
           (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___74)
             (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
            (FStar.Ghost.reveal
             uu___74
             (FStar.IFC.__proj__SemiLattice__item__carrier
              uu___74
              (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
             @x4))
           (FStar.Ghost.reveal
            uu___74
            (FStar.IFC.__proj__SemiLattice__item__carrier
             uu___74
             (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
            @x1)))
         (FStar.Integers.int_t @x2)
         (FStar.IFC.join
          uu___74
          U_zero
          @x0
          @x4
          @x1
          (FStar.Integers.int_t @x2)
          (FStar.IFC.hide
           uu___74
           U_zero
           @x0
           @x4
           (FStar.ConstantTime.Integers.secret_int uu___74 @x0 @x1 @x2)
           @x3)))
        (FStar.IFC.reveal
         uu___74
         U_zero
         @x0
         @x1
         (FStar.Integers.int_t @x2)
         (FStar.IFC.reveal
          uu___74
          U_zero
          @x0
          @x4
          (FStar.IFC.protected uu___74 U_zero @x0 @x1 (FStar.Integers.int_t @x2))
          (FStar.IFC.hide
           uu___74
           U_zero
           @x0
           @x4
           (FStar.ConstantTime.Integers.secret_int uu___74 @x0 @x1 @x2)
           @x3)))))
      ;; def=FStar.ConstantTime.Integers.fsti(80,38-80,58); use=FStar.ConstantTime.Integers.fst(54,4-54,44)
      (or
       label_1
       ;; def=FStar.ConstantTime.Integers.fsti(80,38-80,58); use=FStar.ConstantTime.Integers.fst(54,4-54,44)
       (=
        (FStar.ConstantTime.Integers.reveal
         uu___74
         @x0
         (FStar.Ghost.hide
          uu___74
          (FStar.IFC.__proj__SemiLattice__item__carrier
           uu___74
           (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
          (ApplyTT
           (ApplyTT
            (ApplyTT
             (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___74)
             (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
            (FStar.Ghost.reveal
             uu___74
             (FStar.IFC.__proj__SemiLattice__item__carrier
              uu___74
              (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
             @x4))
           (FStar.Ghost.reveal
            uu___74
            (FStar.IFC.__proj__SemiLattice__item__carrier
             uu___74
             (FStar.Ghost.reveal (U_succ uu___74) (FStar.IFC.semilattice uu___74) @x0))
            @x1)))
         @x2
         (FStar.IFC.join
          uu___74
          U_zero
          @x0
          @x4
          @x1
          (FStar.Integers.int_t @x2)
          (FStar.IFC.hide
           uu___74
           U_zero
           @x0
           @x4
           (FStar.ConstantTime.Integers.secret_int uu___74 @x0 @x1 @x2)
           @x3)))
        (FStar.ConstantTime.Integers.reveal uu___74 @x0 @x1 @x2 @x3))))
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

; QUERY ID: (FStar.ConstantTime.Integers.promote, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ConstantTime.Integers.m (Universe Term Term Term Term) Term)
(declare-fun Prims.op_Addition (Term Term) Term)
; Equation for FStar.ConstantTime.Integers.m
;;; Fact-ids: Name FStar.ConstantTime.Integers.m; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(49,4-49,5); use=FStar.ConstantTime.Integers.fsti(49,4-49,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (=
     (FStar.ConstantTime.Integers.m @u0 @x1 @x2 @x3 @x4)
     (FStar.Integers.u @x3 (FStar.ConstantTime.Integers.reveal @u0 @x1 @x2 @x3 @x4)))
    :pattern ((FStar.ConstantTime.Integers.m @u0 @x1 @x2 @x3 @x4))
    :qid equation_FStar.ConstantTime.Integers.m))
  :named equation_FStar.ConstantTime.Integers.m))
;;; Fact-ids: Name Prims.op_Addition; Namespace Prims
(assert
 (! ;; def=Prims.fst(520,4-520,15); use=Prims.fst(520,4-520,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (Prims.op_Addition @x0 @x1) (BoxInt (+ (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1))))
    :pattern ((Prims.op_Addition @x0 @x1))
    :qid primitive_Prims.op_Addition))
  :named primitive_Prims.op_Addition))
; free var typing
;;; Fact-ids: Name FStar.ConstantTime.Integers.m; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(49,4-49,5); use=FStar.ConstantTime.Integers.fsti(49,4-49,5)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasType @x1 (FStar.IFC.sl @u0))
      (HasType @x2 (FStar.IFC.lattice_element @u0 @x1))
      (HasType @x3 FStar.ConstantTime.Integers.sw)
      (HasType @x4 (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3)))
     (HasType (FStar.ConstantTime.Integers.m @u0 @x1 @x2 @x3 @x4) (FStar.Integers.int_t @x3)))
    :pattern ((FStar.ConstantTime.Integers.m @u0 @x1 @x2 @x3 @x4))
    :qid typing_FStar.ConstantTime.Integers.m))
  :named typing_FStar.ConstantTime.Integers.m))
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
(declare-fun uu___131 () Universe)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_31c65df648c9331b3f5ec0595503faa5 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(98,13-98,56); use=FStar.ConstantTime.Integers.fsti(98,13-98,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
  :named refinement_kinding_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(98,13-98,56); use=FStar.ConstantTime.Integers.fsti(98,13-98,56)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ConstantTime.Integers.secret_int @u2 @x4 @x5 @x3))
      ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(98,34-98,36)
      (Valid
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(98,34-98,36)
       (FStar.Integers.within_bounds_
        @x3
        (Prims.op_Addition
         (FStar.Integers.v @x3 (FStar.ConstantTime.Integers.m @u2 @x4 @x5 @x3 @x6))
         (FStar.Integers.v @x3 (FStar.ConstantTime.Integers.m @u2 @x4 @x5 @x3 @x1)))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
  :named refinement_interpretation_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
; haseq for Tm_refine_31c65df648c9331b3f5ec0595503faa5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(98,13-98,56); use=FStar.ConstantTime.Integers.fsti(98,13-98,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.ConstantTime.Integers.secret_int @u0 @x2 @x3 @x1))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_31c65df648c9331b3f5ec0595503faa5))
  :named haseqTm_refine_31c65df648c9331b3f5ec0595503faa5))
; Encoding query formula : forall (sl: FStar.IFC.sl)
;   (l: FStar.IFC.lattice_element sl)
;   (s: FStar.ConstantTime.Integers.sw)
;   (x: FStar.ConstantTime.Integers.secret_int l s)
;   (y:
;   FStar.ConstantTime.Integers.secret_int l s
;     { FStar.Integers.within_bounds' s
;         (FStar.Integers.v (FStar.ConstantTime.Integers.m x) +
;           FStar.Integers.v (FStar.ConstantTime.Integers.m y)) }).
;   (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;   forall (z: FStar.ConstantTime.Integers.secret_int l s) (any_result: FStar.Integers.int_t s).
;     FStar.ConstantTime.Integers.m z == any_result ==>
;     (forall (any_result: FStar.Integers.int_t s).
;         FStar.ConstantTime.Integers.m x == any_result ==>
;         (forall (any_result: FStar.Integers.int_t s).
;             FStar.ConstantTime.Integers.m y == any_result ==>
;             FStar.Integers.within_bounds' s
;               (FStar.Integers.v (FStar.ConstantTime.Integers.m x) +
;                 FStar.Integers.v (FStar.ConstantTime.Integers.m y))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.ConstantTime.Integers.addition’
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
   ;; def=FStar.ConstantTime.Integers.fsti(94,0-99,46); use=FStar.ConstantTime.Integers.fsti(94,0-99,46)
   (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.IFC.sl uu___131))
       (HasType @x1 (FStar.IFC.lattice_element uu___131 @x0))
       (HasType @x2 FStar.ConstantTime.Integers.sw)
       (HasType @x3 (FStar.ConstantTime.Integers.secret_int uu___131 @x0 @x1 @x2))
       (HasType @x4 (Tm_refine_31c65df648c9331b3f5ec0595503faa5 uu___131 @x2 @x0 @x1 @x3)))
      ;; def=FStar.ConstantTime.Integers.fsti(94,18-99,46); use=FStar.ConstantTime.Integers.fsti(94,18-99,46)
      (forall ((@x5 Term) (@x6 Term))
       (! (implies
         (and
          (HasType @x5 (FStar.ConstantTime.Integers.secret_int uu___131 @x0 @x1 @x2))
          (HasType @x6 (FStar.Integers.int_t @x2))
          ;; def=Prims.fst(160,41-160,42); use=FStar.ConstantTime.Integers.fsti(99,10-99,46)
          (= (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x5) @x6))
         ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(99,10-99,46)
         (forall ((@x7 Term))
          (! (implies
            (and
             (HasType @x7 (FStar.Integers.int_t @x2))
             ;; def=FStar.Integers.fst(149,11-149,12); use=FStar.ConstantTime.Integers.fsti(99,10-99,46)
             (= (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x3) @x7))
            ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(99,10-99,46)
            (forall ((@x8 Term))
             (! (implies
               (and
                (HasType @x8 (FStar.Integers.int_t @x2))
                ;; def=FStar.Integers.fst(150,10-150,52); use=FStar.ConstantTime.Integers.fsti(99,39-99,44)
                (= (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x4) @x8))
               ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(99,41-99,44)
               (or
                label_1
                ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(99,41-99,44)
                (Valid
                 ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(99,41-99,44)
                 (FStar.Integers.within_bounds_
                  @x2
                  (Prims.op_Addition
                   (FStar.Integers.v @x2 (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x3))
                   (FStar.Integers.v @x2 (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x4)))))))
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

; QUERY ID: (FStar.ConstantTime.Integers.addition, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.IFC.map (Universe Universe Universe Term Term Term Term Term Term) Term)
(declare-fun FStar.Int128.add (Term Term) Term)
(declare-fun FStar.Int16.add (Term Term) Term)
(declare-fun FStar.Int32.add (Term Term) Term)
(declare-fun FStar.Int64.add (Term Term) Term)
(declare-fun FStar.Int8.add (Term Term) Term)
(declare-fun FStar.Integers.op_Plus (Term Term Term) Term)
(declare-fun FStar.UInt128.add (Term Term) Term)
(declare-fun FStar.UInt128.op_Plus_Hat (Term Term) Term)
(declare-fun FStar.UInt16.add (Term Term) Term)
(declare-fun FStar.UInt32.add (Term Term) Term)
(declare-fun FStar.UInt64.add (Term Term) Term)
(declare-fun FStar.UInt8.add (Term Term) Term)
; y: a{y == reveal x} -> b
(declare-fun
 Tm_arrow_e67364ef38b1671ee93a9bdaf00737be
 (Universe Universe Term Term Term Term Term Universe)
 Term)
(declare-fun Tm_refine_03c914b28d964e6bced1ef7a9aa09acc (Term Term) Term)
(declare-fun Tm_refine_200045f8615f23a9b7995d72ac63d949 (Term Term) Term)
(declare-fun
 Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9
 (Universe Universe Universe Term Term Term Term Term Term)
 Term)
(declare-fun Tm_refine_5aa5ab11c31de0febf935305a5c980c9 (Term Term) Term)
(declare-fun Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 (Universe Universe Term Term Term Term) Term)
(declare-fun Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99 (Term Term) Term)
(declare-fun Tm_refine_709aff84c75b0fff77dcbf3b529649dd (Term Term) Term)
(declare-fun Tm_refine_757070323c322caa5a4ae9914b0e605d (Term Term) Term)
(declare-fun Tm_refine_9de6182063933d00c254512ae9ad3990 (Term Term) Term)
(declare-fun Tm_refine_a28a6b882d97a365aa7f25893bfb4f13 (Term Term) Term)
(declare-fun Tm_refine_bc552b2c624e2add758b3ac761c0c563 (Term Term) Term)
(declare-fun Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 (Term Term) Term)
(declare-fun Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9 (Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.ConstantTime.Integers.promote; Namespace FStar.ConstantTime.Integers
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_ec8933861876d6a1827ae67f6b8b5a5f))
  :named @kick_partial_app_ec8933861876d6a1827ae67f6b8b5a5f))
; interpretation_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be
;;; Fact-ids: Name FStar.IFC.map; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(108,13-108,91); use=FStar.IFC.fsti(108,72-108,96)
  (forall
    ((@x0 Term)
     (@u1 Universe)
     (@u2 Universe)
     (@x3 Term)
     (@x4 Term)
     (@x5 Term)
     (@x6 Term)
     (@x7 Term)
     (@u8 Universe))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_e67364ef38b1671ee93a9bdaf00737be @u1 @u2 @x3 @x4 @x5 @x6 @x7 @u8))
     (and
      ;; def=FStar.IFC.fsti(108,13-108,91); use=FStar.IFC.fsti(108,72-108,96)
      (forall ((@x9 Term))
       (! (implies
         (HasType @x9 (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u1 @u2 @x3 @x4 @x5 @x6))
         (HasType (ApplyTT @x0 @x9) @x7))
        :pattern ((ApplyTT @x0 @x9))
        :qid FStar.IFC_interpretation_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be.1))
      (IsTotFun @x0)))
    :pattern
     ((HasTypeZ @x0 (Tm_arrow_e67364ef38b1671ee93a9bdaf00737be @u1 @u2 @x3 @x4 @x5 @x6 @x7 @u8)))
    :qid FStar.IFC_interpretation_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be))
  :named FStar.IFC_interpretation_Tm_arrow_e67364ef38b1671ee93a9bdaf00737be))
; Equation for FStar.Integers.op_Plus
;;; Fact-ids: Name FStar.Integers.op_Plus; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(148,6-148,7); use=FStar.Integers.fst(148,6-148,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Integers.op_Plus @x0 @x1 @x2)
     (let ((@lb3 @x0))
      (ite
       (and
        (is-FStar.Integers.Signed @lb3)
        (is-FStar.Integers.Winfinite (FStar.Integers.Signed_@_0 @lb3)))
       (Prims.op_Addition @x1 @x2)
       (ite
        (and
         (is-FStar.Integers.Unsigned @lb3)
         (is-FStar.Integers.W8 (FStar.Integers.Unsigned_@_0 @lb3)))
        (FStar.UInt8.add @x1 @x2)
        (ite
         (and
          (is-FStar.Integers.Unsigned @lb3)
          (is-FStar.Integers.W16 (FStar.Integers.Unsigned_@_0 @lb3)))
         (FStar.UInt16.add @x1 @x2)
         (ite
          (and
           (is-FStar.Integers.Unsigned @lb3)
           (is-FStar.Integers.W32 (FStar.Integers.Unsigned_@_0 @lb3)))
          (FStar.UInt32.add @x1 @x2)
          (ite
           (and
            (is-FStar.Integers.Unsigned @lb3)
            (is-FStar.Integers.W64 (FStar.Integers.Unsigned_@_0 @lb3)))
           (FStar.UInt64.add @x1 @x2)
           (ite
            (and
             (is-FStar.Integers.Unsigned @lb3)
             (is-FStar.Integers.W128 (FStar.Integers.Unsigned_@_0 @lb3)))
            (FStar.UInt128.op_Plus_Hat @x1 @x2)
            (ite
             (and
              (is-FStar.Integers.Signed @lb3)
              (is-FStar.Integers.W8 (FStar.Integers.Signed_@_0 @lb3)))
             (FStar.Int8.add @x1 @x2)
             (ite
              (and
               (is-FStar.Integers.Signed @lb3)
               (is-FStar.Integers.W16 (FStar.Integers.Signed_@_0 @lb3)))
              (FStar.Int16.add @x1 @x2)
              (ite
               (and
                (is-FStar.Integers.Signed @lb3)
                (is-FStar.Integers.W32 (FStar.Integers.Signed_@_0 @lb3)))
               (FStar.Int32.add @x1 @x2)
               (ite
                (and
                 (is-FStar.Integers.Signed @lb3)
                 (is-FStar.Integers.W64 (FStar.Integers.Signed_@_0 @lb3)))
                (FStar.Int64.add @x1 @x2)
                (ite
                 (and
                  (is-FStar.Integers.Signed @lb3)
                  (is-FStar.Integers.W128 (FStar.Integers.Signed_@_0 @lb3)))
                 (FStar.Int128.add @x1 @x2)
                 Tm_unit)))))))))))))
    :pattern ((FStar.Integers.op_Plus @x0 @x1 @x2))
    :qid equation_FStar.Integers.op_Plus))
  :named equation_FStar.Integers.op_Plus))
; Equation for FStar.UInt128.op_Plus_Hat
;;; Fact-ids: Name FStar.UInt128.op_Plus_Hat; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(141,36-141,47); use=FStar.UInt128.fsti(141,36-141,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.op_Plus_Hat @x0 @x1) (FStar.UInt128.add @x0 @x1))
    :pattern ((FStar.UInt128.op_Plus_Hat @x0 @x1))
    :qid equation_FStar.UInt128.op_Plus_Hat))
  :named equation_FStar.UInt128.op_Plus_Hat))
; haseq for Tm_refine_03c914b28d964e6bced1ef7a9aa09acc
;;; Fact-ids: Name FStar.Int8.add; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(53,27-53,28); use=FStar.Int8.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_03c914b28d964e6bced1ef7a9aa09acc @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Int8.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_03c914b28d964e6bced1ef7a9aa09acc @x0 @x1))))
    :qid haseqTm_refine_03c914b28d964e6bced1ef7a9aa09acc))
  :named haseqTm_refine_03c914b28d964e6bced1ef7a9aa09acc))
; haseq for Tm_refine_200045f8615f23a9b7995d72ac63d949
;;; Fact-ids: Name FStar.UInt128.add; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(38,28-38,29); use=FStar.UInt128.fsti(38,28-38,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_200045f8615f23a9b7995d72ac63d949 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt128.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_200045f8615f23a9b7995d72ac63d949 @x0 @x1))))
    :qid haseqTm_refine_200045f8615f23a9b7995d72ac63d949))
  :named haseqTm_refine_200045f8615f23a9b7995d72ac63d949))
; haseq for Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9
;;; Fact-ids: Name FStar.IFC.map; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(109,10-109,55); use=FStar.IFC.fsti(109,10-109,55)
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
   (! (iff
     (Valid
      (Prims.hasEq
       @u1
       (Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)))
     (Valid (Prims.hasEq @u1 (FStar.IFC.protected @u0 @u1 @x3 @x4 @x5))))
    :pattern
     ((Valid
       (Prims.hasEq
        @u1
        (Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))))
    :qid haseqTm_refine_4dc897bff3baf0d4a3f60779a45cbab9))
  :named haseqTm_refine_4dc897bff3baf0d4a3f60779a45cbab9))
; haseq for Tm_refine_5aa5ab11c31de0febf935305a5c980c9
;;; Fact-ids: Name FStar.Int32.add; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(53,27-53,28); use=FStar.Int32.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_5aa5ab11c31de0febf935305a5c980c9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Int32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_5aa5ab11c31de0febf935305a5c980c9 @x0 @x1))))
    :qid haseqTm_refine_5aa5ab11c31de0febf935305a5c980c9))
  :named haseqTm_refine_5aa5ab11c31de0febf935305a5c980c9))
; haseq for Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081
;;; Fact-ids: Name FStar.IFC.map; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(108,72-108,91); use=FStar.IFC.fsti(108,72-108,91)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid (Prims.hasEq @u0 (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u0 @u1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq @u0 @x4)))
    :pattern
     ((Valid (Prims.hasEq @u0 (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u0 @u1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
  :named haseqTm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
; haseq for Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99
;;; Fact-ids: Name FStar.UInt16.add; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(87,27-87,28); use=FStar.UInt16.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt16.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99 @x0 @x1))))
    :qid haseqTm_refine_6fc1cfeb1ee6b248d1fef572cc963c99))
  :named haseqTm_refine_6fc1cfeb1ee6b248d1fef572cc963c99))
; haseq for Tm_refine_709aff84c75b0fff77dcbf3b529649dd
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1))))
    :qid haseqTm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named haseqTm_refine_709aff84c75b0fff77dcbf3b529649dd))
; haseq for Tm_refine_757070323c322caa5a4ae9914b0e605d
;;; Fact-ids: Name FStar.Int128.add; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(53,27-53,28); use=FStar.Int128.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_757070323c322caa5a4ae9914b0e605d @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Int128.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_757070323c322caa5a4ae9914b0e605d @x0 @x1))))
    :qid haseqTm_refine_757070323c322caa5a4ae9914b0e605d))
  :named haseqTm_refine_757070323c322caa5a4ae9914b0e605d))
; haseq for Tm_refine_9de6182063933d00c254512ae9ad3990
;;; Fact-ids: Name FStar.Integers.op_Plus; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(150,10-150,52); use=FStar.Integers.fst(150,10-150,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9de6182063933d00c254512ae9ad3990 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Integers.int_t @x0))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9de6182063933d00c254512ae9ad3990 @x0 @x1))))
    :qid haseqTm_refine_9de6182063933d00c254512ae9ad3990))
  :named haseqTm_refine_9de6182063933d00c254512ae9ad3990))
; haseq for Tm_refine_a28a6b882d97a365aa7f25893bfb4f13
;;; Fact-ids: Name FStar.Int16.add; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(53,27-53,28); use=FStar.Int16.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a28a6b882d97a365aa7f25893bfb4f13 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Int16.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a28a6b882d97a365aa7f25893bfb4f13 @x0 @x1))))
    :qid haseqTm_refine_a28a6b882d97a365aa7f25893bfb4f13))
  :named haseqTm_refine_a28a6b882d97a365aa7f25893bfb4f13))
; haseq for Tm_refine_bc552b2c624e2add758b3ac761c0c563
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1))))
    :qid haseqTm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named haseqTm_refine_bc552b2c624e2add758b3ac761c0c563))
; haseq for Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3
;;; Fact-ids: Name FStar.Int64.add; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(53,27-53,28); use=FStar.Int64.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.Int64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x0 @x1))))
    :qid haseqTm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
  :named haseqTm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
; haseq for Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9
;;; Fact-ids: Name FStar.UInt8.add; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(87,27-87,28); use=FStar.UInt8.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt8.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9 @x0 @x1))))
    :qid haseqTm_refine_e7a8c22ddf5fa06051ce01d4308e93c9))
  :named haseqTm_refine_e7a8c22ddf5fa06051ce01d4308e93c9))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int8.add; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(53,27-53,28); use=FStar.Int8.fsti(53,27-53,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_03c914b28d964e6bced1ef7a9aa09acc @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int8.t Dummy_value))
      ;; def=FStar.Int8.fsti(55,21-55,36); use=FStar.Int8.fsti(55,21-55,36)
      (= (Prims.op_Addition (FStar.Int8.v @x2) (FStar.Int8.v @x3)) (FStar.Int8.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_03c914b28d964e6bced1ef7a9aa09acc @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_03c914b28d964e6bced1ef7a9aa09acc))
  :named refinement_interpretation_Tm_refine_03c914b28d964e6bced1ef7a9aa09acc))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt128.add; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(38,28-38,29); use=FStar.UInt128.fsti(38,28-38,29)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_200045f8615f23a9b7995d72ac63d949 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt128.t Dummy_value))
      ;; def=FStar.UInt128.fsti(40,21-40,36); use=FStar.UInt128.fsti(40,21-40,36)
      (= (Prims.op_Addition (FStar.UInt128.v @x2) (FStar.UInt128.v @x3)) (FStar.UInt128.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_200045f8615f23a9b7995d72ac63d949 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_200045f8615f23a9b7995d72ac63d949))
  :named refinement_interpretation_Tm_refine_200045f8615f23a9b7995d72ac63d949))
; refinement_interpretation
;;; Fact-ids: Name FStar.IFC.map; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(109,10-109,55); use=FStar.IFC.fsti(109,10-109,55)
  (forall
    ((@u0 Fuel)
     (@x1 Term)
     (@u2 Universe)
     (@u3 Universe)
     (@u4 Universe)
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
      (Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10))
     (and
      (HasTypeFuel @u0 @x1 (FStar.IFC.protected @u2 @u3 @x5 @x6 @x7))
      ;; def=FStar.IFC.fsti(109,29-109,53); use=FStar.IFC.fsti(109,29-109,53)
      (=
       (FStar.IFC.reveal @u2 @u3 @x5 @x6 @x7 @x1)
       (ApplyTT @x8 (FStar.IFC.reveal @u2 @u4 @x5 @x6 @x9 @x10)))))
    :pattern
     ((HasTypeFuel
       @u0
       @x1
       (Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9 @u2 @u3 @u4 @x5 @x6 @x7 @x8 @x9 @x10)))
    :qid refinement_interpretation_Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9))
  :named refinement_interpretation_Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int32.add; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(53,27-53,28); use=FStar.Int32.fsti(53,27-53,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_5aa5ab11c31de0febf935305a5c980c9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int32.t Dummy_value))
      ;; def=FStar.Int32.fsti(55,21-55,36); use=FStar.Int32.fsti(55,21-55,36)
      (= (Prims.op_Addition (FStar.Int32.v @x2) (FStar.Int32.v @x3)) (FStar.Int32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_5aa5ab11c31de0febf935305a5c980c9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_5aa5ab11c31de0febf935305a5c980c9))
  :named refinement_interpretation_Tm_refine_5aa5ab11c31de0febf935305a5c980c9))
; refinement_interpretation
;;; Fact-ids: Name FStar.IFC.map; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(108,72-108,91); use=FStar.IFC.fsti(108,72-108,91)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@u3 Universe) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u2 @u3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 @x6)
      ;; def=FStar.IFC.fsti(108,77-108,90); use=FStar.IFC.fsti(108,77-108,90)
      (= @x1 (FStar.IFC.reveal @u3 @u2 @x4 @x5 @x6 @x7))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u2 @u3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
  :named refinement_interpretation_Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt16.add; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(87,27-87,28); use=FStar.UInt16.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.UInt16.fsti(89,21-89,36); use=FStar.UInt16.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt16.v @x2) (FStar.UInt16.v @x3)) (FStar.UInt16.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99))
  :named refinement_interpretation_Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(89,21-89,36); use=FStar.UInt32.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt32.v @x2) (FStar.UInt32.v @x3)) (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named refinement_interpretation_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int128.add; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(53,27-53,28); use=FStar.Int128.fsti(53,27-53,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_757070323c322caa5a4ae9914b0e605d @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int128.t Dummy_value))
      ;; def=FStar.Int128.fsti(55,21-55,36); use=FStar.Int128.fsti(55,21-55,36)
      (= (Prims.op_Addition (FStar.Int128.v @x2) (FStar.Int128.v @x3)) (FStar.Int128.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_757070323c322caa5a4ae9914b0e605d @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_757070323c322caa5a4ae9914b0e605d))
  :named refinement_interpretation_Tm_refine_757070323c322caa5a4ae9914b0e605d))
; refinement_interpretation
;;; Fact-ids: Name FStar.Integers.op_Plus; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(150,10-150,52); use=FStar.Integers.fst(150,10-150,52)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9de6182063933d00c254512ae9ad3990 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Integers.int_t @x2))
      ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.Integers.fst(150,22-150,35)
      (Valid
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.Integers.fst(150,22-150,35)
       (FStar.Integers.within_bounds_
        @x2
        (Prims.op_Addition (FStar.Integers.v @x2 @x3) (FStar.Integers.v @x2 @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9de6182063933d00c254512ae9ad3990 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_9de6182063933d00c254512ae9ad3990))
  :named refinement_interpretation_Tm_refine_9de6182063933d00c254512ae9ad3990))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int16.add; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(53,27-53,28); use=FStar.Int16.fsti(53,27-53,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a28a6b882d97a365aa7f25893bfb4f13 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int16.t Dummy_value))
      ;; def=FStar.Int16.fsti(55,21-55,36); use=FStar.Int16.fsti(55,21-55,36)
      (= (Prims.op_Addition (FStar.Int16.v @x2) (FStar.Int16.v @x3)) (FStar.Int16.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a28a6b882d97a365aa7f25893bfb4f13 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a28a6b882d97a365aa7f25893bfb4f13))
  :named refinement_interpretation_Tm_refine_a28a6b882d97a365aa7f25893bfb4f13))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(89,21-89,36); use=FStar.UInt64.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt64.v @x2) (FStar.UInt64.v @x3)) (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named refinement_interpretation_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
; refinement_interpretation
;;; Fact-ids: Name FStar.Int64.add; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(53,27-53,28); use=FStar.Int64.fsti(53,27-53,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Int64.t Dummy_value))
      ;; def=FStar.Int64.fsti(55,21-55,36); use=FStar.Int64.fsti(55,21-55,36)
      (= (Prims.op_Addition (FStar.Int64.v @x2) (FStar.Int64.v @x3)) (FStar.Int64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
  :named refinement_interpretation_Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt8.add; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(87,27-87,28); use=FStar.UInt8.fsti(87,27-87,28)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.UInt8.fsti(89,21-89,36); use=FStar.UInt8.fsti(89,21-89,36)
      (= (Prims.op_Addition (FStar.UInt8.v @x2) (FStar.UInt8.v @x3)) (FStar.UInt8.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9))
  :named refinement_interpretation_Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9))
; refinement kinding
;;; Fact-ids: Name FStar.Int8.add; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(53,27-53,28); use=FStar.Int8.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_03c914b28d964e6bced1ef7a9aa09acc @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_03c914b28d964e6bced1ef7a9aa09acc @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_03c914b28d964e6bced1ef7a9aa09acc))
  :named refinement_kinding_Tm_refine_03c914b28d964e6bced1ef7a9aa09acc))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.add; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(38,28-38,29); use=FStar.UInt128.fsti(38,28-38,29)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_200045f8615f23a9b7995d72ac63d949 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_200045f8615f23a9b7995d72ac63d949 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_200045f8615f23a9b7995d72ac63d949))
  :named refinement_kinding_Tm_refine_200045f8615f23a9b7995d72ac63d949))
; refinement kinding
;;; Fact-ids: Name FStar.IFC.map; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(109,10-109,55); use=FStar.IFC.fsti(109,10-109,55)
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
   (! (HasType
     (Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
     (Tm_type @u1))
    :pattern
     ((HasType
       (Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9 @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
       (Tm_type @u1)))
    :qid refinement_kinding_Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9))
  :named refinement_kinding_Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9))
; refinement kinding
;;; Fact-ids: Name FStar.Int32.add; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(53,27-53,28); use=FStar.Int32.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_5aa5ab11c31de0febf935305a5c980c9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_5aa5ab11c31de0febf935305a5c980c9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_5aa5ab11c31de0febf935305a5c980c9))
  :named refinement_kinding_Tm_refine_5aa5ab11c31de0febf935305a5c980c9))
; refinement kinding
;;; Fact-ids: Name FStar.IFC.map; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(108,72-108,91); use=FStar.IFC.fsti(108,72-108,91)
  (forall ((@u0 Universe) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0))
    :pattern
     ((HasType (Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081 @u0 @u1 @x2 @x3 @x4 @x5) (Tm_type @u0)))
    :qid refinement_kinding_Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
  :named refinement_kinding_Tm_refine_6c1db7d9f0c8377fc546d2b13cd0a081))
; refinement kinding
;;; Fact-ids: Name FStar.UInt16.add; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(87,27-87,28); use=FStar.UInt16.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99))
  :named refinement_kinding_Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,27-87,28); use=FStar.UInt32.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
  :named refinement_kinding_Tm_refine_709aff84c75b0fff77dcbf3b529649dd))
; refinement kinding
;;; Fact-ids: Name FStar.Int128.add; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(53,27-53,28); use=FStar.Int128.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_757070323c322caa5a4ae9914b0e605d @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_757070323c322caa5a4ae9914b0e605d @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_757070323c322caa5a4ae9914b0e605d))
  :named refinement_kinding_Tm_refine_757070323c322caa5a4ae9914b0e605d))
; refinement kinding
;;; Fact-ids: Name FStar.Integers.op_Plus; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(150,10-150,52); use=FStar.Integers.fst(150,10-150,52)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_9de6182063933d00c254512ae9ad3990 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9de6182063933d00c254512ae9ad3990 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9de6182063933d00c254512ae9ad3990))
  :named refinement_kinding_Tm_refine_9de6182063933d00c254512ae9ad3990))
; refinement kinding
;;; Fact-ids: Name FStar.Int16.add; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(53,27-53,28); use=FStar.Int16.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a28a6b882d97a365aa7f25893bfb4f13 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a28a6b882d97a365aa7f25893bfb4f13 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a28a6b882d97a365aa7f25893bfb4f13))
  :named refinement_kinding_Tm_refine_a28a6b882d97a365aa7f25893bfb4f13))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,27-87,28); use=FStar.UInt64.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
  :named refinement_kinding_Tm_refine_bc552b2c624e2add758b3ac761c0c563))
; refinement kinding
;;; Fact-ids: Name FStar.Int64.add; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(53,27-53,28); use=FStar.Int64.fsti(53,27-53,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
  :named refinement_kinding_Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3))
; refinement kinding
;;; Fact-ids: Name FStar.UInt8.add; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(87,27-87,28); use=FStar.UInt8.fsti(87,27-87,28)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9))
  :named refinement_kinding_Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9))
; free var typing
;;; Fact-ids: Name FStar.IFC.map; Namespace FStar.IFC
(assert
 (! ;; def=FStar.IFC.fsti(108,4-108,7); use=FStar.IFC.fsti(108,4-108,7)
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
   (! (implies
     (and
      (HasType @x3 (Tm_type @u0))
      (HasType @x4 (Tm_type @u1))
      (HasType @x5 (FStar.IFC.sl @u2))
      (HasType @x6 (FStar.IFC.lattice_element @u2 @x5))
      (HasType @x7 (FStar.IFC.protected @u2 @u0 @x5 @x6 @x3))
      (HasType @x8 (Tm_arrow_e67364ef38b1671ee93a9bdaf00737be @u0 @u2 @x5 @x6 @x3 @x7 @x4 @u1)))
     (HasType
      (FStar.IFC.map @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8)
      (Tm_refine_4dc897bff3baf0d4a3f60779a45cbab9 @u2 @u1 @u0 @x5 @x6 @x4 @x8 @x3 @x7)))
    :pattern ((FStar.IFC.map @u0 @u1 @u2 @x3 @x4 @x5 @x6 @x7 @x8))
    :qid typing_FStar.IFC.map))
  :named typing_FStar.IFC.map))
; free var typing
;;; Fact-ids: Name FStar.Int128.add; Namespace FStar.Int128
(assert
 (! ;; def=FStar.Int128.fsti(53,4-53,7); use=FStar.Int128.fsti(53,4-53,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Int128.fsti(54,12-54,32); use=FStar.Int128.fsti(54,12-54,32)
      (Valid
       ;; def=FStar.Int128.fsti(54,12-54,32); use=FStar.Int128.fsti(54,12-54,32)
       (FStar.Int.size (Prims.op_Addition (FStar.Int128.v @x0) (FStar.Int128.v @x1)) (BoxInt 128)))
      (HasType @x0 (FStar.Int128.t Dummy_value))
      (HasType @x1 (FStar.Int128.t Dummy_value)))
     (HasType (FStar.Int128.add @x0 @x1) (Tm_refine_757070323c322caa5a4ae9914b0e605d @x0 @x1)))
    :pattern ((FStar.Int128.add @x0 @x1))
    :qid typing_FStar.Int128.add))
  :named typing_FStar.Int128.add))
; free var typing
;;; Fact-ids: Name FStar.Int16.add; Namespace FStar.Int16
(assert
 (! ;; def=FStar.Int16.fsti(53,4-53,7); use=FStar.Int16.fsti(53,4-53,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Int16.fsti(54,12-54,32); use=FStar.Int16.fsti(54,12-54,32)
      (Valid
       ;; def=FStar.Int16.fsti(54,12-54,32); use=FStar.Int16.fsti(54,12-54,32)
       (FStar.Int.size (Prims.op_Addition (FStar.Int16.v @x0) (FStar.Int16.v @x1)) (BoxInt 16)))
      (HasType @x0 (FStar.Int16.t Dummy_value))
      (HasType @x1 (FStar.Int16.t Dummy_value)))
     (HasType (FStar.Int16.add @x0 @x1) (Tm_refine_a28a6b882d97a365aa7f25893bfb4f13 @x0 @x1)))
    :pattern ((FStar.Int16.add @x0 @x1))
    :qid typing_FStar.Int16.add))
  :named typing_FStar.Int16.add))
; free var typing
;;; Fact-ids: Name FStar.Int32.add; Namespace FStar.Int32
(assert
 (! ;; def=FStar.Int32.fsti(53,4-53,7); use=FStar.Int32.fsti(53,4-53,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Int32.fsti(54,12-54,32); use=FStar.Int32.fsti(54,12-54,32)
      (Valid
       ;; def=FStar.Int32.fsti(54,12-54,32); use=FStar.Int32.fsti(54,12-54,32)
       (FStar.Int.size (Prims.op_Addition (FStar.Int32.v @x0) (FStar.Int32.v @x1)) (BoxInt 32)))
      (HasType @x0 (FStar.Int32.t Dummy_value))
      (HasType @x1 (FStar.Int32.t Dummy_value)))
     (HasType (FStar.Int32.add @x0 @x1) (Tm_refine_5aa5ab11c31de0febf935305a5c980c9 @x0 @x1)))
    :pattern ((FStar.Int32.add @x0 @x1))
    :qid typing_FStar.Int32.add))
  :named typing_FStar.Int32.add))
; free var typing
;;; Fact-ids: Name FStar.Int64.add; Namespace FStar.Int64
(assert
 (! ;; def=FStar.Int64.fsti(53,4-53,7); use=FStar.Int64.fsti(53,4-53,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Int64.fsti(54,12-54,32); use=FStar.Int64.fsti(54,12-54,32)
      (Valid
       ;; def=FStar.Int64.fsti(54,12-54,32); use=FStar.Int64.fsti(54,12-54,32)
       (FStar.Int.size (Prims.op_Addition (FStar.Int64.v @x0) (FStar.Int64.v @x1)) (BoxInt 64)))
      (HasType @x0 (FStar.Int64.t Dummy_value))
      (HasType @x1 (FStar.Int64.t Dummy_value)))
     (HasType (FStar.Int64.add @x0 @x1) (Tm_refine_cff33b8d55d1ab8b8408d67ea53401d3 @x0 @x1)))
    :pattern ((FStar.Int64.add @x0 @x1))
    :qid typing_FStar.Int64.add))
  :named typing_FStar.Int64.add))
; free var typing
;;; Fact-ids: Name FStar.Int8.add; Namespace FStar.Int8
(assert
 (! ;; def=FStar.Int8.fsti(53,4-53,7); use=FStar.Int8.fsti(53,4-53,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.Int8.fsti(54,12-54,32); use=FStar.Int8.fsti(54,12-54,32)
      (Valid
       ;; def=FStar.Int8.fsti(54,12-54,32); use=FStar.Int8.fsti(54,12-54,32)
       (FStar.Int.size (Prims.op_Addition (FStar.Int8.v @x0) (FStar.Int8.v @x1)) (BoxInt 8)))
      (HasType @x0 (FStar.Int8.t Dummy_value))
      (HasType @x1 (FStar.Int8.t Dummy_value)))
     (HasType (FStar.Int8.add @x0 @x1) (Tm_refine_03c914b28d964e6bced1ef7a9aa09acc @x0 @x1)))
    :pattern ((FStar.Int8.add @x0 @x1))
    :qid typing_FStar.Int8.add))
  :named typing_FStar.Int8.add))
; free var typing
;;; Fact-ids: Name FStar.Integers.op_Plus; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(148,6-148,7); use=FStar.Integers.fst(148,6-148,7)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 FStar.Integers.signed_width)
      (HasType @x1 (FStar.Integers.int_t @x0))
      (HasType @x2 (Tm_refine_9de6182063933d00c254512ae9ad3990 @x0 @x1)))
     (HasType (FStar.Integers.op_Plus @x0 @x1 @x2) (FStar.Integers.int_t @x0)))
    :pattern ((FStar.Integers.op_Plus @x0 @x1 @x2))
    :qid typing_FStar.Integers.op_Plus))
  :named typing_FStar.Integers.op_Plus))
; free var typing
;;; Fact-ids: Name FStar.UInt128.add; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(38,4-38,7); use=FStar.UInt128.fsti(38,4-38,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt128.fsti(39,12-39,32); use=FStar.UInt128.fsti(39,12-39,32)
      (Valid
       ;; def=FStar.UInt128.fsti(39,12-39,32); use=FStar.UInt128.fsti(39,12-39,32)
       (FStar.UInt.size
        (Prims.op_Addition (FStar.UInt128.v @x0) (FStar.UInt128.v @x1))
        (FStar.UInt128.n Dummy_value)))
      (HasType @x0 (FStar.UInt128.t Dummy_value))
      (HasType @x1 (FStar.UInt128.t Dummy_value)))
     (HasType (FStar.UInt128.add @x0 @x1) (Tm_refine_200045f8615f23a9b7995d72ac63d949 @x0 @x1)))
    :pattern ((FStar.UInt128.add @x0 @x1))
    :qid typing_FStar.UInt128.add))
  :named typing_FStar.UInt128.add))
; free var typing
;;; Fact-ids: Name FStar.UInt128.op_Plus_Hat; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(141,36-141,47); use=FStar.UInt128.fsti(141,36-141,47)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt128.fsti(39,12-39,32); use=FStar.UInt128.fsti(141,50-141,53)
      (Valid
       ;; def=FStar.UInt128.fsti(39,12-39,32); use=FStar.UInt128.fsti(141,50-141,53)
       (FStar.UInt.size
        (Prims.op_Addition (FStar.UInt128.v @x0) (FStar.UInt128.v @x1))
        (FStar.UInt128.n Dummy_value)))
      (HasType @x0 (FStar.UInt128.t Dummy_value))
      (HasType @x1 (FStar.UInt128.t Dummy_value)))
     (HasType
      (FStar.UInt128.op_Plus_Hat @x0 @x1)
      (Tm_refine_200045f8615f23a9b7995d72ac63d949 @x0 @x1)))
    :pattern ((FStar.UInt128.op_Plus_Hat @x0 @x1))
    :qid typing_FStar.UInt128.op_Plus_Hat))
  :named typing_FStar.UInt128.op_Plus_Hat))
; free var typing
;;; Fact-ids: Name FStar.UInt16.add; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(87,4-87,7); use=FStar.UInt16.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt16.fsti(88,12-88,32); use=FStar.UInt16.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt16.fsti(88,12-88,32); use=FStar.UInt16.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt16.v @x0) (FStar.UInt16.v @x1)) (BoxInt 16)))
      (HasType @x0 (FStar.UInt16.t Dummy_value))
      (HasType @x1 (FStar.UInt16.t Dummy_value)))
     (HasType (FStar.UInt16.add @x0 @x1) (Tm_refine_6fc1cfeb1ee6b248d1fef572cc963c99 @x0 @x1)))
    :pattern ((FStar.UInt16.add @x0 @x1))
    :qid typing_FStar.UInt16.add))
  :named typing_FStar.UInt16.add))
; free var typing
;;; Fact-ids: Name FStar.UInt32.add; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(87,4-87,7); use=FStar.UInt32.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.UInt32.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt32.fsti(88,12-88,32); use=FStar.UInt32.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt32.v @x0) (FStar.UInt32.v @x1)) (BoxInt 32)))
      (HasType @x0 (FStar.UInt32.t Dummy_value))
      (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.add @x0 @x1) (Tm_refine_709aff84c75b0fff77dcbf3b529649dd @x0 @x1)))
    :pattern ((FStar.UInt32.add @x0 @x1))
    :qid typing_FStar.UInt32.add))
  :named typing_FStar.UInt32.add))
; free var typing
;;; Fact-ids: Name FStar.UInt64.add; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(87,4-87,7); use=FStar.UInt64.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt64.fsti(88,12-88,32); use=FStar.UInt64.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt64.v @x0) (FStar.UInt64.v @x1)) (BoxInt 64)))
      (HasType @x0 (FStar.UInt64.t Dummy_value))
      (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.add @x0 @x1) (Tm_refine_bc552b2c624e2add758b3ac761c0c563 @x0 @x1)))
    :pattern ((FStar.UInt64.add @x0 @x1))
    :qid typing_FStar.UInt64.add))
  :named typing_FStar.UInt64.add))
; free var typing
;;; Fact-ids: Name FStar.UInt8.add; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(87,4-87,7); use=FStar.UInt8.fsti(87,4-87,7)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and
      ;; def=FStar.UInt8.fsti(88,12-88,32); use=FStar.UInt8.fsti(88,12-88,32)
      (Valid
       ;; def=FStar.UInt8.fsti(88,12-88,32); use=FStar.UInt8.fsti(88,12-88,32)
       (FStar.UInt.size (Prims.op_Addition (FStar.UInt8.v @x0) (FStar.UInt8.v @x1)) (BoxInt 8)))
      (HasType @x0 (FStar.UInt8.t Dummy_value))
      (HasType @x1 (FStar.UInt8.t Dummy_value)))
     (HasType (FStar.UInt8.add @x0 @x1) (Tm_refine_e7a8c22ddf5fa06051ce01d4308e93c9 @x0 @x1)))
    :pattern ((FStar.UInt8.add @x0 @x1))
    :qid typing_FStar.UInt8.add))
  :named typing_FStar.UInt8.add))
(push) ;; push{1
; universe local constant
(declare-fun uu___131 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
(declare-fun Tm_refine_31c65df648c9331b3f5ec0595503faa5 (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(68,13-68,56); use=FStar.ConstantTime.Integers.fst(68,13-68,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
  :named refinement_kinding_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(68,13-68,56); use=FStar.ConstantTime.Integers.fst(68,13-68,56)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ConstantTime.Integers.secret_int @u2 @x4 @x5 @x3))
      ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fst(68,34-68,36)
      (Valid
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fst(68,34-68,36)
       (FStar.Integers.within_bounds_
        @x3
        (Prims.op_Addition
         (FStar.Integers.v @x3 (FStar.ConstantTime.Integers.m @u2 @x4 @x5 @x3 @x6))
         (FStar.Integers.v @x3 (FStar.ConstantTime.Integers.m @u2 @x4 @x5 @x3 @x1)))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
  :named refinement_interpretation_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
; haseq for Tm_refine_31c65df648c9331b3f5ec0595503faa5
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(68,13-68,56); use=FStar.ConstantTime.Integers.fst(68,13-68,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.ConstantTime.Integers.secret_int @u0 @x2 @x3 @x1))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_31c65df648c9331b3f5ec0595503faa5))
  :named haseqTm_refine_31c65df648c9331b3f5ec0595503faa5))
(declare-fun Tm_refine_526c34ff8d539e01854c3e4983bf0e9b (Universe Term Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,30); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_526c34ff8d539e01854c3e4983bf0e9b))
  :named refinement_kinding_Tm_refine_526c34ff8d539e01854c3e4983bf0e9b))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,30); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Integers.int_t @x5))
      ;; def=FStar.IFC.fsti(132,16-132,29); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
      (= @x1 (FStar.IFC.reveal @u2 U_zero @x3 @x4 (FStar.Integers.int_t @x5) @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_526c34ff8d539e01854c3e4983bf0e9b))
  :named refinement_interpretation_Tm_refine_526c34ff8d539e01854c3e4983bf0e9b))
; haseq for Tm_refine_526c34ff8d539e01854c3e4983bf0e9b
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,30); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.Integers.int_t @x3))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_526c34ff8d539e01854c3e4983bf0e9b))
  :named haseqTm_refine_526c34ff8d539e01854c3e4983bf0e9b))


; kick_partial_app
;;; Fact-ids: 
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_0a6ea4874df865d4821a3f2b43fec7c0))
  :named @kick_partial_app_0a6ea4874df865d4821a3f2b43fec7c0))
; y: int_t s {y == IFC.reveal x} -> protected (sl.lub l l) (int_t s)
(declare-fun Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 (Universe Term Term Term Term) Term)
; kinding_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2))
  :named kinding_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u2 @x3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u2 @x3 @x4 @x5 @x6)))
    :qid FStar.ConstantTime.Integers_pre_typing_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2))
  :named FStar.ConstantTime.Integers_pre_typing_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2))
; interpretation_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u1 @x2 @x3 @x4 @x5))
         (HasType
          (ApplyTT @x0 @x6)
          (FStar.IFC.protected
           @u1
           U_zero
           @x2
           (FStar.Ghost.hide
            @u1
            (FStar.IFC.__proj__SemiLattice__item__carrier
             @u1
             (FStar.Ghost.reveal (U_succ @u1) (FStar.IFC.semilattice @u1) @x2))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.IFC.__proj__SemiLattice__item__lub@tok @u1)
               (FStar.Ghost.reveal (U_succ @u1) (FStar.IFC.semilattice @u1) @x2))
              (FStar.Ghost.reveal
               @u1
               (FStar.IFC.__proj__SemiLattice__item__carrier
                @u1
                (FStar.Ghost.reveal (U_succ @u1) (FStar.IFC.semilattice @u1) @x2))
               @x3))
             (FStar.Ghost.reveal
              @u1
              (FStar.IFC.__proj__SemiLattice__item__carrier
               @u1
               (FStar.Ghost.reveal (U_succ @u1) (FStar.IFC.semilattice @u1) @x2))
              @x3)))
           (FStar.Integers.int_t @x4))))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.ConstantTime.Integers_interpretation_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.ConstantTime.Integers_interpretation_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2))
  :named FStar.ConstantTime.Integers_interpretation_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2))









; b: y: int_t s {y == IFC.reveal y} -> protected l (int_t s)
(declare-fun Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 (Universe Term Term Term Term) Term)
; kinding_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(71,6-71,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7))
  :named kinding_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7))
; pretyping
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(71,6-71,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u2 @x3 @x4 @x5 @x6))
     (is-Tm_arrow (PreType @x1)))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u2 @x3 @x4 @x5 @x6)))
    :qid FStar.ConstantTime.Integers_pre_typing_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7))
  :named FStar.ConstantTime.Integers_pre_typing_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7))
; interpretation_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7
;;; Fact-ids: 
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(71,6-71,11)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(71,6-71,11)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u1 @x2 @x3 @x4 @x5))
         (HasType
          (ApplyTT @x0 @x6)
          (FStar.IFC.protected @u1 U_zero @x2 @x3 (FStar.Integers.int_t @x4))))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.ConstantTime.Integers_interpretation_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.ConstantTime.Integers_interpretation_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7))
  :named FStar.ConstantTime.Integers_interpretation_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7))
(declare-fun Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 (Universe Term Term Term Term Term) Term)
; typing_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(72,6-72,22); use=FStar.ConstantTime.Integers.fst(72,6-72,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852))
  :named typing_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852))
; interpretation_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(72,6-72,22); use=FStar.ConstantTime.Integers.fst(72,6-72,22)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (FStar.IFC.hide
      @u1
      U_zero
      @x2
      @x3
      (FStar.Integers.int_t @x4)
      (FStar.Integers.op_Plus @x4 @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852))
  :named interpretation_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852))



(declare-fun Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 (Universe Term Term Term Term Term) Term)
; typing_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(71,6-72,22); use=FStar.ConstantTime.Integers.fst(71,6-72,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75))
  :named typing_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75))
; interpretation_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(71,6-72,22); use=FStar.ConstantTime.Integers.fst(71,6-72,22)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (FStar.IFC.join
      @u1
      U_zero
      @x2
      @x3
      @x3
      (FStar.Integers.int_t @x4)
      (FStar.IFC.map
       U_zero
       U_zero
       @u1
       (FStar.Integers.int_t @x4)
       (FStar.IFC.protected @u1 U_zero @x2 @x3 (FStar.Integers.int_t @x4))
       @x2
       @x3
       @x6
       (Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 @u1 @x2 @x3 @x4 @x6 @x0))))
    :pattern ((ApplyTT (Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75))
  :named interpretation_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75))




















; Encoding query formula : forall (sl: FStar.IFC.sl)
;   (l: FStar.IFC.lattice_element sl)
;   (s: FStar.ConstantTime.Integers.sw)
;   (x: FStar.ConstantTime.Integers.secret_int l s)
;   (y:
;   FStar.ConstantTime.Integers.secret_int l s
;     { FStar.Integers.within_bounds' s
;         (FStar.Integers.v (FStar.ConstantTime.Integers.m x) +
;           FStar.Integers.v (FStar.ConstantTime.Integers.m y)) }).
;   (forall (z: FStar.ConstantTime.Integers.secret_int l s) (any_result: FStar.Integers.int_t s).
;       FStar.ConstantTime.Integers.m z == any_result ==>
;       (forall (any_result: FStar.Integers.int_t s).
;           FStar.ConstantTime.Integers.m x == any_result ==>
;           (forall (any_result: FStar.Integers.int_t s).
;               FStar.ConstantTime.Integers.m y == any_result ==>
;               FStar.Integers.within_bounds' s
;                 (FStar.Integers.v (FStar.ConstantTime.Integers.m x) +
;                   FStar.Integers.v (FStar.ConstantTime.Integers.m y))))) /\
;   (forall (a: y: FStar.Integers.int_t s {y == FStar.IFC.reveal x}).
;       (* - Could not prove post-condition *)
;       forall (b: y: FStar.Integers.int_t s {y == FStar.IFC.reveal y}).
;         (* - Could not prove post-condition *)
;         b == FStar.IFC.reveal y ==>
;         FStar.Integers.within_bounds' s (FStar.Integers.v a + FStar.Integers.v b)) /\
;   (forall (any_result:
;       (y: FStar.Integers.int_t s {y == FStar.IFC.reveal x}
;           -> FStar.IFC.protected (sl.lub l l) (FStar.Integers.int_t s))).
;       (fun a ->
;           FStar.IFC.join (FStar.IFC.map y
;                 (fun b -> FStar.IFC.hide (a + b) <: FStar.IFC.protected l (FStar.Integers.int_t s)))
;           <:
;           FStar.IFC.protected (sl.lub l l) (FStar.Integers.int_t s)) ==
;       any_result ==>
;       (forall (any_result: FStar.IFC.protected (sl.lub l (sl.lub l l)) (FStar.Integers.int_t s)).
;           FStar.IFC.join (FStar.IFC.map x
;                 (fun a ->
;                     FStar.IFC.join (FStar.IFC.map y
;                           (fun b ->
;                               FStar.IFC.hide (a + b)
;                               <:
;                               FStar.IFC.protected l (FStar.Integers.int_t s)))
;                     <:
;                     FStar.IFC.protected (sl.lub l l) (FStar.Integers.int_t s))) ==
;           any_result ==>
;           sl.lub l (sl.lub l l) == l /\
;           FStar.ConstantTime.Integers.m (FStar.IFC.join (FStar.IFC.map x
;                     (fun a ->
;                         FStar.IFC.join (FStar.IFC.map y
;                               (fun b ->
;                                   FStar.IFC.hide (a + b)
;                                   <:
;                                   FStar.IFC.protected l (FStar.Integers.int_t s)))
;                         <:
;                         FStar.IFC.protected (sl.lub l l) (FStar.Integers.int_t s)))) ==
;           FStar.ConstantTime.Integers.m x + FStar.ConstantTime.Integers.m y))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let addition’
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
       (HasType @x0 (FStar.IFC.sl uu___131))
       (HasType @x1 (FStar.IFC.lattice_element uu___131 @x0))
       (HasType @x2 FStar.ConstantTime.Integers.sw)
       (HasType @x3 (FStar.ConstantTime.Integers.secret_int uu___131 @x0 @x1 @x2))
       (HasType @x4 (Tm_refine_31c65df648c9331b3f5ec0595503faa5 uu___131 @x2 @x0 @x1 @x3)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fst(69,10-72,22)
      (and
       ;; def=FStar.ConstantTime.Integers.fst(70,6-72,22); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
       (forall ((@x5 Term) (@x6 Term))
        (! (implies
          (and
           (HasType @x5 (FStar.ConstantTime.Integers.secret_int uu___131 @x0 @x1 @x2))
           (HasType @x6 (FStar.Integers.int_t @x2))
           ;; def=Prims.fst(160,41-160,42); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
           (= (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x5) @x6))
          ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
          (forall ((@x7 Term))
           (! (implies
             (and
              (HasType @x7 (FStar.Integers.int_t @x2))
              ;; def=FStar.Integers.fst(149,11-149,12); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
              (= (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x3) @x7))
             ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
             (forall ((@x8 Term))
              (! (implies
                (and
                 (HasType @x8 (FStar.Integers.int_t @x2))
                 ;; def=FStar.Integers.fst(150,10-150,52); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
                 (= (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x4) @x8))
                ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fst(69,41-69,44)
                (or
                 label_1
                 ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
                 (Valid
                  ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
                  (FStar.Integers.within_bounds_
                   @x2
                   (Prims.op_Addition
                    (FStar.Integers.v @x2 (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x3))
                    (FStar.Integers.v @x2 (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x4)))))))
               :qid @query.3)))
            :qid @query.2)))
         :qid @query.1))
       ;; def=FStar.ConstantTime.Integers.fst(70,6-72,22); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b uu___131 @x0 @x1 @x2 @x3))
          ;; def=FStar.ConstantTime.Integers.fst(71,6-72,22); use=FStar.ConstantTime.Integers.fst(71,6-72,22)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b uu___131 @x0 @x1 @x2 @x4))
              ;; def=FStar.IFC.fsti(132,16-132,29); use=FStar.ConstantTime.Integers.fst(72,20-72,21)
              (= @x6 (FStar.IFC.reveal uu___131 U_zero @x0 @x1 (FStar.Integers.int_t @x2) @x4)))
             ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fst(72,20-72,21)
             (or
              label_2
              ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fst(72,20-72,21)
              (Valid
               ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fst(72,20-72,21)
               (FStar.Integers.within_bounds_
                @x2
                (Prims.op_Addition (FStar.Integers.v @x2 @x5) (FStar.Integers.v @x2 @x6))))))
            :qid @query.5)))
         :qid @query.4))
       ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 uu___131 @x0 @x1 @x2 @x3))
           ;; def=FStar.IFC.fsti(132,7-132,8); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
           (= (Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 uu___131 @x0 @x1 @x2 @x3 @x4) @x5))
          ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType
               @x6
               (FStar.IFC.protected
                uu___131
                U_zero
                @x0
                (FStar.Ghost.hide
                 uu___131
                 (FStar.IFC.__proj__SemiLattice__item__carrier
                  uu___131
                  (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___131)
                    (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                   (FStar.Ghost.reveal
                    uu___131
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___131
                     (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                    @x1))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___131)
                     (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                    (FStar.Ghost.reveal
                     uu___131
                     (FStar.IFC.__proj__SemiLattice__item__carrier
                      uu___131
                      (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                     @x1))
                   (FStar.Ghost.reveal
                    uu___131
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___131
                     (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                    @x1))))
                (FStar.Integers.int_t @x2)))
              ;; def=FStar.ConstantTime.Integers.fst(69,10-72,22); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
              (=
               (FStar.IFC.join
                uu___131
                U_zero
                @x0
                @x1
                (FStar.Ghost.hide
                 uu___131
                 (FStar.IFC.__proj__SemiLattice__item__carrier
                  uu___131
                  (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___131)
                    (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                   (FStar.Ghost.reveal
                    uu___131
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___131
                     (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                    @x1))
                  (FStar.Ghost.reveal
                   uu___131
                   (FStar.IFC.__proj__SemiLattice__item__carrier
                    uu___131
                    (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                   @x1)))
                (FStar.Integers.int_t @x2)
                (FStar.IFC.map
                 U_zero
                 U_zero
                 uu___131
                 (FStar.Integers.int_t @x2)
                 (FStar.IFC.protected
                  uu___131
                  U_zero
                  @x0
                  (FStar.Ghost.hide
                   uu___131
                   (FStar.IFC.__proj__SemiLattice__item__carrier
                    uu___131
                    (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___131)
                      (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                     (FStar.Ghost.reveal
                      uu___131
                      (FStar.IFC.__proj__SemiLattice__item__carrier
                       uu___131
                       (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                      @x1))
                    (FStar.Ghost.reveal
                     uu___131
                     (FStar.IFC.__proj__SemiLattice__item__carrier
                      uu___131
                      (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                     @x1)))
                  (FStar.Integers.int_t @x2))
                 @x0
                 @x1
                 @x3
                 (Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 uu___131 @x0 @x1 @x2 @x3 @x4)))
               @x6))
             ;; def=FStar.ConstantTime.Integers.fst(69,28-69,44); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
             (and
              ;; def=FStar.ConstantTime.Integers.fst(66,19-66,20); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
              (or
               label_3
               ;; def=FStar.ConstantTime.Integers.fst(66,19-66,20); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
               (=
                (FStar.Ghost.hide
                 uu___131
                 (FStar.IFC.__proj__SemiLattice__item__carrier
                  uu___131
                  (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___131)
                    (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                   (FStar.Ghost.reveal
                    uu___131
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___131
                     (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                    @x1))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___131)
                     (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                    (FStar.Ghost.reveal
                     uu___131
                     (FStar.IFC.__proj__SemiLattice__item__carrier
                      uu___131
                      (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                     @x1))
                   (FStar.Ghost.reveal
                    uu___131
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___131
                     (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                    @x1))))
                @x1))
              ;; def=FStar.ConstantTime.Integers.fst(69,28-69,44); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
              (or
               label_4
               ;; def=FStar.ConstantTime.Integers.fst(69,28-69,44); use=FStar.ConstantTime.Integers.fst(70,6-72,22)
               (=
                (FStar.ConstantTime.Integers.m
                 uu___131
                 @x0
                 @x1
                 @x2
                 (FStar.IFC.join
                  uu___131
                  U_zero
                  @x0
                  @x1
                  (FStar.Ghost.hide
                   uu___131
                   (FStar.IFC.__proj__SemiLattice__item__carrier
                    uu___131
                    (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___131)
                      (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                     (FStar.Ghost.reveal
                      uu___131
                      (FStar.IFC.__proj__SemiLattice__item__carrier
                       uu___131
                       (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                      @x1))
                    (FStar.Ghost.reveal
                     uu___131
                     (FStar.IFC.__proj__SemiLattice__item__carrier
                      uu___131
                      (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                     @x1)))
                  (FStar.Integers.int_t @x2)
                  (FStar.IFC.map
                   U_zero
                   U_zero
                   uu___131
                   (FStar.Integers.int_t @x2)
                   (FStar.IFC.protected
                    uu___131
                    U_zero
                    @x0
                    (FStar.Ghost.hide
                     uu___131
                     (FStar.IFC.__proj__SemiLattice__item__carrier
                      uu___131
                      (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___131)
                        (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                       (FStar.Ghost.reveal
                        uu___131
                        (FStar.IFC.__proj__SemiLattice__item__carrier
                         uu___131
                         (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                        @x1))
                      (FStar.Ghost.reveal
                       uu___131
                       (FStar.IFC.__proj__SemiLattice__item__carrier
                        uu___131
                        (FStar.Ghost.reveal (U_succ uu___131) (FStar.IFC.semilattice uu___131) @x0))
                       @x1)))
                    (FStar.Integers.int_t @x2))
                   @x0
                   @x1
                   @x3
                   (Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 uu___131 @x0 @x1 @x2 @x3 @x4))))
                (FStar.Integers.op_Plus
                 @x2
                 (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x3)
                 (FStar.ConstantTime.Integers.m uu___131 @x0 @x1 @x2 @x4))))))
            :qid @query.7)))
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
(echo "label_4")
(echo "label_3")
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ConstantTime.Integers.addition, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Integers.uu___is_Unsigned (Term) Term)
(declare-fun Tm_refine_2f33eaeacd7f7afb3221609236dd744b () Term)
; Discriminator equation
;;; Fact-ids: Name FStar.Integers.uu___is_Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@x0 Term))
   (! (= (FStar.Integers.uu___is_Unsigned @x0) (BoxBool (is-FStar.Integers.Unsigned @x0)))
    :pattern ((FStar.Integers.uu___is_Unsigned @x0))
    :qid disc_equation_FStar.Integers.Unsigned))
  :named disc_equation_FStar.Integers.Unsigned))
; haseq for Tm_refine_2f33eaeacd7f7afb3221609236dd744b
;;; Fact-ids: Name FStar.Integers.op_Star_Question; Namespace FStar.Integers
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_2f33eaeacd7f7afb3221609236dd744b))
   (Valid (Prims.hasEq U_zero FStar.Integers.signed_width)))
  :named haseqTm_refine_2f33eaeacd7f7afb3221609236dd744b))
; refinement_interpretation
;;; Fact-ids: Name FStar.Integers.op_Star_Question; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(291,11-291,58); use=FStar.Integers.fst(291,11-291,58)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
     (and
      (HasTypeFuel @u0 @x1 FStar.Integers.signed_width)
      ;; def=FStar.Integers.fst(291,18-291,30); use=FStar.Integers.fst(291,18-291,30)
      (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x1))
      ;; def=FStar.Integers.fst(291,34-291,56); use=FStar.Integers.fst(291,34-291,56)
      (not (= (FStar.Integers.width_of_sw @x1) FStar.Integers.W128@tok))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_2f33eaeacd7f7afb3221609236dd744b))
    :qid refinement_interpretation_Tm_refine_2f33eaeacd7f7afb3221609236dd744b))
  :named refinement_interpretation_Tm_refine_2f33eaeacd7f7afb3221609236dd744b))
; refinement kinding
;;; Fact-ids: Name FStar.Integers.op_Star_Question; Namespace FStar.Integers
(assert
 (! (HasType Tm_refine_2f33eaeacd7f7afb3221609236dd744b (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_2f33eaeacd7f7afb3221609236dd744b))
; free var typing
;;; Fact-ids: Name FStar.Integers.uu___is_Unsigned; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Integers.signed_width)
     (HasType (FStar.Integers.uu___is_Unsigned @x0) Prims.bool))
    :pattern ((FStar.Integers.uu___is_Unsigned @x0))
    :qid typing_FStar.Integers.uu___is_Unsigned))
  :named typing_FStar.Integers.uu___is_Unsigned))
(push) ;; push{1
; universe local constant
(declare-fun uu___111 () Universe)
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





; Encoding query formula : (forall (sl: FStar.IFC.sl) (l: FStar.IFC.lattice_element sl).
;     (forall (sw: FStar.Integers.signed_width). Unsigned? sw ==> Prims.hasEq FStar.Integers.width) /\
;     (forall (sw:
;         FStar.Integers.signed_width
;           {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128}).
;         (Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;           FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;           FStar.Integers.width_of_sw sw <> FStar.Integers.W128) /\
;         (forall (x: FStar.ConstantTime.Integers.secret_int l sw).
;             (* - Subtyping check failed\n  - Expected type sw\n    got type\n      sw:\n      FStar.Integers.signed_width\n        {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128} *)
;             Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;             FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;             FStar.Integers.width_of_sw sw <> FStar.Integers.W128))) /\
; (forall (sl: FStar.IFC.sl)
;     (l: FStar.IFC.lattice_element sl)
;     (sw:
;     FStar.Integers.signed_width
;       {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128})
;     (x: FStar.ConstantTime.Integers.secret_int l sw)
;     (y: FStar.ConstantTime.Integers.secret_int l sw).
;     (* - Subtyping check failed\n  - Expected type Type0 got type Type0 *)
;     (Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;       FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;       FStar.Integers.width_of_sw sw <> FStar.Integers.W128) /\
;     (forall (z: FStar.ConstantTime.Integers.secret_int l sw).
;         (Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;           FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;           FStar.Integers.width_of_sw sw <> FStar.Integers.W128) /\
;         (forall (any_result:
;             sw:
;             FStar.Integers.signed_width
;               {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128}).
;             sw == any_result ==>
;             (forall (any_result: FStar.Integers.int_t sw).
;                 FStar.ConstantTime.Integers.m z == any_result ==>
;                 (Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;                   Unsigned? sw) /\
;                 (forall (any_result:
;                     sw:
;                     FStar.Integers.signed_width
;                       {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128}).
;                     sw == any_result ==>
;                     (Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;                       FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;                       FStar.Integers.width_of_sw sw <> FStar.Integers.W128) /\
;                     (forall (any_result:
;                         sw:
;                         FStar.Integers.signed_width
;                           {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128}).
;                         sw == any_result ==>
;                         (forall (any_result: FStar.Integers.int_t sw).
;                             FStar.ConstantTime.Integers.m x == any_result ==>
;                             Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;                             FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;                             FStar.Integers.width_of_sw sw <> FStar.Integers.W128)))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘val FStar.ConstantTime.Integers.addition_mod’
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
   ;; def=FStar.ConstantTime.Integers.fsti(104,0-109,52); use=FStar.ConstantTime.Integers.fsti(104,0-109,52)
   (and
    ;; def=FStar.ConstantTime.Integers.fsti(104,0-109,52); use=FStar.ConstantTime.Integers.fsti(104,0-109,52)
    (forall ((@x0 Term) (@x1 Term))
     (! (implies
       (and
        (HasType @x0 (FStar.IFC.sl uu___111))
        (HasType @x1 (FStar.IFC.lattice_element uu___111 @x0)))
       ;; def=FStar.ConstantTime.Integers.fsti(104,0-109,52); use=FStar.ConstantTime.Integers.fsti(104,0-109,52)
       (and
        ;; def=FStar.ConstantTime.Integers.fsti(104,22-109,52); use=FStar.ConstantTime.Integers.fsti(104,22-109,52)
        (forall ((@x2 Term))
         (! (implies
           (and
            (HasType @x2 FStar.Integers.signed_width)
            ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,38); use=FStar.ConstantTime.Integers.fsti(106,26-106,38)
            (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2)))
           ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(106,60-106,64)
           (or
            label_1
            ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(106,60-106,64)
            (Valid
             ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(106,60-106,64)
             (Prims.hasEq U_zero FStar.Integers.width))))
          :qid @query.1))
        ;; def=FStar.ConstantTime.Integers.fsti(104,0-109,52); use=FStar.ConstantTime.Integers.fsti(104,0-109,52)
        (forall ((@x2 Term))
         (! (implies
           (HasType @x2 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
           ;; def=FStar.ConstantTime.Integers.fsti(104,0-109,52); use=FStar.ConstantTime.Integers.fsti(104,0-109,52)
           (and
            (implies
             ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,64); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
             (and
              ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,38); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
              (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
              ;; def=FStar.ConstantTime.Integers.fsti(106,42-106,64); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
              (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
             ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
             (and
              ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
              (or
               label_2
               ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
               (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
              ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
              (or
               label_3
               ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
               (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
            ;; def=FStar.ConstantTime.Integers.fsti(104,0-109,52); use=FStar.ConstantTime.Integers.fsti(104,0-109,52)
            (forall ((@x3 Term))
             (! (implies
               (and
                (HasType @x3 (FStar.ConstantTime.Integers.secret_int uu___111 @x0 @x1 @x2))
                ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,38); use=FStar.ConstantTime.Integers.fsti(108,35-108,37)
                (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
                ;; def=FStar.ConstantTime.Integers.fsti(106,42-106,64); use=FStar.ConstantTime.Integers.fsti(108,35-108,37)
                (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
               ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fsti(108,35-108,37)
               (and
                ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(108,35-108,37)
                (or
                 label_4
                 ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(108,35-108,37)
                 (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
                ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(108,35-108,37)
                (or
                 label_5
                 ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(108,35-108,37)
                 (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
              :qid @query.3))))
          :qid @query.2))))
      :qid @query))
    ;; def=FStar.ConstantTime.Integers.fsti(104,0-109,52); use=FStar.ConstantTime.Integers.fsti(104,0-109,52)
    (forall ((@x0 Term) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
     (! (implies
       (and
        (HasType @x0 (FStar.IFC.sl uu___111))
        (HasType @x1 (FStar.IFC.lattice_element uu___111 @x0))
        (HasType @x2 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
        (HasType @x3 (FStar.ConstantTime.Integers.secret_int uu___111 @x0 @x1 @x2))
        (HasType @x4 (FStar.ConstantTime.Integers.secret_int uu___111 @x0 @x1 @x2)))
       ;; def=FStar.ConstantTime.Integers.fsti(104,22-109,52); use=FStar.ConstantTime.Integers.fsti(104,22-109,52)
       (and
        (implies
         ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,64); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
         (and
          ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,38); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
          (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
          ;; def=FStar.ConstantTime.Integers.fsti(106,42-106,64); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
          (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
         ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
         (and
          ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
          (or
           label_6
           ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
           (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
          ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
          (or
           label_7
           ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
           (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
        ;; def=FStar.ConstantTime.Integers.fsti(104,22-109,52); use=FStar.ConstantTime.Integers.fsti(104,22-109,52)
        (forall ((@x5 Term))
         (! (implies
           (HasType @x5 (FStar.ConstantTime.Integers.secret_int uu___111 @x0 @x1 @x2))
           ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
           (and
            (implies
             ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,64); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
             (and
              ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,38); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
              (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
              ;; def=FStar.ConstantTime.Integers.fsti(106,42-106,64); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
              (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
             ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
             (and
              ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
              (or
               label_8
               ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
               (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
              ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
              (or
               label_9
               ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(109,26-109,28)
               (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
            ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
            (forall ((@x6 Term))
             (! (implies
               (and
                (HasType @x6 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
                ;; def=FStar.ConstantTime.Integers.fsti(49,35-106,21); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                (= @x2 @x6))
               ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
               (forall ((@x7 Term))
                (! (implies
                  (and
                   (HasType @x7 (FStar.Integers.int_t @x2))
                   ;; def=Prims.fst(160,41-160,42); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                   (= (FStar.ConstantTime.Integers.m uu___111 @x0 @x1 @x2 @x5) @x7))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                  (and
                   (implies
                    ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,64); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                    (and
                     ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,38); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                     (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
                     ;; def=FStar.ConstantTime.Integers.fsti(106,42-106,64); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                     (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
                    ;; def=FStar.Integers.fst(189,18-189,30); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
                    (or
                     label_10
                     ;; def=FStar.Integers.fst(189,18-189,30); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                     (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                   (forall ((@x8 Term))
                    (! (implies
                      (and
                       (HasType @x8 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
                       ;; def=FStar.Integers.fst(189,13-189,15); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                       (= @x2 @x8))
                      ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                      (and
                       (implies
                        ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,64); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                        (and
                         ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,38); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                         (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
                         ;; def=FStar.ConstantTime.Integers.fsti(106,42-106,64); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                         (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
                        ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                        (and
                         ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
                         (or
                          label_11
                          ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                          (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
                         ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(107,35-107,37)
                         (or
                          label_12
                          ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                          (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
                       ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                       (forall ((@x9 Term))
                        (! (implies
                          (and
                           (HasType @x9 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
                           ;; def=FStar.ConstantTime.Integers.fsti(49,35-106,21); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                           (= @x2 @x9))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                          (forall ((@x10 Term))
                           (! (implies
                             (and
                              (HasType @x10 (FStar.Integers.int_t @x2))
                              ;; def=FStar.Integers.fst(190,12-190,13); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                              (= (FStar.ConstantTime.Integers.m uu___111 @x0 @x1 @x2 @x3) @x10)
                              ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,38); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                              (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
                              ;; def=FStar.ConstantTime.Integers.fsti(106,42-106,64); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                              (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
                             ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                             (and
                              ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(108,35-108,37)
                              (or
                               label_13
                               ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                               (not
                                (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
                              ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(108,35-108,37)
                              (or
                               label_14
                               ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(109,10-109,52)
                               (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
                            :qid @query.10)))
                         :qid @query.9))))
                     :qid @query.8))))
                 :qid @query.7)))
              :qid @query.6))))
          :qid @query.5))))
      :qid @query.4))))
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

; QUERY ID: (FStar.ConstantTime.Integers.addition_mod, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.Integers.op_Plus_Percent (Term Term Term) Term)
(declare-fun FStar.UInt.add_mod (Term Term Term) Term)
(declare-fun FStar.UInt128.add_mod (Term Term) Term)
(declare-fun FStar.UInt128.op_Plus_Percent_Hat (Term Term) Term)
(declare-fun FStar.UInt16.add_mod (Term Term) Term)
(declare-fun FStar.UInt32.add_mod (Term Term) Term)
(declare-fun FStar.UInt64.add_mod (Term Term) Term)
(declare-fun FStar.UInt8.add_mod (Term Term) Term)
(declare-fun Prims.nonzero () Term)
(declare-fun Prims.op_Modulus (Term Term) Term)
; a: y: int_t s {y == IFC.reveal x} -> protected (lub l l) (int_t s)
(declare-fun Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 (Universe Term Term Term Term) Term)
; b: y: int_t s {y == IFC.reveal y} -> protected l (int_t s)
(declare-fun Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f () Term)
(declare-fun Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c (Term Term) Term)
(declare-fun Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9 () Term)
(declare-fun Tm_refine_2d98f2f5de361516da3dbd9f556509e2 (Term Term) Term)
(declare-fun Tm_refine_526c34ff8d539e01854c3e4983bf0e9b (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_a528e7088dc7771b5f67a6b9c65b45af (Term Term) Term)
(declare-fun Tm_refine_c5c06f774ce917320ace84c78a678f3a (Term Term) Term)
(declare-fun Tm_refine_edc8fb7e909853d860d4ab445ef31337 (Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_490875c11300d3fea0c0cdc1d665cd2d))
  :named @kick_partial_app_490875c11300d3fea0c0cdc1d665cd2d))
; interpretation_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u1 @x2 @x3 @x4 @x5))
         (HasType
          (ApplyTT @x0 @x6)
          (FStar.IFC.protected
           @u1
           U_zero
           @x2
           (FStar.Ghost.hide
            @u1
            (FStar.IFC.__proj__SemiLattice__item__carrier
             @u1
             (FStar.Ghost.reveal (U_succ @u1) (FStar.IFC.semilattice @u1) @x2))
            (ApplyTT
             (ApplyTT
              (ApplyTT
               (FStar.IFC.__proj__SemiLattice__item__lub@tok @u1)
               (FStar.Ghost.reveal (U_succ @u1) (FStar.IFC.semilattice @u1) @x2))
              (FStar.Ghost.reveal
               @u1
               (FStar.IFC.__proj__SemiLattice__item__carrier
                @u1
                (FStar.Ghost.reveal (U_succ @u1) (FStar.IFC.semilattice @u1) @x2))
               @x3))
             (FStar.Ghost.reveal
              @u1
              (FStar.IFC.__proj__SemiLattice__item__carrier
               @u1
               (FStar.Ghost.reveal (U_succ @u1) (FStar.IFC.semilattice @u1) @x2))
              @x3)))
           (FStar.Integers.int_t @x4))))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.ConstantTime.Integers_interpretation_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.ConstantTime.Integers_interpretation_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2))
  :named FStar.ConstantTime.Integers_interpretation_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2))
; interpretation_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(71,6-71,11)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u1 @x2 @x3 @x4 @x5))
     (and
      ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(71,6-71,11)
      (forall ((@x6 Term))
       (! (implies
         (HasType @x6 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u1 @x2 @x3 @x4 @x5))
         (HasType
          (ApplyTT @x0 @x6)
          (FStar.IFC.protected @u1 U_zero @x2 @x3 (FStar.Integers.int_t @x4))))
        :pattern ((ApplyTT @x0 @x6))
        :qid FStar.ConstantTime.Integers_interpretation_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u1 @x2 @x3 @x4 @x5)))
    :qid FStar.ConstantTime.Integers_interpretation_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7))
  :named FStar.ConstantTime.Integers_interpretation_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7))
; Equation for FStar.Integers.op_Plus_Percent
;;; Fact-ids: Name FStar.Integers.op_Plus_Percent; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(189,6-189,8); use=FStar.Integers.fst(189,6-189,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.Integers.op_Plus_Percent @x0 @x1 @x2)
     (let ((@lb3 @x0))
      (ite
       (is-FStar.Integers.Unsigned @lb3)
       (let ((@lb4 (FStar.Integers.Unsigned_@_0 @lb3)))
        (ite
         (is-FStar.Integers.W8 @lb4)
         (FStar.UInt8.add_mod @x1 @x2)
         (ite
          (is-FStar.Integers.W16 @lb4)
          (FStar.UInt16.add_mod @x1 @x2)
          (ite
           (is-FStar.Integers.W32 @lb4)
           (FStar.UInt32.add_mod @x1 @x2)
           (ite
            (is-FStar.Integers.W64 @lb4)
            (FStar.UInt64.add_mod @x1 @x2)
            (ite (is-FStar.Integers.W128 @lb4) (FStar.UInt128.op_Plus_Percent_Hat @x1 @x2) Tm_unit))))))
       Tm_unit)))
    :pattern ((FStar.Integers.op_Plus_Percent @x0 @x1 @x2))
    :qid equation_FStar.Integers.op_Plus_Percent))
  :named equation_FStar.Integers.op_Plus_Percent))
; Equation for FStar.UInt.add_mod
;;; Fact-ids: Name FStar.UInt.add_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(98,4-98,11); use=FStar.UInt.fsti(98,4-98,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (=
     (FStar.UInt.add_mod @x0 @x1 @x2)
     (Prims.op_Modulus (Prims.op_Addition @x1 @x2) (Prims.pow2 @x0)))
    :pattern ((FStar.UInt.add_mod @x0 @x1 @x2))
    :qid equation_FStar.UInt.add_mod))
  :named equation_FStar.UInt.add_mod))
; Equation for FStar.UInt128.op_Plus_Percent_Hat
;;; Fact-ids: Name FStar.UInt128.op_Plus_Percent_Hat; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(143,36-143,55); use=FStar.UInt128.fsti(143,36-143,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.UInt128.op_Plus_Percent_Hat @x0 @x1) (FStar.UInt128.add_mod @x0 @x1))
    :pattern ((FStar.UInt128.op_Plus_Percent_Hat @x0 @x1))
    :qid equation_FStar.UInt128.op_Plus_Percent_Hat))
  :named equation_FStar.UInt128.op_Plus_Percent_Hat))
; Equation for Prims.nonzero
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (= Prims.nonzero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f) :named equation_Prims.nonzero))
; function token typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named function_token_typing_Prims.nonzero))
; haseq for Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
   (Valid (Prims.hasEq U_zero Prims.int)))
  :named haseqTm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; haseq for Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c
;;; Fact-ids: Name FStar.UInt128.add_mod; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(47,32-47,33); use=FStar.UInt128.fsti(47,32-47,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt128.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c @x0 @x1))))
    :qid haseqTm_refine_0b9eeff4a539d64421bc9cdf6ccef56c))
  :named haseqTm_refine_0b9eeff4a539d64421bc9cdf6ccef56c))
; haseq for Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9
;;; Fact-ids: Name FStar.Integers.__proj__Unsigned__item___0; Namespace FStar.Integers
(assert
 (! (iff
   (Valid (Prims.hasEq U_zero Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
   (Valid (Prims.hasEq U_zero FStar.Integers.signed_width)))
  :named haseqTm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
; haseq for Tm_refine_2d98f2f5de361516da3dbd9f556509e2
;;; Fact-ids: Name FStar.UInt64.add_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(104,31-104,32); use=FStar.UInt64.fsti(104,31-104,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt64.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x0 @x1))))
    :qid haseqTm_refine_2d98f2f5de361516da3dbd9f556509e2))
  :named haseqTm_refine_2d98f2f5de361516da3dbd9f556509e2))
; haseq for Tm_refine_526c34ff8d539e01854c3e4983bf0e9b
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,30); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.Integers.int_t @x3))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_526c34ff8d539e01854c3e4983bf0e9b))
  :named haseqTm_refine_526c34ff8d539e01854c3e4983bf0e9b))
; haseq for Tm_refine_a528e7088dc7771b5f67a6b9c65b45af
;;; Fact-ids: Name FStar.UInt16.add_mod; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(104,31-104,32); use=FStar.UInt16.fsti(104,31-104,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_a528e7088dc7771b5f67a6b9c65b45af @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt16.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_a528e7088dc7771b5f67a6b9c65b45af @x0 @x1))))
    :qid haseqTm_refine_a528e7088dc7771b5f67a6b9c65b45af))
  :named haseqTm_refine_a528e7088dc7771b5f67a6b9c65b45af))
; haseq for Tm_refine_c5c06f774ce917320ace84c78a678f3a
;;; Fact-ids: Name FStar.UInt8.add_mod; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(104,31-104,32); use=FStar.UInt8.fsti(104,31-104,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_c5c06f774ce917320ace84c78a678f3a @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt8.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_c5c06f774ce917320ace84c78a678f3a @x0 @x1))))
    :qid haseqTm_refine_c5c06f774ce917320ace84c78a678f3a))
  :named haseqTm_refine_c5c06f774ce917320ace84c78a678f3a))
; haseq for Tm_refine_edc8fb7e909853d860d4ab445ef31337
;;; Fact-ids: Name FStar.UInt32.add_mod; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(104,31-104,32); use=FStar.UInt32.fsti(104,31-104,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_edc8fb7e909853d860d4ab445ef31337 @x0 @x1)))
     (Valid (Prims.hasEq U_zero (FStar.UInt32.t Dummy_value))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_edc8fb7e909853d860d4ab445ef31337 @x0 @x1))))
    :qid haseqTm_refine_edc8fb7e909853d860d4ab445ef31337))
  :named haseqTm_refine_edc8fb7e909853d860d4ab445ef31337))
; kinding_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2))
  :named kinding_Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2))
; kinding_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,48); use=FStar.ConstantTime.Integers.fst(71,6-71,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7))
  :named kinding_Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7))
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (not (= (BoxInt_proj_0 @x1) 0))
     (= (Prims.op_Modulus @x0 @x1) (BoxInt (mod (BoxInt_proj_0 @x0) (BoxInt_proj_0 @x1)))))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid primitive_Prims.op_Modulus))
  :named primitive_Prims.op_Modulus))
; refinement_interpretation
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! ;; def=Prims.fst(648,15-648,29); use=Prims.fst(648,15-648,29)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f)
     (and
      (HasTypeFuel @u0 @x1 Prims.int)
      ;; def=Prims.fst(648,22-648,28); use=Prims.fst(648,22-648,28)
      (not (= @x1 (BoxInt 0)))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
    :qid refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
  :named refinement_interpretation_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt128.add_mod; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(47,32-47,33); use=FStar.UInt128.fsti(47,32-47,33)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt128.t Dummy_value))
      ;; def=FStar.UInt128.fsti(49,21-49,47); use=FStar.UInt128.fsti(49,21-49,47)
      (=
       (Prims.op_Modulus
        (Prims.op_Addition (FStar.UInt128.v @x2) (FStar.UInt128.v @x3))
        (Prims.pow2 (FStar.UInt128.n Dummy_value)))
       (FStar.UInt128.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c))
  :named refinement_interpretation_Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c))
; refinement_interpretation
;;; Fact-ids: Name FStar.Integers.__proj__Unsigned__item___0; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9)
     (and
      (HasTypeFuel @u0 @x1 FStar.Integers.signed_width)
      ;; def=FStar.Integers.fst(52,4-52,12); use=FStar.Integers.fst(52,4-52,12)
      (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
    :qid refinement_interpretation_Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
  :named refinement_interpretation_Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt64.add_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(104,31-104,32); use=FStar.UInt64.fsti(104,31-104,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt64.t Dummy_value))
      ;; def=FStar.UInt64.fsti(106,21-106,57); use=FStar.UInt64.fsti(106,21-106,57)
      (=
       (FStar.UInt.add_mod (BoxInt 64) (FStar.UInt64.v @x2) (FStar.UInt64.v @x3))
       (FStar.UInt64.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_2d98f2f5de361516da3dbd9f556509e2))
  :named refinement_interpretation_Tm_refine_2d98f2f5de361516da3dbd9f556509e2))
; refinement_interpretation
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,30); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.Integers.int_t @x5))
      ;; def=FStar.IFC.fsti(132,16-132,29); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
      (= @x1 (FStar.IFC.reveal @u2 U_zero @x3 @x4 (FStar.Integers.int_t @x5) @x6))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_526c34ff8d539e01854c3e4983bf0e9b))
  :named refinement_interpretation_Tm_refine_526c34ff8d539e01854c3e4983bf0e9b))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt16.add_mod; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(104,31-104,32); use=FStar.UInt16.fsti(104,31-104,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_a528e7088dc7771b5f67a6b9c65b45af @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt16.t Dummy_value))
      ;; def=FStar.UInt16.fsti(106,21-106,57); use=FStar.UInt16.fsti(106,21-106,57)
      (=
       (FStar.UInt.add_mod (BoxInt 16) (FStar.UInt16.v @x2) (FStar.UInt16.v @x3))
       (FStar.UInt16.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_a528e7088dc7771b5f67a6b9c65b45af @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_a528e7088dc7771b5f67a6b9c65b45af))
  :named refinement_interpretation_Tm_refine_a528e7088dc7771b5f67a6b9c65b45af))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt8.add_mod; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(104,31-104,32); use=FStar.UInt8.fsti(104,31-104,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_c5c06f774ce917320ace84c78a678f3a @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt8.t Dummy_value))
      ;; def=FStar.UInt8.fsti(106,21-106,57); use=FStar.UInt8.fsti(106,21-106,57)
      (= (FStar.UInt.add_mod (BoxInt 8) (FStar.UInt8.v @x2) (FStar.UInt8.v @x3)) (FStar.UInt8.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_c5c06f774ce917320ace84c78a678f3a @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_c5c06f774ce917320ace84c78a678f3a))
  :named refinement_interpretation_Tm_refine_c5c06f774ce917320ace84c78a678f3a))
; refinement_interpretation
;;; Fact-ids: Name FStar.UInt32.add_mod; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(104,31-104,32); use=FStar.UInt32.fsti(104,31-104,32)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_edc8fb7e909853d860d4ab445ef31337 @x2 @x3))
     (and
      (HasTypeFuel @u0 @x1 (FStar.UInt32.t Dummy_value))
      ;; def=FStar.UInt32.fsti(106,21-106,57); use=FStar.UInt32.fsti(106,21-106,57)
      (=
       (FStar.UInt.add_mod (BoxInt 32) (FStar.UInt32.v @x2) (FStar.UInt32.v @x3))
       (FStar.UInt32.v @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_edc8fb7e909853d860d4ab445ef31337 @x2 @x3)))
    :qid refinement_interpretation_Tm_refine_edc8fb7e909853d860d4ab445ef31337))
  :named refinement_interpretation_Tm_refine_edc8fb7e909853d860d4ab445ef31337))
; refinement kinding
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_0766302b68bb44ab7aff8c4d8be0b46f))
; refinement kinding
;;; Fact-ids: Name FStar.UInt128.add_mod; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(47,32-47,33); use=FStar.UInt128.fsti(47,32-47,33)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c))
  :named refinement_kinding_Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c))
; refinement kinding
;;; Fact-ids: Name FStar.Integers.__proj__Unsigned__item___0; Namespace FStar.Integers
(assert
 (! (HasType Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9 (Tm_type U_zero))
  :named refinement_kinding_Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9))
; refinement kinding
;;; Fact-ids: Name FStar.UInt64.add_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(104,31-104,32); use=FStar.UInt64.fsti(104,31-104,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_2d98f2f5de361516da3dbd9f556509e2))
  :named refinement_kinding_Tm_refine_2d98f2f5de361516da3dbd9f556509e2))
; refinement kinding
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.IFC.fsti(132,11-132,30); use=FStar.ConstantTime.Integers.fst(70,6-70,11)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_526c34ff8d539e01854c3e4983bf0e9b))
  :named refinement_kinding_Tm_refine_526c34ff8d539e01854c3e4983bf0e9b))
; refinement kinding
;;; Fact-ids: Name FStar.UInt16.add_mod; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(104,31-104,32); use=FStar.UInt16.fsti(104,31-104,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_a528e7088dc7771b5f67a6b9c65b45af @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_a528e7088dc7771b5f67a6b9c65b45af @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_a528e7088dc7771b5f67a6b9c65b45af))
  :named refinement_kinding_Tm_refine_a528e7088dc7771b5f67a6b9c65b45af))
; refinement kinding
;;; Fact-ids: Name FStar.UInt8.add_mod; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(104,31-104,32); use=FStar.UInt8.fsti(104,31-104,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_c5c06f774ce917320ace84c78a678f3a @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_c5c06f774ce917320ace84c78a678f3a @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_c5c06f774ce917320ace84c78a678f3a))
  :named refinement_kinding_Tm_refine_c5c06f774ce917320ace84c78a678f3a))
; refinement kinding
;;; Fact-ids: Name FStar.UInt32.add_mod; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(104,31-104,32); use=FStar.UInt32.fsti(104,31-104,32)
  (forall ((@x0 Term) (@x1 Term))
   (! (HasType (Tm_refine_edc8fb7e909853d860d4ab445ef31337 @x0 @x1) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_edc8fb7e909853d860d4ab445ef31337 @x0 @x1) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_edc8fb7e909853d860d4ab445ef31337))
  :named refinement_kinding_Tm_refine_edc8fb7e909853d860d4ab445ef31337))
; free var typing
;;; Fact-ids: Name FStar.Integers.op_Plus_Percent; Namespace FStar.Integers
(assert
 (! ;; def=FStar.Integers.fst(189,6-189,8); use=FStar.Integers.fst(189,6-189,8)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9)
      (HasType @x1 (FStar.Integers.int_t @x0))
      (HasType @x2 (FStar.Integers.int_t @x0)))
     (HasType (FStar.Integers.op_Plus_Percent @x0 @x1 @x2) (FStar.Integers.int_t @x0)))
    :pattern ((FStar.Integers.op_Plus_Percent @x0 @x1 @x2))
    :qid typing_FStar.Integers.op_Plus_Percent))
  :named typing_FStar.Integers.op_Plus_Percent))
; free var typing
;;; Fact-ids: Name FStar.UInt.add_mod; Namespace FStar.UInt
(assert
 (! ;; def=FStar.UInt.fsti(98,4-98,11); use=FStar.UInt.fsti(98,4-98,11)
  (forall ((@x0 Term) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasType @x0 Prims.nat)
      (HasType @x1 (FStar.UInt.uint_t @x0))
      (HasType @x2 (FStar.UInt.uint_t @x0)))
     (HasType (FStar.UInt.add_mod @x0 @x1 @x2) (FStar.UInt.uint_t @x0)))
    :pattern ((FStar.UInt.add_mod @x0 @x1 @x2))
    :qid typing_FStar.UInt.add_mod))
  :named typing_FStar.UInt.add_mod))
; free var typing
;;; Fact-ids: Name FStar.UInt128.add_mod; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(47,4-47,11); use=FStar.UInt128.fsti(47,4-47,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt128.t Dummy_value)) (HasType @x1 (FStar.UInt128.t Dummy_value)))
     (HasType (FStar.UInt128.add_mod @x0 @x1) (Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c @x0 @x1)))
    :pattern ((FStar.UInt128.add_mod @x0 @x1))
    :qid typing_FStar.UInt128.add_mod))
  :named typing_FStar.UInt128.add_mod))
; free var typing
;;; Fact-ids: Name FStar.UInt128.op_Plus_Percent_Hat; Namespace FStar.UInt128
(assert
 (! ;; def=FStar.UInt128.fsti(143,36-143,55); use=FStar.UInt128.fsti(143,36-143,55)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt128.t Dummy_value)) (HasType @x1 (FStar.UInt128.t Dummy_value)))
     (HasType
      (FStar.UInt128.op_Plus_Percent_Hat @x0 @x1)
      (Tm_refine_0b9eeff4a539d64421bc9cdf6ccef56c @x0 @x1)))
    :pattern ((FStar.UInt128.op_Plus_Percent_Hat @x0 @x1))
    :qid typing_FStar.UInt128.op_Plus_Percent_Hat))
  :named typing_FStar.UInt128.op_Plus_Percent_Hat))
; free var typing
;;; Fact-ids: Name FStar.UInt16.add_mod; Namespace FStar.UInt16
(assert
 (! ;; def=FStar.UInt16.fsti(104,4-104,11); use=FStar.UInt16.fsti(104,4-104,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt16.t Dummy_value)) (HasType @x1 (FStar.UInt16.t Dummy_value)))
     (HasType (FStar.UInt16.add_mod @x0 @x1) (Tm_refine_a528e7088dc7771b5f67a6b9c65b45af @x0 @x1)))
    :pattern ((FStar.UInt16.add_mod @x0 @x1))
    :qid typing_FStar.UInt16.add_mod))
  :named typing_FStar.UInt16.add_mod))
; free var typing
;;; Fact-ids: Name FStar.UInt32.add_mod; Namespace FStar.UInt32
(assert
 (! ;; def=FStar.UInt32.fsti(104,4-104,11); use=FStar.UInt32.fsti(104,4-104,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt32.t Dummy_value)) (HasType @x1 (FStar.UInt32.t Dummy_value)))
     (HasType (FStar.UInt32.add_mod @x0 @x1) (Tm_refine_edc8fb7e909853d860d4ab445ef31337 @x0 @x1)))
    :pattern ((FStar.UInt32.add_mod @x0 @x1))
    :qid typing_FStar.UInt32.add_mod))
  :named typing_FStar.UInt32.add_mod))
; free var typing
;;; Fact-ids: Name FStar.UInt64.add_mod; Namespace FStar.UInt64
(assert
 (! ;; def=FStar.UInt64.fsti(104,4-104,11); use=FStar.UInt64.fsti(104,4-104,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt64.t Dummy_value)) (HasType @x1 (FStar.UInt64.t Dummy_value)))
     (HasType (FStar.UInt64.add_mod @x0 @x1) (Tm_refine_2d98f2f5de361516da3dbd9f556509e2 @x0 @x1)))
    :pattern ((FStar.UInt64.add_mod @x0 @x1))
    :qid typing_FStar.UInt64.add_mod))
  :named typing_FStar.UInt64.add_mod))
; free var typing
;;; Fact-ids: Name FStar.UInt8.add_mod; Namespace FStar.UInt8
(assert
 (! ;; def=FStar.UInt8.fsti(104,4-104,11); use=FStar.UInt8.fsti(104,4-104,11)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 (FStar.UInt8.t Dummy_value)) (HasType @x1 (FStar.UInt8.t Dummy_value)))
     (HasType (FStar.UInt8.add_mod @x0 @x1) (Tm_refine_c5c06f774ce917320ace84c78a678f3a @x0 @x1)))
    :pattern ((FStar.UInt8.add_mod @x0 @x1))
    :qid typing_FStar.UInt8.add_mod))
  :named typing_FStar.UInt8.add_mod))
; free var typing
;;; Fact-ids: Name Prims.nonzero; Namespace Prims
(assert
 (! (HasType Prims.nonzero (Tm_type U_zero)) :named typing_Prims.nonzero))
; free var typing
;;; Fact-ids: Name Prims.op_Modulus; Namespace Prims
(assert
 (! ;; def=Prims.fst(659,4-659,14); use=Prims.fst(659,4-659,14)
  (forall ((@x0 Term) (@x1 Term))
   (! (implies
     (and (HasType @x0 Prims.int) (HasType @x1 Prims.nonzero))
     (HasType (Prims.op_Modulus @x0 @x1) Prims.int))
    :pattern ((Prims.op_Modulus @x0 @x1))
    :qid typing_Prims.op_Modulus))
  :named typing_Prims.op_Modulus))
(push) ;; push{1
; universe local constant
(declare-fun uu___111 () Universe)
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
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_59f87e67988e501e8e535b4b2fc2756b))
  :named @kick_partial_app_59f87e67988e501e8e535b4b2fc2756b))











(declare-fun Tm_abs_2a0ca6dabc593086647a11e771108331 (Universe Term Term Term Term Term) Term)
; typing_Tm_abs_2a0ca6dabc593086647a11e771108331
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(84,6-84,23); use=FStar.ConstantTime.Integers.fst(84,6-84,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_2a0ca6dabc593086647a11e771108331 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_2a0ca6dabc593086647a11e771108331 @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_2a0ca6dabc593086647a11e771108331))
  :named typing_Tm_abs_2a0ca6dabc593086647a11e771108331))
; interpretation_Tm_abs_2a0ca6dabc593086647a11e771108331
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(84,6-84,23); use=FStar.ConstantTime.Integers.fst(84,6-84,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_2a0ca6dabc593086647a11e771108331 @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (FStar.IFC.hide
      @u1
      U_zero
      @x2
      @x3
      (FStar.Integers.int_t @x4)
      (FStar.Integers.op_Plus_Percent @x4 @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_2a0ca6dabc593086647a11e771108331 @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_2a0ca6dabc593086647a11e771108331))
  :named interpretation_Tm_abs_2a0ca6dabc593086647a11e771108331))



(declare-fun Tm_abs_8c9347fe812cba85779d4d47714ff197 (Universe Term Term Term Term Term) Term)
; typing_Tm_abs_8c9347fe812cba85779d4d47714ff197
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(83,6-84,23); use=FStar.ConstantTime.Integers.fst(83,6-84,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_8c9347fe812cba85779d4d47714ff197 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_8c9347fe812cba85779d4d47714ff197 @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_8c9347fe812cba85779d4d47714ff197))
  :named typing_Tm_abs_8c9347fe812cba85779d4d47714ff197))
; interpretation_Tm_abs_8c9347fe812cba85779d4d47714ff197
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(83,6-84,23); use=FStar.ConstantTime.Integers.fst(83,6-84,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_8c9347fe812cba85779d4d47714ff197 @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (FStar.IFC.join
      @u1
      U_zero
      @x2
      @x3
      @x3
      (FStar.Integers.int_t @x4)
      (FStar.IFC.map
       U_zero
       U_zero
       @u1
       (FStar.Integers.int_t @x4)
       (FStar.IFC.protected @u1 U_zero @x2 @x3 (FStar.Integers.int_t @x4))
       @x2
       @x3
       @x6
       (Tm_abs_2a0ca6dabc593086647a11e771108331 @u1 @x2 @x3 @x4 @x6 @x0))))
    :pattern ((ApplyTT (Tm_abs_8c9347fe812cba85779d4d47714ff197 @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_8c9347fe812cba85779d4d47714ff197))
  :named interpretation_Tm_abs_8c9347fe812cba85779d4d47714ff197))




















; Encoding query formula : forall (sl: FStar.IFC.sl)
;   (l: FStar.IFC.lattice_element sl)
;   (sw:
;   FStar.Integers.signed_width{Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128})
;   (x: FStar.ConstantTime.Integers.secret_int l sw)
;   (y: FStar.ConstantTime.Integers.secret_int l sw).
;   (Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;     FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;     FStar.Integers.width_of_sw sw <> FStar.Integers.W128) /\
;   (forall (z: FStar.ConstantTime.Integers.secret_int l sw).
;       (Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;         FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;         FStar.Integers.width_of_sw sw <> FStar.Integers.W128) /\
;       (forall (any_result:
;           sw:
;           FStar.Integers.signed_width
;             {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128}).
;           sw == any_result ==>
;           (forall (any_result: FStar.Integers.int_t sw).
;               FStar.ConstantTime.Integers.m z == any_result ==>
;               (Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==> Unsigned? sw
;               ) /\
;               (forall (any_result:
;                   sw:
;                   FStar.Integers.signed_width
;                     {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128}).
;                   sw == any_result ==>
;                   (Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;                     FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;                     FStar.Integers.width_of_sw sw <> FStar.Integers.W128) /\
;                   (forall (any_result:
;                       sw:
;                       FStar.Integers.signed_width
;                         {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128}).
;                       sw == any_result ==>
;                       (forall (any_result: FStar.Integers.int_t sw).
;                           FStar.ConstantTime.Integers.m x == any_result ==>
;                           Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;                           FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;                           FStar.Integers.width_of_sw sw <> FStar.Integers.W128)))))) /\
;   (forall (a: y: FStar.Integers.int_t sw {y == FStar.IFC.reveal x}).
;       (* - Could not prove post-condition *)
;       forall (b: y: FStar.Integers.int_t sw {y == FStar.IFC.reveal y}).
;         (* - Could not prove post-condition *)
;         Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==> Unsigned? sw) /\
;   (forall (any_result:
;       (y: FStar.Integers.int_t sw {y == FStar.IFC.reveal x}
;           -> FStar.IFC.protected (sl.lub l l) (FStar.Integers.int_t sw))).
;       (fun a ->
;           FStar.IFC.join (FStar.IFC.map y
;                 (fun b -> FStar.IFC.hide (a +% b) <: FStar.IFC.protected l (FStar.Integers.int_t sw)
;                 ))
;           <:
;           FStar.IFC.protected (sl.lub l l) (FStar.Integers.int_t sw)) ==
;       any_result ==>
;       (forall (any_result: FStar.IFC.protected (sl.lub l (sl.lub l l)) (FStar.Integers.int_t sw)).
;           FStar.IFC.join (FStar.IFC.map x
;                 (fun a ->
;                     FStar.IFC.join (FStar.IFC.map y
;                           (fun b ->
;                               FStar.IFC.hide (a +% b)
;                               <:
;                               FStar.IFC.protected l (FStar.Integers.int_t sw)))
;                     <:
;                     FStar.IFC.protected (sl.lub l l) (FStar.Integers.int_t sw))) ==
;           any_result ==>
;           sl.lub l (sl.lub l l) == l /\
;           FStar.ConstantTime.Integers.m (FStar.IFC.join (FStar.IFC.map x
;                     (fun a ->
;                         FStar.IFC.join (FStar.IFC.map y
;                               (fun b ->
;                                   FStar.IFC.hide (a +% b)
;                                   <:
;                                   FStar.IFC.protected l (FStar.Integers.int_t sw)))
;                         <:
;                         FStar.IFC.protected (sl.lub l l) (FStar.Integers.int_t sw)))) ==
;           FStar.ConstantTime.Integers.m x +% FStar.ConstantTime.Integers.m y))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let addition_mod’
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
       (HasType @x0 (FStar.IFC.sl uu___111))
       (HasType @x1 (FStar.IFC.lattice_element uu___111 @x0))
       (HasType @x2 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
       (HasType @x3 (FStar.ConstantTime.Integers.secret_int uu___111 @x0 @x1 @x2))
       (HasType @x4 (FStar.ConstantTime.Integers.secret_int uu___111 @x0 @x1 @x2)))
      ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fst(81,10-84,23)
      (and
       (implies
        ;; def=FStar.ConstantTime.Integers.fst(78,26-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
        (and
         ;; def=FStar.ConstantTime.Integers.fst(78,26-78,38); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
         (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
         ;; def=FStar.ConstantTime.Integers.fst(78,42-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
         (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
        ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
        (and
         ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(81,26-81,28)
         (or
          label_1
          ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
          (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
         ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(81,26-81,28)
         (or
          label_2
          ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
          (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
       ;; def=FStar.ConstantTime.Integers.fst(82,6-84,23); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 (FStar.ConstantTime.Integers.secret_int uu___111 @x0 @x1 @x2))
          ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
          (and
           (implies
            ;; def=FStar.ConstantTime.Integers.fst(78,26-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
            (and
             ;; def=FStar.ConstantTime.Integers.fst(78,26-78,38); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
             (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
             ;; def=FStar.ConstantTime.Integers.fst(78,42-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
             (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
            ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
            (and
             ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(81,26-81,28)
             (or
              label_3
              ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
              (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
             ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(81,26-81,28)
             (or
              label_4
              ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
              (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
           ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
           (forall ((@x6 Term))
            (! (implies
              (and
               (HasType @x6 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
               ;; def=FStar.ConstantTime.Integers.fsti(49,35-49,36); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
               (= @x2 @x6))
              ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
              (forall ((@x7 Term))
               (! (implies
                 (and
                  (HasType @x7 (FStar.Integers.int_t @x2))
                  ;; def=Prims.fst(160,41-160,42); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                  (= (FStar.ConstantTime.Integers.m uu___111 @x0 @x1 @x2 @x5) @x7))
                 ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                 (and
                  (implies
                   ;; def=FStar.ConstantTime.Integers.fst(78,26-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                   (and
                    ;; def=FStar.ConstantTime.Integers.fst(78,26-78,38); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                    (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
                    ;; def=FStar.ConstantTime.Integers.fst(78,42-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                    (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
                   ;; def=FStar.Integers.fst(189,18-189,30); use=FStar.ConstantTime.Integers.fst(79,35-79,37)
                   (or
                    label_5
                    ;; def=FStar.Integers.fst(189,18-189,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                    (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                  (forall ((@x8 Term))
                   (! (implies
                     (and
                      (HasType @x8 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
                      ;; def=FStar.Integers.fst(189,13-189,15); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                      (= @x2 @x8))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                     (and
                      (implies
                       ;; def=FStar.ConstantTime.Integers.fst(78,26-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                       (and
                        ;; def=FStar.ConstantTime.Integers.fst(78,26-78,38); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                        (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
                        ;; def=FStar.ConstantTime.Integers.fst(78,42-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                        (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
                       ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                       (and
                        ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(79,35-79,37)
                        (or
                         label_6
                         ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                         (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
                        ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(79,35-79,37)
                        (or
                         label_7
                         ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                         (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                      (forall ((@x9 Term))
                       (! (implies
                         (and
                          (HasType @x9 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
                          ;; def=FStar.ConstantTime.Integers.fsti(49,35-49,36); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                          (= @x2 @x9))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                         (forall ((@x10 Term))
                          (! (implies
                            (and
                             (HasType @x10 (FStar.Integers.int_t @x2))
                             ;; def=FStar.Integers.fst(190,12-190,13); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                             (= (FStar.ConstantTime.Integers.m uu___111 @x0 @x1 @x2 @x3) @x10)
                             ;; def=FStar.ConstantTime.Integers.fst(78,26-78,38); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                             (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
                             ;; def=FStar.ConstantTime.Integers.fst(78,42-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                             (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
                            ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                            (and
                             ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(80,35-80,37)
                             (or
                              label_8
                              ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                              (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
                             ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(80,35-80,37)
                             (or
                              label_9
                              ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                              (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
                           :qid @query.6)))
                        :qid @query.5))))
                    :qid @query.4))))
                :qid @query.3)))
             :qid @query.2))))
         :qid @query.1))
       ;; def=FStar.ConstantTime.Integers.fst(82,6-84,23); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
       (forall ((@x5 Term))
        (! (implies
          (HasType @x5 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b uu___111 @x0 @x1 @x2 @x3))
          ;; def=FStar.ConstantTime.Integers.fst(83,6-84,23); use=FStar.ConstantTime.Integers.fst(83,6-84,23)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType @x6 (Tm_refine_526c34ff8d539e01854c3e4983bf0e9b uu___111 @x0 @x1 @x2 @x4))
              ;; def=FStar.ConstantTime.Integers.fst(78,26-78,38); use=FStar.ConstantTime.Integers.fst(84,6-84,23)
              (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
              ;; def=FStar.ConstantTime.Integers.fst(78,42-78,64); use=FStar.ConstantTime.Integers.fst(84,6-84,23)
              (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
             ;; def=FStar.Integers.fst(189,18-189,30); use=FStar.ConstantTime.Integers.fst(79,35-79,37)
             (or
              label_10
              ;; def=FStar.Integers.fst(189,18-189,30); use=FStar.ConstantTime.Integers.fst(84,6-84,23)
              (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))))
            :qid @query.8)))
         :qid @query.7))
       ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
       (forall ((@x5 Term))
        (! (implies
          (and
           (HasType @x5 (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 uu___111 @x0 @x1 @x2 @x3))
           ;; def=FStar.IFC.fsti(132,7-132,8); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
           (= (Tm_abs_8c9347fe812cba85779d4d47714ff197 uu___111 @x0 @x1 @x2 @x3 @x4) @x5))
          ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
          (forall ((@x6 Term))
           (! (implies
             (and
              (HasType
               @x6
               (FStar.IFC.protected
                uu___111
                U_zero
                @x0
                (FStar.Ghost.hide
                 uu___111
                 (FStar.IFC.__proj__SemiLattice__item__carrier
                  uu___111
                  (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___111)
                    (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                   (FStar.Ghost.reveal
                    uu___111
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___111
                     (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                    @x1))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___111)
                     (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                    (FStar.Ghost.reveal
                     uu___111
                     (FStar.IFC.__proj__SemiLattice__item__carrier
                      uu___111
                      (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                     @x1))
                   (FStar.Ghost.reveal
                    uu___111
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___111
                     (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                    @x1))))
                (FStar.Integers.int_t @x2)))
              ;; def=FStar.ConstantTime.Integers.fst(81,10-84,23); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
              (=
               (FStar.IFC.join
                uu___111
                U_zero
                @x0
                @x1
                (FStar.Ghost.hide
                 uu___111
                 (FStar.IFC.__proj__SemiLattice__item__carrier
                  uu___111
                  (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___111)
                    (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                   (FStar.Ghost.reveal
                    uu___111
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___111
                     (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                    @x1))
                  (FStar.Ghost.reveal
                   uu___111
                   (FStar.IFC.__proj__SemiLattice__item__carrier
                    uu___111
                    (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                   @x1)))
                (FStar.Integers.int_t @x2)
                (FStar.IFC.map
                 U_zero
                 U_zero
                 uu___111
                 (FStar.Integers.int_t @x2)
                 (FStar.IFC.protected
                  uu___111
                  U_zero
                  @x0
                  (FStar.Ghost.hide
                   uu___111
                   (FStar.IFC.__proj__SemiLattice__item__carrier
                    uu___111
                    (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___111)
                      (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                     (FStar.Ghost.reveal
                      uu___111
                      (FStar.IFC.__proj__SemiLattice__item__carrier
                       uu___111
                       (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                      @x1))
                    (FStar.Ghost.reveal
                     uu___111
                     (FStar.IFC.__proj__SemiLattice__item__carrier
                      uu___111
                      (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                     @x1)))
                  (FStar.Integers.int_t @x2))
                 @x0
                 @x1
                 @x3
                 (Tm_abs_8c9347fe812cba85779d4d47714ff197 uu___111 @x0 @x1 @x2 @x3 @x4)))
               @x6))
             ;; def=FStar.ConstantTime.Integers.fst(81,31-81,48); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
             (and
              ;; def=FStar.ConstantTime.Integers.fst(77,19-77,20); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
              (or
               label_11
               ;; def=FStar.ConstantTime.Integers.fst(77,19-77,20); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
               (=
                (FStar.Ghost.hide
                 uu___111
                 (FStar.IFC.__proj__SemiLattice__item__carrier
                  uu___111
                  (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                 (ApplyTT
                  (ApplyTT
                   (ApplyTT
                    (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___111)
                    (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                   (FStar.Ghost.reveal
                    uu___111
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___111
                     (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                    @x1))
                  (ApplyTT
                   (ApplyTT
                    (ApplyTT
                     (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___111)
                     (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                    (FStar.Ghost.reveal
                     uu___111
                     (FStar.IFC.__proj__SemiLattice__item__carrier
                      uu___111
                      (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                     @x1))
                   (FStar.Ghost.reveal
                    uu___111
                    (FStar.IFC.__proj__SemiLattice__item__carrier
                     uu___111
                     (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                    @x1))))
                @x1))
              ;; def=FStar.ConstantTime.Integers.fst(81,31-81,48); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
              (or
               label_12
               ;; def=FStar.ConstantTime.Integers.fst(81,31-81,48); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
               (=
                (FStar.ConstantTime.Integers.m
                 uu___111
                 @x0
                 @x1
                 @x2
                 (FStar.IFC.join
                  uu___111
                  U_zero
                  @x0
                  @x1
                  (FStar.Ghost.hide
                   uu___111
                   (FStar.IFC.__proj__SemiLattice__item__carrier
                    uu___111
                    (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                   (ApplyTT
                    (ApplyTT
                     (ApplyTT
                      (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___111)
                      (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                     (FStar.Ghost.reveal
                      uu___111
                      (FStar.IFC.__proj__SemiLattice__item__carrier
                       uu___111
                       (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                      @x1))
                    (FStar.Ghost.reveal
                     uu___111
                     (FStar.IFC.__proj__SemiLattice__item__carrier
                      uu___111
                      (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                     @x1)))
                  (FStar.Integers.int_t @x2)
                  (FStar.IFC.map
                   U_zero
                   U_zero
                   uu___111
                   (FStar.Integers.int_t @x2)
                   (FStar.IFC.protected
                    uu___111
                    U_zero
                    @x0
                    (FStar.Ghost.hide
                     uu___111
                     (FStar.IFC.__proj__SemiLattice__item__carrier
                      uu___111
                      (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                     (ApplyTT
                      (ApplyTT
                       (ApplyTT
                        (FStar.IFC.__proj__SemiLattice__item__lub@tok uu___111)
                        (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                       (FStar.Ghost.reveal
                        uu___111
                        (FStar.IFC.__proj__SemiLattice__item__carrier
                         uu___111
                         (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                        @x1))
                      (FStar.Ghost.reveal
                       uu___111
                       (FStar.IFC.__proj__SemiLattice__item__carrier
                        uu___111
                        (FStar.Ghost.reveal (U_succ uu___111) (FStar.IFC.semilattice uu___111) @x0))
                       @x1)))
                    (FStar.Integers.int_t @x2))
                   @x0
                   @x1
                   @x3
                   (Tm_abs_8c9347fe812cba85779d4d47714ff197 uu___111 @x0 @x1 @x2 @x3 @x4))))
                (FStar.Integers.op_Plus_Percent
                 @x2
                 (FStar.ConstantTime.Integers.m uu___111 @x0 @x1 @x2 @x3)
                 (FStar.ConstantTime.Integers.m uu___111 @x0 @x1 @x2 @x4))))))
            :qid @query.10)))
         :qid @query.9))))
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

; QUERY ID: (FStar.ConstantTime.Integers.addition_mod, 2)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___111 () Universe)
(declare-fun label_5 () Bool)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (sl: FStar.IFC.sl) (l: FStar.IFC.lattice_element sl).
;   (forall (sw: FStar.Integers.signed_width). Unsigned? sw ==> Prims.hasEq FStar.Integers.width) /\
;   (forall (sw:
;       FStar.Integers.signed_width
;         {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128}).
;       (Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;         FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;         FStar.Integers.width_of_sw sw <> FStar.Integers.W128) /\
;       (forall (x: FStar.ConstantTime.Integers.secret_int l sw).
;           (* - Subtyping check failed\n  - Expected type sw\n    got type\n      sw:\n      FStar.Integers.signed_width\n        {Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128} *)
;           Unsigned? sw /\ FStar.Integers.width_of_sw sw <> FStar.Integers.W128 ==>
;           FStar.Integers.width_of_sw sw <> FStar.Integers.Winfinite /\
;           FStar.Integers.width_of_sw sw <> FStar.Integers.W128))
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let addition_mod’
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
      (and
       (HasType @x0 (FStar.IFC.sl uu___111))
       (HasType @x1 (FStar.IFC.lattice_element uu___111 @x0)))
      (and
       ;; def=FStar.ConstantTime.Integers.fst(82,6-84,23); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
       (forall ((@x2 Term))
        (! (implies
          (and
           (HasType @x2 FStar.Integers.signed_width)
           ;; def=FStar.ConstantTime.Integers.fst(78,26-78,38); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
           (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2)))
          ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fst(78,60-78,64)
          (or
           label_1
           ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
           (Valid
            ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
            (Prims.hasEq U_zero FStar.Integers.width))))
         :qid @query.1))
       (forall ((@x2 Term))
        (! (implies
          (HasType @x2 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
          (and
           (implies
            ;; def=FStar.ConstantTime.Integers.fst(78,26-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
            (and
             ;; def=FStar.ConstantTime.Integers.fst(78,26-78,38); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
             (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
             ;; def=FStar.ConstantTime.Integers.fst(78,42-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
             (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
            ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
            (and
             ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(79,35-79,37)
             (or
              label_2
              ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
              (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
             ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(79,35-79,37)
             (or
              label_3
              ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
              (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
           (forall ((@x3 Term))
            (! (implies
              (and
               (HasType @x3 (FStar.ConstantTime.Integers.secret_int uu___111 @x0 @x1 @x2))
               ;; def=FStar.ConstantTime.Integers.fst(78,26-78,38); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
               (BoxBool_proj_0 (FStar.Integers.uu___is_Unsigned @x2))
               ;; def=FStar.ConstantTime.Integers.fst(78,42-78,64); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
               (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))
              ;; def=FStar.ConstantTime.Integers.fsti(32,24-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
              (and
               ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(80,35-80,37)
               (or
                label_4
                ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.Winfinite@tok)))
               ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(80,35-80,37)
               (or
                label_5
                ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fst(82,6-84,23)
                (not (= (FStar.Integers.width_of_sw @x2) FStar.Integers.W128@tok)))))
             :qid @query.3))))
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

; QUERY ID: (FStar.ConstantTime.Integers.addition_mod, 3)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
; Constructor
(declare-fun FStar.ConstantTime.Integers.Public (Universe Term) Term)
; Projector
(declare-fun FStar.ConstantTime.Integers.Public_@0 (Term) Universe)
; Projector
(declare-fun FStar.ConstantTime.Integers.Public_@sw (Term) Term)
; Constructor
(declare-fun FStar.ConstantTime.Integers.Secret (Universe Term Term Term) Term)
; Projector
(declare-fun FStar.ConstantTime.Integers.Secret_@0 (Term) Universe)
; Projector
(declare-fun FStar.ConstantTime.Integers.Secret_@l (Term) Term)
; Projector
(declare-fun FStar.ConstantTime.Integers.Secret_@sl (Term) Term)
; Projector
(declare-fun FStar.ConstantTime.Integers.Secret_@sw (Term) Term)
; Constructor
(declare-fun FStar.ConstantTime.Integers.qual (Universe) Term)
(declare-fun FStar.ConstantTime.Integers.uu___is_Secret (Universe Term) Term)
(declare-fun Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b (Universe) Term)
; Discriminator definition
(define-fun is-FStar.ConstantTime.Integers.Public ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 241)
  (=
   __@x0
   (FStar.ConstantTime.Integers.Public
    (FStar.ConstantTime.Integers.Public_@0 __@x0)
    (FStar.ConstantTime.Integers.Public_@sw __@x0)))))
; Discriminator definition
(define-fun is-FStar.ConstantTime.Integers.Secret ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 236)
  (=
   __@x0
   (FStar.ConstantTime.Integers.Secret
    (FStar.ConstantTime.Integers.Secret_@0 __@x0)
    (FStar.ConstantTime.Integers.Secret_@sl __@x0)
    (FStar.ConstantTime.Integers.Secret_@l __@x0)
    (FStar.ConstantTime.Integers.Secret_@sw __@x0)))))
; Constructor distinct
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,4-124,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= 241 (Term_constr_id (FStar.ConstantTime.Integers.Public @u0 @x1)))
    :pattern ((FStar.ConstantTime.Integers.Public @u0 @x1))
    :qid constructor_distinct_FStar.ConstantTime.Integers.Public))
  :named constructor_distinct_FStar.ConstantTime.Integers.Public))
; Constructor distinct
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (= 236 (Term_constr_id (FStar.ConstantTime.Integers.Secret @u0 @x1 @x2 @x3)))
    :pattern ((FStar.ConstantTime.Integers.Secret @u0 @x1 @x2 @x3))
    :qid constructor_distinct_FStar.ConstantTime.Integers.Secret))
  :named constructor_distinct_FStar.ConstantTime.Integers.Secret))
; Constructor distinct
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(119,5-119,9); use=FStar.ConstantTime.Integers.fsti(119,5-119,9)
  (forall ((@u0 Universe))
   (! (= 230 (Term_constr_id (FStar.ConstantTime.Integers.qual @u0)))
    :pattern ((FStar.ConstantTime.Integers.qual @u0))
    :qid constructor_distinct_FStar.ConstantTime.Integers.qual))
  :named constructor_distinct_FStar.ConstantTime.Integers.qual))
; data constructor typing elim
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,4-124,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.ConstantTime.Integers.Public @u1 @x2)
      (FStar.ConstantTime.Integers.qual @u1))
     (HasTypeFuel @u0 @x2 FStar.Integers.signed_width))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.ConstantTime.Integers.Public @u1 @x2)
       (FStar.ConstantTime.Integers.qual @u1)))
    :qid data_elim_FStar.ConstantTime.Integers.Public))
  :named data_elim_FStar.ConstantTime.Integers.Public))
; data constructor typing elim
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.ConstantTime.Integers.Secret @u1 @x2 @x3 @x4)
      (FStar.ConstantTime.Integers.qual @u1))
     (and
      (HasTypeFuel @u0 @x2 (FStar.IFC.sl @u1))
      (HasTypeFuel @u0 @x3 (FStar.IFC.lattice_element @u1 @x2))
      (HasTypeFuel @u0 @x4 FStar.ConstantTime.Integers.sw)))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.ConstantTime.Integers.Secret @u1 @x2 @x3 @x4)
       (FStar.ConstantTime.Integers.qual @u1)))
    :qid data_elim_FStar.ConstantTime.Integers.Secret))
  :named data_elim_FStar.ConstantTime.Integers.Secret))
; data constructor typing intro
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,4-124,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel @u0 @x2 FStar.Integers.signed_width)
     (HasTypeFuel
      @u0
      (FStar.ConstantTime.Integers.Public @u1 @x2)
      (FStar.ConstantTime.Integers.qual @u1)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.ConstantTime.Integers.Public @u1 @x2)
       (FStar.ConstantTime.Integers.qual @u1)))
    :qid data_typing_intro_FStar.ConstantTime.Integers.Public@tok))
  :named data_typing_intro_FStar.ConstantTime.Integers.Public@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x2 (FStar.IFC.sl @u1))
      (HasTypeFuel @u0 @x3 (FStar.IFC.lattice_element @u1 @x2))
      (HasTypeFuel @u0 @x4 FStar.ConstantTime.Integers.sw))
     (HasTypeFuel
      @u0
      (FStar.ConstantTime.Integers.Secret @u1 @x2 @x3 @x4)
      (FStar.ConstantTime.Integers.qual @u1)))
    :pattern
     ((HasTypeFuel
       @u0
       (FStar.ConstantTime.Integers.Secret @u1 @x2 @x3 @x4)
       (FStar.ConstantTime.Integers.qual @u1)))
    :qid data_typing_intro_FStar.ConstantTime.Integers.Secret@tok))
  :named data_typing_intro_FStar.ConstantTime.Integers.Secret@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.ConstantTime.Integers.uu___is_Secret; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.ConstantTime.Integers.uu___is_Secret @u0 @x1)
     (BoxBool (is-FStar.ConstantTime.Integers.Secret @x1)))
    :pattern ((FStar.ConstantTime.Integers.uu___is_Secret @u0 @x1))
    :qid disc_equation_FStar.ConstantTime.Integers.Secret))
  :named disc_equation_FStar.ConstantTime.Integers.Secret))
; inversion axiom
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(119,5-119,9); use=FStar.ConstantTime.Integers.fsti(119,5-119,9)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 (FStar.ConstantTime.Integers.qual @u2))
     (or
      (and
       (is-FStar.ConstantTime.Integers.Secret @x1)
       (= @u2 (FStar.ConstantTime.Integers.Secret_@0 @x1)))
      (and
       (is-FStar.ConstantTime.Integers.Public @x1)
       (= @u2 (FStar.ConstantTime.Integers.Public_@0 @x1)))))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 (FStar.ConstantTime.Integers.qual @u2)))
    :qid fuel_guarded_inversion_FStar.ConstantTime.Integers.qual))
  :named fuel_guarded_inversion_FStar.ConstantTime.Integers.qual))
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(119,5-119,9); use=FStar.ConstantTime.Integers.fsti(119,5-119,9)
  (forall ((@u0 Universe))
   (! (HasType (FStar.ConstantTime.Integers.qual @u0) (Tm_type (U_succ @u0)))
    :pattern ((FStar.ConstantTime.Integers.qual @u0))
    :qid kinding_FStar.ConstantTime.Integers.qual@tok))
  :named kinding_FStar.ConstantTime.Integers.qual@tok))
; Projection inverse
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,4-124,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.ConstantTime.Integers.Public_@0 (FStar.ConstantTime.Integers.Public @u0 @x1)) @u0)
    :pattern ((FStar.ConstantTime.Integers.Public @u0 @x1))
    :qid projection_inverse_FStar.ConstantTime.Integers.Public_@0))
  :named projection_inverse_FStar.ConstantTime.Integers.Public_@0))
; Projection inverse
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,4-124,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (= (FStar.ConstantTime.Integers.Public_@sw (FStar.ConstantTime.Integers.Public @u0 @x1)) @x1)
    :pattern ((FStar.ConstantTime.Integers.Public @u0 @x1))
    :qid projection_inverse_FStar.ConstantTime.Integers.Public_@sw))
  :named projection_inverse_FStar.ConstantTime.Integers.Public_@sw))
; Projection inverse
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.ConstantTime.Integers.Secret_@0 (FStar.ConstantTime.Integers.Secret @u0 @x1 @x2 @x3))
     @u0)
    :pattern ((FStar.ConstantTime.Integers.Secret @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.ConstantTime.Integers.Secret_@0))
  :named projection_inverse_FStar.ConstantTime.Integers.Secret_@0))
; Projection inverse
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.ConstantTime.Integers.Secret_@l (FStar.ConstantTime.Integers.Secret @u0 @x1 @x2 @x3))
     @x2)
    :pattern ((FStar.ConstantTime.Integers.Secret @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.ConstantTime.Integers.Secret_@l))
  :named projection_inverse_FStar.ConstantTime.Integers.Secret_@l))
; Projection inverse
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.ConstantTime.Integers.Secret_@sl (FStar.ConstantTime.Integers.Secret @u0 @x1 @x2 @x3))
     @x1)
    :pattern ((FStar.ConstantTime.Integers.Secret @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.ConstantTime.Integers.Secret_@sl))
  :named projection_inverse_FStar.ConstantTime.Integers.Secret_@sl))
; Projection inverse
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (=
     (FStar.ConstantTime.Integers.Secret_@sw (FStar.ConstantTime.Integers.Secret @u0 @x1 @x2 @x3))
     @x3)
    :pattern ((FStar.ConstantTime.Integers.Secret @u0 @x1 @x2 @x3))
    :qid projection_inverse_FStar.ConstantTime.Integers.Secret_@sw))
  :named projection_inverse_FStar.ConstantTime.Integers.Secret_@sw))
; refinement_interpretation
;;; Fact-ids: Name FStar.ConstantTime.Integers.__proj__Secret__item__sl; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b @u2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ConstantTime.Integers.qual @u2))
      ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
      (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b @u2)))
    :qid refinement_interpretation_Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b))
  :named refinement_interpretation_Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b))
; subterm ordering
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,4-124,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.ConstantTime.Integers.Public @u1 @x2)
      (FStar.ConstantTime.Integers.qual @u1))
     (Valid
      (Prims.precedes
       U_zero
       U_zero
       Prims.lex_t
       Prims.lex_t
       @x2
       (FStar.ConstantTime.Integers.Public @u1 @x2))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.ConstantTime.Integers.Public @u1 @x2)
       (FStar.ConstantTime.Integers.qual @u1)))
    :qid subterm_ordering_FStar.ConstantTime.Integers.Public))
  :named subterm_ordering_FStar.ConstantTime.Integers.Public))
; subterm ordering
;;; Fact-ids: Name FStar.ConstantTime.Integers.qual; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Secret; Namespace FStar.ConstantTime.Integers; Name FStar.ConstantTime.Integers.Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Fuel) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (implies
     (HasTypeFuel
      (SFuel @u0)
      (FStar.ConstantTime.Integers.Secret @u1 @x2 @x3 @x4)
      (FStar.ConstantTime.Integers.qual @u1))
     (and
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x2
        (FStar.ConstantTime.Integers.Secret @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x3
        (FStar.ConstantTime.Integers.Secret @u1 @x2 @x3 @x4)))
      (Valid
       (Prims.precedes
        U_zero
        U_zero
        Prims.lex_t
        Prims.lex_t
        @x4
        (FStar.ConstantTime.Integers.Secret @u1 @x2 @x3 @x4)))))
    :pattern
     ((HasTypeFuel
       (SFuel @u0)
       (FStar.ConstantTime.Integers.Secret @u1 @x2 @x3 @x4)
       (FStar.ConstantTime.Integers.qual @u1)))
    :qid subterm_ordering_FStar.ConstantTime.Integers.Secret))
  :named subterm_ordering_FStar.ConstantTime.Integers.Secret))
; free var typing
;;; Fact-ids: Name FStar.ConstantTime.Integers.uu___is_Secret; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (FStar.ConstantTime.Integers.qual @u0))
     (HasType (FStar.ConstantTime.Integers.uu___is_Secret @u0 @x1) Prims.bool))
    :pattern ((FStar.ConstantTime.Integers.uu___is_Secret @u0 @x1))
    :qid typing_FStar.ConstantTime.Integers.uu___is_Secret))
  :named typing_FStar.ConstantTime.Integers.uu___is_Secret))
(push) ;; push{1
; universe local constant
(declare-fun uu___22 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.ConstantTime.Integers.qual{Secret? _}).
;   (* - Could not prove post-condition *) ~(Secret? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Secret__item__sl’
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
       (HasType @x0 (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b uu___22))
       ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,13-120,15)
       (not
        ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,13-120,15)
        (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___22 @x0))))
      label_1)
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

; QUERY ID: (FStar.ConstantTime.Integers.__proj__Secret__item__sl, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___22 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.ConstantTime.Integers.qual{Secret? _}).
;   (* - Could not prove post-condition *)
;   (~(Secret? projectee) ==> Prims.l_False) /\
;   (forall (b: FStar.IFC.sl) (b: FStar.IFC.lattice_element b) (b: FStar.ConstantTime.Integers.sw).
;       projectee == FStar.ConstantTime.Integers.Secret b b ==>
;       Secret? (FStar.ConstantTime.Integers.Secret b b))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Secret__item__l’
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
      (HasType @x0 (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b uu___22))
      ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(121,13-121,14)
      (and
       (implies
        ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(121,13-121,14)
        (not
         ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(121,13-121,14)
         (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___22 @x0)))
        label_1)
       ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(121,13-121,14)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.IFC.sl uu___22))
          ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(121,13-121,14)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (FStar.IFC.lattice_element uu___22 @x1))
             ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(121,13-121,14)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 FStar.ConstantTime.Integers.sw)
                 ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(121,13-121,14)
                 (= @x0 (FStar.ConstantTime.Integers.Secret uu___22 @x1 @x2 @x3)))
                ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
                (or
                 label_2
                 ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(121,13-121,14)
                 (BoxBool_proj_0
                  (FStar.ConstantTime.Integers.uu___is_Secret
                   uu___22
                   (FStar.ConstantTime.Integers.Secret uu___22 @x1 @x2 @x3)))))
               :qid @query.3)))
            :qid @query.2)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ConstantTime.Integers.__proj__Secret__item__l, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___22 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.ConstantTime.Integers.qual{Secret? _}).
;   (* - Could not prove post-condition *) ~(Secret? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Secret__item__sw’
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
       (HasType @x0 (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b uu___22))
       ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(122,13-122,15)
       (not
        ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(122,13-122,15)
        (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___22 @x0))))
      label_1)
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

; QUERY ID: (FStar.ConstantTime.Integers.__proj__Secret__item__sw, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ConstantTime.Integers.uu___is_Public (Universe Term) Term)
(declare-fun Tm_refine_6c891b4f84d0d42e0bd9d0efe3882f6c (Universe) Term)
; Discriminator equation
;;; Fact-ids: Name FStar.ConstantTime.Integers.uu___is_Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,4-124,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.ConstantTime.Integers.uu___is_Public @u0 @x1)
     (BoxBool (is-FStar.ConstantTime.Integers.Public @x1)))
    :pattern ((FStar.ConstantTime.Integers.uu___is_Public @u0 @x1))
    :qid disc_equation_FStar.ConstantTime.Integers.Public))
  :named disc_equation_FStar.ConstantTime.Integers.Public))
; refinement_interpretation
;;; Fact-ids: Name FStar.ConstantTime.Integers.__proj__Public__item__sw; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,4-124,10)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6c891b4f84d0d42e0bd9d0efe3882f6c @u2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ConstantTime.Integers.qual @u2))
      ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,4-124,10)
      (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public @u2 @x1))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6c891b4f84d0d42e0bd9d0efe3882f6c @u2)))
    :qid refinement_interpretation_Tm_refine_6c891b4f84d0d42e0bd9d0efe3882f6c))
  :named refinement_interpretation_Tm_refine_6c891b4f84d0d42e0bd9d0efe3882f6c))
; free var typing
;;; Fact-ids: Name FStar.ConstantTime.Integers.uu___is_Public; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,4-124,10)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (FStar.ConstantTime.Integers.qual @u0))
     (HasType (FStar.ConstantTime.Integers.uu___is_Public @u0 @x1) Prims.bool))
    :pattern ((FStar.ConstantTime.Integers.uu___is_Public @u0 @x1))
    :qid typing_FStar.ConstantTime.Integers.uu___is_Public))
  :named typing_FStar.ConstantTime.Integers.uu___is_Public))
(push) ;; push{1
; universe local constant
(declare-fun uu___22 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.ConstantTime.Integers.qual{Public? _}).
;   (* - Could not prove post-condition *) ~(Public? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Public__item__sw’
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
       (HasType @x0 (Tm_refine_6c891b4f84d0d42e0bd9d0efe3882f6c uu___22))
       ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,12-124,14)
       (not
        ;; def=FStar.ConstantTime.Integers.fsti(124,4-124,10); use=FStar.ConstantTime.Integers.fsti(124,12-124,14)
        (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___22 @x0))))
      label_1)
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

; QUERY ID: (FStar.ConstantTime.Integers.__proj__Public__item__sw, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun Prims.guard_free (Term) Term)
; free var typing
;;; Fact-ids: Name Prims.guard_free; Namespace Prims
(assert
 (! ;; def=Prims.fst(312,5-312,15); use=Prims.fst(312,5-312,15)
  (forall ((@x0 Term))
   (! (implies (HasType @x0 Prims.prop) (HasType (Prims.guard_free @x0) Prims.prop))
    :pattern ((Prims.guard_free @x0))
    :qid typing_Prims.guard_free))
  :named typing_Prims.guard_free))
(push) ;; push{1
; universe local constant
(declare-fun uu___48 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (_: FStar.ConstantTime.Integers.qual).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post FStar.Integers.signed_width).
;     (forall (x: FStar.Integers.signed_width). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Secret? _) /\ ~(Public? _) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let sw_qual’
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
      (HasType @x0 (FStar.ConstantTime.Integers.qual uu___48))
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post U_zero FStar.Integers.signed_width))
          ;; def=Prims.fst(368,29-368,90); use=FStar.ConstantTime.Integers.fsti(130,14-132,19)
          (forall ((@x2 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.ConstantTime.Integers.fsti(130,14-132,19)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.ConstantTime.Integers.fsti(130,14-132,19)
             (ApplyTT @x1 @x2))
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.2))
          ;; def=FStar.ConstantTime.Integers.fsti(130,14-132,19); use=FStar.ConstantTime.Integers.fsti(130,14-132,19)
          (not
           ;; def=FStar.ConstantTime.Integers.fsti(130,14-132,19); use=FStar.ConstantTime.Integers.fsti(130,14-132,19)
           (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___48 @x0)))
          ;; def=FStar.ConstantTime.Integers.fsti(130,14-132,19); use=FStar.ConstantTime.Integers.fsti(130,14-132,19)
          (not
           ;; def=FStar.ConstantTime.Integers.fsti(130,14-132,19); use=FStar.ConstantTime.Integers.fsti(130,14-132,19)
           (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___48 @x0))))
         label_1)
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

; QUERY ID: (FStar.ConstantTime.Integers.sw_qual, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ConstantTime.Integers.__proj__Secret__item__sl (Universe Term) Term)
; Projector equation
;;; Fact-ids: Name FStar.ConstantTime.Integers.__proj__Secret__item__sl; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,13-120,15); use=FStar.ConstantTime.Integers.fsti(120,13-120,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u0 @x1)
     (FStar.ConstantTime.Integers.Secret_@sl @x1))
    :pattern ((FStar.ConstantTime.Integers.__proj__Secret__item__sl @u0 @x1))
    :qid proj_equation_FStar.ConstantTime.Integers.Secret_@sl))
  :named proj_equation_FStar.ConstantTime.Integers.Secret_@sl))
; free var typing
;;; Fact-ids: Name FStar.ConstantTime.Integers.__proj__Secret__item__sl; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,13-120,15); use=FStar.ConstantTime.Integers.fsti(120,13-120,15)
  (forall ((@u0 Universe) (@x1 Term))
   (! (implies
     (HasType @x1 (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b @u0))
     (HasType (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u0 @x1) (FStar.IFC.sl @u0)))
    :pattern ((FStar.ConstantTime.Integers.__proj__Secret__item__sl @u0 @x1))
    :qid typing_FStar.ConstantTime.Integers.__proj__Secret__item__sl))
  :named typing_FStar.ConstantTime.Integers.__proj__Secret__item__sl))
(push) ;; push{1
; universe local constant
(declare-fun uu___92 () Universe)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (q: FStar.ConstantTime.Integers.qual{Secret? q}).
;   (* - Could not prove post-condition *)
;   (~(Secret? q) ==> Prims.l_False) /\
;   (forall (b: FStar.IFC.sl) (b: FStar.IFC.lattice_element b) (b: FStar.ConstantTime.Integers.sw).
;       q == FStar.ConstantTime.Integers.Secret b b ==> b.carrier == q.sl.carrier)
; Context: While encoding a query
; While typechecking the top-level declaration ‘let label_qual’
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
      (HasType @x0 (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b uu___92))
      ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(138,2-139,19)
      (and
       (implies
        ;; def=FStar.ConstantTime.Integers.fsti(137,16-137,17); use=FStar.ConstantTime.Integers.fsti(138,8-138,9)
        (not
         ;; def=FStar.ConstantTime.Integers.fsti(137,16-137,17); use=FStar.ConstantTime.Integers.fsti(138,8-138,9)
         (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___92 @x0)))
        label_1)
       ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(138,2-139,19)
       (forall ((@x1 Term))
        (! (implies
          (HasType @x1 (FStar.IFC.sl uu___92))
          ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(138,2-139,19)
          (forall ((@x2 Term))
           (! (implies
             (HasType @x2 (FStar.IFC.lattice_element uu___92 @x1))
             ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(138,2-139,19)
             (forall ((@x3 Term))
              (! (implies
                (and
                 (HasType @x3 FStar.ConstantTime.Integers.sw)
                 ;; def=FStar.ConstantTime.Integers.fsti(137,16-139,14); use=FStar.ConstantTime.Integers.fsti(138,8-139,14)
                 (= @x0 (FStar.ConstantTime.Integers.Secret uu___92 @x1 @x2 @x3)))
                ;; def=FStar.IFC.fsti(66,44-66,84); use=FStar.ConstantTime.Integers.fsti(139,18-139,19)
                (or
                 label_2
                 ;; def=FStar.IFC.fsti(66,44-66,84); use=FStar.ConstantTime.Integers.fsti(139,18-139,19)
                 (=
                  (FStar.IFC.__proj__SemiLattice__item__carrier
                   uu___92
                   (FStar.Ghost.reveal (U_succ uu___92) (FStar.IFC.semilattice uu___92) @x1))
                  (FStar.IFC.__proj__SemiLattice__item__carrier
                   uu___92
                   (FStar.Ghost.reveal
                    (U_succ uu___92)
                    (FStar.IFC.semilattice uu___92)
                    (FStar.ConstantTime.Integers.__proj__Secret__item__sl uu___92 @x0))))))
               :qid @query.3)))
            :qid @query.2)))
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
(echo "label_2")
(echo "label_1")
(echo "</labels>")
(echo "Done!")
(pop) ;; 0}pop

; QUERY ID: (FStar.ConstantTime.Integers.label_qual, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___55 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (q: FStar.ConstantTime.Integers.qual).
;   (* - Could not prove post-condition *)
;   forall (k: Prims.pure_post Type0).
;     (forall (x: Type0). {:pattern Prims.guard_free (k x)} k x) ==>
;     ~(Secret? q) /\ ~(Public? q) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let t’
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
      (HasType @x0 (FStar.ConstantTime.Integers.qual uu___55))
      (forall ((@x1 Term))
       (! (implies
         (and
          (HasType @x1 (Prims.pure_post (U_succ U_zero) (Tm_type U_zero)))
          ;; def=Prims.fst(368,29-368,90); use=FStar.ConstantTime.Integers.fsti(145,2-147,23)
          (forall ((@x2 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.ConstantTime.Integers.fsti(145,2-147,23)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.ConstantTime.Integers.fsti(145,2-147,23)
             (ApplyTT @x1 @x2))
            :pattern ((ApplyTT @x1 @x2))
            :qid @query.2))
          ;; def=FStar.ConstantTime.Integers.fsti(144,7-144,8); use=FStar.ConstantTime.Integers.fsti(145,8-145,9)
          (not
           ;; def=FStar.ConstantTime.Integers.fsti(144,7-144,8); use=FStar.ConstantTime.Integers.fsti(145,8-145,9)
           (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___55 @x0)))
          ;; def=FStar.ConstantTime.Integers.fsti(144,7-144,8); use=FStar.ConstantTime.Integers.fsti(145,8-145,9)
          (not
           ;; def=FStar.ConstantTime.Integers.fsti(144,7-144,8); use=FStar.ConstantTime.Integers.fsti(145,8-145,9)
           (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___55 @x0))))
         label_1)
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

; QUERY ID: (FStar.ConstantTime.Integers.t, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___204 () Universe)
(declare-fun label_4 () Bool)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (q: FStar.ConstantTime.Integers.qual)
;   (x:
;   ((match q with
;       | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;       | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)
;     <:
;     Type0)).
;   (* - Could not prove post-condition *)
;   forall (k:
;     Prims.pure_post (FStar.Integers.int_t (match q with
;             | FStar.ConstantTime.Integers.Secret _ sw -> sw
;             | FStar.ConstantTime.Integers.Public sw -> sw))).
;     (forall (x:
;         FStar.Integers.int_t (match q with
;             | FStar.ConstantTime.Integers.Secret _ sw -> sw
;             | FStar.ConstantTime.Integers.Public sw -> sw)).
;         {:pattern Prims.guard_free (k x)}
;         k x) ==>
;     (~(Public? q) /\ ~(Secret? q) ==> Prims.l_False) /\
;     (forall (b: FStar.Integers.signed_width).
;         q == FStar.ConstantTime.Integers.Public b ==>
;         Prims.has_type x
;           (FStar.Integers.int_t (match q with
;                 | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                 | FStar.ConstantTime.Integers.Public sw -> sw))) /\
;     (~(Public? q) ==>
;       (forall (b: FStar.IFC.sl)
;           (b: FStar.IFC.lattice_element b)
;           (b: FStar.ConstantTime.Integers.sw).
;           q == FStar.ConstantTime.Integers.Secret b b ==>
;           Prims.has_type x (FStar.ConstantTime.Integers.secret_int b b) /\
;           (forall (any_result:
;               (match q with
;                 | FStar.ConstantTime.Integers.Secret #_ l s ->
;                   FStar.ConstantTime.Integers.secret_int l s
;                 | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)).
;               x == any_result ==>
;               (forall (any_result: FStar.Integers.int_t b).
;                   FStar.ConstantTime.Integers.m x == any_result ==>
;                   Prims.has_type (FStar.ConstantTime.Integers.m x)
;                     (match
;                         (match q with
;                           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                           | FStar.ConstantTime.Integers.Public sw -> sw)
;                         <:
;                         FStar.Integers.signed_width
;                       with
;                       | FStar.Integers.Unsigned FStar.Integers.W8 -> FStar.UInt8.t
;                       | FStar.Integers.Unsigned FStar.Integers.W16 -> FStar.UInt16.t
;                       | FStar.Integers.Unsigned FStar.Integers.W32 -> FStar.UInt32.t
;                       | FStar.Integers.Unsigned FStar.Integers.W64 -> FStar.UInt64.t
;                       | FStar.Integers.Unsigned FStar.Integers.W128 -> FStar.UInt128.t
;                       | FStar.Integers.Signed FStar.Integers.Winfinite -> Prims.int
;                       | FStar.Integers.Signed FStar.Integers.W8 -> FStar.Int8.t
;                       | FStar.Integers.Signed FStar.Integers.W16 -> FStar.Int16.t
;                       | FStar.Integers.Signed FStar.Integers.W32 -> FStar.Int32.t
;                       | FStar.Integers.Signed FStar.Integers.W64 -> FStar.Int64.t
;                       | FStar.Integers.Signed FStar.Integers.W128 -> FStar.Int128.t)))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let i’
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
      (and
       (HasType @x0 (FStar.ConstantTime.Integers.qual uu___204))
       (HasType
        @x1
        (let ((@lb2 @x0))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb2)
          (FStar.ConstantTime.Integers.secret_int
           uu___204
           (FStar.ConstantTime.Integers.Secret_@sl @lb2)
           (FStar.ConstantTime.Integers.Secret_@l @lb2)
           (FStar.ConstantTime.Integers.Secret_@sw @lb2))
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb2)
           (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb2))
           Tm_unit)))))
      (forall ((@x2 Term))
       (! (implies
         (and
          (HasType
           @x2
           (Prims.pure_post
            U_zero
            (FStar.Integers.int_t
             (let ((@lb3 @x0))
              (ite
               (is-FStar.ConstantTime.Integers.Secret @lb3)
               (FStar.ConstantTime.Integers.Secret_@sw @lb3)
               (ite
                (is-FStar.ConstantTime.Integers.Public @lb3)
                (FStar.ConstantTime.Integers.Public_@sw @lb3)
                Tm_unit))))))
          ;; def=Prims.fst(368,29-368,90); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
          (forall ((@x3 Term))
           (! ;; def=Prims.fst(368,86-368,89); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
            (Valid
             ;; def=Prims.fst(368,86-368,89); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
             (ApplyTT @x2 @x3))
            :pattern ((ApplyTT @x2 @x3))
            :qid @query.2)))
         ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
         (and
          (implies
           ;; def=FStar.ConstantTime.Integers.fsti(151,8-151,9); use=FStar.ConstantTime.Integers.fsti(152,8-152,9)
           (and
            ;; def=FStar.ConstantTime.Integers.fsti(151,8-151,9); use=FStar.ConstantTime.Integers.fsti(152,8-152,9)
            (not
             ;; def=FStar.ConstantTime.Integers.fsti(151,8-151,9); use=FStar.ConstantTime.Integers.fsti(152,8-152,9)
             (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___204 @x0)))
            ;; def=FStar.ConstantTime.Integers.fsti(151,8-151,9); use=FStar.ConstantTime.Integers.fsti(152,8-152,9)
            (not
             ;; def=FStar.ConstantTime.Integers.fsti(151,8-151,9); use=FStar.ConstantTime.Integers.fsti(152,8-152,9)
             (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___204 @x0))))
           label_1)
          ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
          (forall ((@x3 Term))
           (! (implies
             (and
              (HasType @x3 FStar.Integers.signed_width)
              ;; def=FStar.ConstantTime.Integers.fsti(151,8-153,12); use=FStar.ConstantTime.Integers.fsti(152,8-153,12)
              (= @x0 (FStar.ConstantTime.Integers.Public uu___204 @x3)))
             ;; def=FStar.ConstantTime.Integers.fsti(151,17-151,18); use=FStar.ConstantTime.Integers.fsti(153,16-153,17)
             (or
              label_2
              (HasType
               @x1
               (FStar.Integers.int_t
                (let ((@lb4 @x0))
                 (ite
                  (is-FStar.ConstantTime.Integers.Secret @lb4)
                  (FStar.ConstantTime.Integers.Secret_@sw @lb4)
                  (ite
                   (is-FStar.ConstantTime.Integers.Public @lb4)
                   (FStar.ConstantTime.Integers.Public_@sw @lb4)
                   Tm_unit)))))))
            :qid @query.3))
          (implies
           ;; def=Prims.fst(355,19-355,21); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
           (not
            ;; def=FStar.ConstantTime.Integers.fsti(151,8-151,9); use=FStar.ConstantTime.Integers.fsti(152,8-152,9)
            (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___204 @x0)))
           ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
           (forall ((@x3 Term))
            (! (implies
              (HasType @x3 (FStar.IFC.sl uu___204))
              ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
              (forall ((@x4 Term))
               (! (implies
                 (HasType @x4 (FStar.IFC.lattice_element uu___204 @x3))
                 ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
                 (forall ((@x5 Term))
                  (! (implies
                    (and
                     (HasType @x5 FStar.ConstantTime.Integers.sw)
                     ;; def=FStar.ConstantTime.Integers.fsti(151,8-154,14); use=FStar.ConstantTime.Integers.fsti(152,8-154,14)
                     (= @x0 (FStar.ConstantTime.Integers.Secret uu___204 @x3 @x4 @x5)))
                    ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
                    (and
                     ;; def=FStar.ConstantTime.Integers.fsti(151,17-151,18); use=FStar.ConstantTime.Integers.fsti(154,21-154,22)
                     (or
                      label_3
                      (HasType @x1 (FStar.ConstantTime.Integers.secret_int uu___204 @x3 @x4 @x5)))
                     ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
                     (forall ((@x6 Term))
                      (! (implies
                        (and
                         (HasType
                          @x6
                          (let ((@lb7 @x0))
                           (ite
                            (is-FStar.ConstantTime.Integers.Secret @lb7)
                            (FStar.ConstantTime.Integers.secret_int
                             uu___204
                             (FStar.ConstantTime.Integers.Secret_@sl @lb7)
                             (FStar.ConstantTime.Integers.Secret_@l @lb7)
                             (FStar.ConstantTime.Integers.Secret_@sw @lb7))
                            (ite
                             (is-FStar.ConstantTime.Integers.Public @lb7)
                             (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb7))
                             Tm_unit))))
                         ;; def=FStar.ConstantTime.Integers.fsti(49,38-154,41); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
                         (= @x1 @x6))
                        ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
                        (forall ((@x7 Term))
                         (! (implies
                           (and
                            (HasType @x7 (FStar.Integers.int_t @x5))
                            ;; def=FStar.ConstantTime.Integers.fsti(151,31-154,41); use=FStar.ConstantTime.Integers.fsti(152,2-154,41)
                            (= (FStar.ConstantTime.Integers.m uu___204 @x3 @x4 @x5 @x1) @x7))
                           ;; def=FStar.ConstantTime.Integers.fsti(154,18-154,41); use=FStar.ConstantTime.Integers.fsti(154,18-154,41)
                           (or
                            label_4
                            (HasType
                             (FStar.ConstantTime.Integers.m uu___204 @x3 @x4 @x5 @x1)
                             (let
                               ((@lb8
                                 (let ((@lb8 @x0))
                                  (ite
                                   (is-FStar.ConstantTime.Integers.Secret @lb8)
                                   (FStar.ConstantTime.Integers.Secret_@sw @lb8)
                                   (ite
                                    (is-FStar.ConstantTime.Integers.Public @lb8)
                                    (FStar.ConstantTime.Integers.Public_@sw @lb8)
                                    Tm_unit)))))
                              (ite
                               (and
                                (is-FStar.Integers.Unsigned @lb8)
                                (is-FStar.Integers.W8 (FStar.Integers.Unsigned_@_0 @lb8)))
                               (FStar.UInt8.t Dummy_value)
                               (ite
                                (and
                                 (is-FStar.Integers.Unsigned @lb8)
                                 (is-FStar.Integers.W16 (FStar.Integers.Unsigned_@_0 @lb8)))
                                (FStar.UInt16.t Dummy_value)
                                (ite
                                 (and
                                  (is-FStar.Integers.Unsigned @lb8)
                                  (is-FStar.Integers.W32 (FStar.Integers.Unsigned_@_0 @lb8)))
                                 (FStar.UInt32.t Dummy_value)
                                 (ite
                                  (and
                                   (is-FStar.Integers.Unsigned @lb8)
                                   (is-FStar.Integers.W64 (FStar.Integers.Unsigned_@_0 @lb8)))
                                  (FStar.UInt64.t Dummy_value)
                                  (ite
                                   (and
                                    (is-FStar.Integers.Unsigned @lb8)
                                    (is-FStar.Integers.W128 (FStar.Integers.Unsigned_@_0 @lb8)))
                                   (FStar.UInt128.t Dummy_value)
                                   (ite
                                    (and
                                     (is-FStar.Integers.Signed @lb8)
                                     (is-FStar.Integers.Winfinite (FStar.Integers.Signed_@_0 @lb8)))
                                    Prims.int
                                    (ite
                                     (and
                                      (is-FStar.Integers.Signed @lb8)
                                      (is-FStar.Integers.W8 (FStar.Integers.Signed_@_0 @lb8)))
                                     (FStar.Int8.t Dummy_value)
                                     (ite
                                      (and
                                       (is-FStar.Integers.Signed @lb8)
                                       (is-FStar.Integers.W16 (FStar.Integers.Signed_@_0 @lb8)))
                                      (FStar.Int16.t Dummy_value)
                                      (ite
                                       (and
                                        (is-FStar.Integers.Signed @lb8)
                                        (is-FStar.Integers.W32 (FStar.Integers.Signed_@_0 @lb8)))
                                       (FStar.Int32.t Dummy_value)
                                       (ite
                                        (and
                                         (is-FStar.Integers.Signed @lb8)
                                         (is-FStar.Integers.W64 (FStar.Integers.Signed_@_0 @lb8)))
                                        (FStar.Int64.t Dummy_value)
                                        (ite
                                         (and
                                          (is-FStar.Integers.Signed @lb8)
                                          (is-FStar.Integers.W128 (FStar.Integers.Signed_@_0 @lb8)))
                                         (FStar.Int128.t Dummy_value)
                                         Tm_unit)))))))))))))))
                          :qid @query.8)))
                       :qid @query.7))))
                   :qid @query.6)))
                :qid @query.5)))
             :qid @query.4)))))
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

; QUERY ID: (FStar.ConstantTime.Integers.i, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___77 () Universe)
(declare-fun label_3 () Bool)
(declare-fun label_2 () Bool)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (q: FStar.ConstantTime.Integers.qual{Secret? q})
;   (x:
;   ((match q with
;       | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;       | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)
;     <:
;     Type0)).
;   FStar.Integers.width_of_sw (match q with
;       | FStar.ConstantTime.Integers.Secret _ sw -> sw
;       | FStar.ConstantTime.Integers.Public sw -> sw) <>
;   FStar.Integers.Winfinite /\
;   FStar.Integers.width_of_sw (match q with
;       | FStar.ConstantTime.Integers.Secret _ sw -> sw
;       | FStar.ConstantTime.Integers.Public sw -> sw) <>
;   FStar.Integers.W128 /\
;   Prims.has_type x
;     (FStar.ConstantTime.Integers.secret_int (let FStar.ConstantTime.Integers.Secret l _ = q in
;           l)
;         (match q with
;           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;           | FStar.ConstantTime.Integers.Public sw -> sw))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let as_secret’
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
      (and
       (HasType @x0 (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b uu___77))
       (HasType
        @x1
        (let ((@lb2 @x0))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb2)
          (FStar.ConstantTime.Integers.secret_int
           uu___77
           (FStar.ConstantTime.Integers.Secret_@sl @lb2)
           (FStar.ConstantTime.Integers.Secret_@l @lb2)
           (FStar.ConstantTime.Integers.Secret_@sw @lb2))
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb2)
           (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb2))
           Tm_unit)))))
      ;; def=FStar.ConstantTime.Integers.fsti(158,36-159,41); use=FStar.ConstantTime.Integers.fsti(159,30-160,5)
      (and
       ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(159,30-159,41)
       (or
        label_1
        ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(160,4-160,5)
        (not
         (=
          (FStar.Integers.width_of_sw
           (let ((@lb2 @x0))
            (ite
             (is-FStar.ConstantTime.Integers.Secret @lb2)
             (FStar.ConstantTime.Integers.Secret_@sw @lb2)
             (ite
              (is-FStar.ConstantTime.Integers.Public @lb2)
              (FStar.ConstantTime.Integers.Public_@sw @lb2)
              Tm_unit))))
          FStar.Integers.Winfinite@tok)))
       ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(159,30-159,41)
       (or
        label_2
        ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(160,4-160,5)
        (not
         (=
          (FStar.Integers.width_of_sw
           (let ((@lb2 @x0))
            (ite
             (is-FStar.ConstantTime.Integers.Secret @lb2)
             (FStar.ConstantTime.Integers.Secret_@sw @lb2)
             (ite
              (is-FStar.ConstantTime.Integers.Public @lb2)
              (FStar.ConstantTime.Integers.Public_@sw @lb2)
              Tm_unit))))
          FStar.Integers.W128@tok)))
       ;; def=FStar.ConstantTime.Integers.fsti(158,36-158,37); use=FStar.ConstantTime.Integers.fsti(160,4-160,5)
       (or
        label_3
        (HasType
         @x1
         (FStar.ConstantTime.Integers.secret_int
          uu___77
          (FStar.ConstantTime.Integers.__proj__Secret__item__sl uu___77 @x0)
          (let ((@lb2 @x0))
           (ite
            (is-FStar.ConstantTime.Integers.Secret @lb2)
            (FStar.ConstantTime.Integers.Secret_@l @lb2)
            Tm_unit))
          (let ((@lb2 @x0))
           (ite
            (is-FStar.ConstantTime.Integers.Secret @lb2)
            (FStar.ConstantTime.Integers.Secret_@sw @lb2)
            (ite
             (is-FStar.ConstantTime.Integers.Public @lb2)
             (FStar.ConstantTime.Integers.Public_@sw @lb2)
             Tm_unit))))))))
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

; QUERY ID: (FStar.ConstantTime.Integers.as_secret, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___69 () Universe)
(declare-fun label_1 () Bool)

; Encoding query formula : forall (q: FStar.ConstantTime.Integers.qual{Public? q})
;   (x:
;   ((match q with
;       | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;       | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)
;     <:
;     Type0)).
;   (* - Could not prove post-condition *)
;   Prims.has_type x
;     (FStar.Integers.int_t (match q with
;           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;           | FStar.ConstantTime.Integers.Public sw -> sw))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let as_public’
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
      (and
       (HasType @x0 (Tm_refine_6c891b4f84d0d42e0bd9d0efe3882f6c uu___69))
       (HasType
        @x1
        (let ((@lb2 @x0))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb2)
          (FStar.ConstantTime.Integers.secret_int
           uu___69
           (FStar.ConstantTime.Integers.Secret_@sl @lb2)
           (FStar.ConstantTime.Integers.Secret_@l @lb2)
           (FStar.ConstantTime.Integers.Secret_@sw @lb2))
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb2)
           (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb2))
           Tm_unit)))))
      ;; def=FStar.ConstantTime.Integers.fsti(164,36-164,37); use=FStar.ConstantTime.Integers.fsti(166,4-166,5)
      (or
       label_1
       (HasType
        @x1
        (FStar.Integers.int_t
         (let ((@lb2 @x0))
          (ite
           (is-FStar.ConstantTime.Integers.Secret @lb2)
           (FStar.ConstantTime.Integers.Secret_@sw @lb2)
           (ite
            (is-FStar.ConstantTime.Integers.Public @lb2)
            (FStar.ConstantTime.Integers.Public_@sw @lb2)
            Tm_unit)))))))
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

; QUERY ID: (FStar.ConstantTime.Integers.as_public, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ConstantTime.Integers.addition (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_31c65df648c9331b3f5ec0595503faa5 (Universe Term Term Term Term) Term)
(declare-fun Tm_refine_f277dccbd12cb8798907ec819a6fe224 (Universe Term Term Term Term Term) Term)
; kick_partial_app
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition_mod; Namespace FStar.ConstantTime.Integers
(assert
 (! (forall ((@u0 Universe) (@x1 Term))
   (! (=
     (FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1)
     (ApplyTT (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0) @x1))
    :pattern ((FStar.IFC.__proj__SemiLattice__item__lub @u0 @x1))
    :qid @kick_partial_app_82c766e6593f3477d957ef6f6cb76e95))
  :named @kick_partial_app_82c766e6593f3477d957ef6f6cb76e95))
; Equation for FStar.ConstantTime.Integers.addition
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(66,4-66,12); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ConstantTime.Integers.addition @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.IFC.join
      @u0
      U_zero
      @x1
      @x2
      (FStar.Ghost.hide
       @u0
       (FStar.IFC.__proj__SemiLattice__item__carrier
        @u0
        (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0)
          (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
         (FStar.Ghost.reveal
          @u0
          (FStar.IFC.__proj__SemiLattice__item__carrier
           @u0
           (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
          @x2))
        (FStar.Ghost.reveal
         @u0
         (FStar.IFC.__proj__SemiLattice__item__carrier
          @u0
          (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
         @x2)))
      (FStar.Integers.int_t @x3)
      (FStar.IFC.map
       U_zero
       U_zero
       @u0
       (FStar.Integers.int_t @x3)
       (FStar.IFC.protected
        @u0
        U_zero
        @x1
        (FStar.Ghost.hide
         @u0
         (FStar.IFC.__proj__SemiLattice__item__carrier
          @u0
          (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0)
            (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
           (FStar.Ghost.reveal
            @u0
            (FStar.IFC.__proj__SemiLattice__item__carrier
             @u0
             (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
            @x2))
          (FStar.Ghost.reveal
           @u0
           (FStar.IFC.__proj__SemiLattice__item__carrier
            @u0
            (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
           @x2)))
        (FStar.Integers.int_t @x3))
       @x1
       @x2
       @x4
       (Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 @u0 @x1 @x2 @x3 @x4 @x5))))
    :pattern ((FStar.ConstantTime.Integers.addition @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.ConstantTime.Integers.addition))
  :named equation_FStar.ConstantTime.Integers.addition))
; haseq for Tm_refine_31c65df648c9331b3f5ec0595503faa5
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(98,13-98,56); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4)))
     (Valid (Prims.hasEq U_zero (FStar.ConstantTime.Integers.secret_int @u0 @x2 @x3 @x1))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4))))
    :qid haseqTm_refine_31c65df648c9331b3f5ec0595503faa5))
  :named haseqTm_refine_31c65df648c9331b3f5ec0595503faa5))
; haseq for Tm_refine_f277dccbd12cb8798907ec819a6fe224
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(99,10-99,46); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_f277dccbd12cb8798907ec819a6fe224 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_f277dccbd12cb8798907ec819a6fe224 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_f277dccbd12cb8798907ec819a6fe224))
  :named haseqTm_refine_f277dccbd12cb8798907ec819a6fe224))
; interpretation_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(71,6-72,22); use=FStar.ConstantTime.Integers.fst(71,6-72,22)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (FStar.IFC.join
      @u1
      U_zero
      @x2
      @x3
      @x3
      (FStar.Integers.int_t @x4)
      (FStar.IFC.map
       U_zero
       U_zero
       @u1
       (FStar.Integers.int_t @x4)
       (FStar.IFC.protected @u1 U_zero @x2 @x3 (FStar.Integers.int_t @x4))
       @x2
       @x3
       @x6
       (Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 @u1 @x2 @x3 @x4 @x6 @x0))))
    :pattern ((ApplyTT (Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75))
  :named interpretation_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75))
; interpretation_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(72,6-72,22); use=FStar.ConstantTime.Integers.fst(72,6-72,22)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (FStar.IFC.hide
      @u1
      U_zero
      @x2
      @x3
      (FStar.Integers.int_t @x4)
      (FStar.Integers.op_Plus @x4 @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852))
  :named interpretation_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852))
; refinement_interpretation
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(98,13-98,56); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u2 @x3 @x4 @x5 @x6))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ConstantTime.Integers.secret_int @u2 @x4 @x5 @x3))
      ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
      (Valid
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
       (FStar.Integers.within_bounds_
        @x3
        (Prims.op_Addition
         (FStar.Integers.v @x3 (FStar.ConstantTime.Integers.m @u2 @x4 @x5 @x3 @x6))
         (FStar.Integers.v @x3 (FStar.ConstantTime.Integers.m @u2 @x4 @x5 @x3 @x1)))))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u2 @x3 @x4 @x5 @x6)))
    :qid refinement_interpretation_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
  :named refinement_interpretation_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
; refinement_interpretation
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(99,10-99,46); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_f277dccbd12cb8798907ec819a6fe224 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ConstantTime.Integers.secret_int @u2 @x3 @x4 @x5))
      ;; def=FStar.ConstantTime.Integers.fsti(99,28-99,44); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
      (=
       (FStar.ConstantTime.Integers.m @u2 @x3 @x4 @x5 @x1)
       (FStar.Integers.op_Plus
        @x5
        (FStar.ConstantTime.Integers.m @u2 @x3 @x4 @x5 @x6)
        (FStar.ConstantTime.Integers.m @u2 @x3 @x4 @x5 @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_f277dccbd12cb8798907ec819a6fe224 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_f277dccbd12cb8798907ec819a6fe224))
  :named refinement_interpretation_Tm_refine_f277dccbd12cb8798907ec819a6fe224))
; refinement kinding
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(98,13-98,56); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term))
   (! (HasType (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x1 @x2 @x3 @x4) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
  :named refinement_kinding_Tm_refine_31c65df648c9331b3f5ec0595503faa5))
; refinement kinding
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(99,10-99,46); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_f277dccbd12cb8798907ec819a6fe224 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_f277dccbd12cb8798907ec819a6fe224 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_f277dccbd12cb8798907ec819a6fe224))
  :named refinement_kinding_Tm_refine_f277dccbd12cb8798907ec819a6fe224))
; free var typing
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(66,4-66,12); use=FStar.ConstantTime.Integers.fst(66,4-66,12)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (FStar.IFC.sl @u0))
      (HasType @x2 (FStar.IFC.lattice_element @u0 @x1))
      (HasType @x3 FStar.ConstantTime.Integers.sw)
      (HasType @x4 (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3))
      (HasType @x5 (Tm_refine_31c65df648c9331b3f5ec0595503faa5 @u0 @x3 @x1 @x2 @x4)))
     (HasType
      (FStar.ConstantTime.Integers.addition @u0 @x1 @x2 @x3 @x4 @x5)
      (Tm_refine_f277dccbd12cb8798907ec819a6fe224 @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.ConstantTime.Integers.addition @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.ConstantTime.Integers.addition))
  :named typing_FStar.ConstantTime.Integers.addition))
; typing_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(71,6-72,22); use=FStar.ConstantTime.Integers.fst(71,6-72,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75 @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75))
  :named typing_Tm_abs_3cde52509c78ea27e8be2a14b2a6bb75))
; typing_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(72,6-72,22); use=FStar.ConstantTime.Integers.fst(72,6-72,22)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_467943ec1ad1a4f0e0ef7238d3584852 @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852))
  :named typing_Tm_abs_467943ec1ad1a4f0e0ef7238d3584852))
(push) ;; push{1
; universe local constant
(declare-fun uu___710 () Universe)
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
(declare-fun Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(173,28-173,55); use=FStar.ConstantTime.Integers.fsti(173,28-173,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca))
  :named refinement_kinding_Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(173,28-173,55); use=FStar.ConstantTime.Integers.fsti(173,28-173,55)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca @u2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (let ((@lb5 @x3))
        (ite
         (is-FStar.ConstantTime.Integers.Secret @lb5)
         (FStar.ConstantTime.Integers.secret_int
          @u2
          (FStar.ConstantTime.Integers.Secret_@sl @lb5)
          (FStar.ConstantTime.Integers.Secret_@l @lb5)
          (FStar.ConstantTime.Integers.Secret_@sw @lb5))
         (ite
          (is-FStar.ConstantTime.Integers.Public @lb5)
          (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb5))
          Tm_unit))))
      ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(173,35-173,37)
      (Valid
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(173,35-173,37)
       (FStar.Integers.within_bounds_
        (let ((@lb5 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb5)
          (FStar.ConstantTime.Integers.Secret_@sw @lb5)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb5)
           (FStar.ConstantTime.Integers.Public_@sw @lb5)
           Tm_unit)))
        (Prims.op_Addition
         (FStar.Integers.v
          (let ((@lb5 @x3))
           (ite
            (is-FStar.ConstantTime.Integers.Secret @lb5)
            (FStar.ConstantTime.Integers.Secret_@sw @lb5)
            (ite
             (is-FStar.ConstantTime.Integers.Public @lb5)
             (FStar.ConstantTime.Integers.Public_@sw @lb5)
             Tm_unit)))
          (let ((@lb5 @x3))
           (ite
            (is-FStar.ConstantTime.Integers.Public @lb5)
            @x4
            (ite
             (is-FStar.ConstantTime.Integers.Secret @lb5)
             (FStar.ConstantTime.Integers.m
              @u2
              (FStar.ConstantTime.Integers.Secret_@sl @lb5)
              (FStar.ConstantTime.Integers.Secret_@l @lb5)
              (FStar.ConstantTime.Integers.Secret_@sw @lb5)
              @x4)
             Tm_unit))))
         (FStar.Integers.v
          (let ((@lb5 @x3))
           (ite
            (is-FStar.ConstantTime.Integers.Secret @lb5)
            (FStar.ConstantTime.Integers.Secret_@sw @lb5)
            (ite
             (is-FStar.ConstantTime.Integers.Public @lb5)
             (FStar.ConstantTime.Integers.Public_@sw @lb5)
             Tm_unit)))
          (let ((@lb5 @x3))
           (ite
            (is-FStar.ConstantTime.Integers.Public @lb5)
            @x1
            (ite
             (is-FStar.ConstantTime.Integers.Secret @lb5)
             (FStar.ConstantTime.Integers.m
              @u2
              (FStar.ConstantTime.Integers.Secret_@sl @lb5)
              (FStar.ConstantTime.Integers.Secret_@l @lb5)
              (FStar.ConstantTime.Integers.Secret_@sw @lb5)
              @x1)
             Tm_unit)))))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca))
  :named refinement_interpretation_Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca))
; haseq for Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(173,28-173,55); use=FStar.ConstantTime.Integers.fsti(173,28-173,55)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       U_zero
       (let ((@lb3 @x1))
        (ite
         (is-FStar.ConstantTime.Integers.Secret @lb3)
         (FStar.ConstantTime.Integers.secret_int
          @u0
          (FStar.ConstantTime.Integers.Secret_@sl @lb3)
          (FStar.ConstantTime.Integers.Secret_@l @lb3)
          (FStar.ConstantTime.Integers.Secret_@sw @lb3))
         (ite
          (is-FStar.ConstantTime.Integers.Public @lb3)
          (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb3))
          Tm_unit))))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca @u0 @x1 @x2))))
    :qid haseqTm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca))
  :named haseqTm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca))
(declare-fun Tm_refine_63c983b5c13dd5ae75abb6052f4efd16 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Integers.fst(150,10-150,52); use=FStar.ConstantTime.Integers.fsti(176,32-176,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_63c983b5c13dd5ae75abb6052f4efd16 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_63c983b5c13dd5ae75abb6052f4efd16 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_63c983b5c13dd5ae75abb6052f4efd16))
  :named refinement_kinding_Tm_refine_63c983b5c13dd5ae75abb6052f4efd16))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Integers.fst(150,10-150,52); use=FStar.ConstantTime.Integers.fsti(176,32-176,33)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_63c983b5c13dd5ae75abb6052f4efd16 @u2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.Integers.int_t
        (let ((@lb5 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb5)
          (FStar.ConstantTime.Integers.Secret_@sw @lb5)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb5)
           (FStar.ConstantTime.Integers.Public_@sw @lb5)
           Tm_unit)))))
      ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(176,32-176,33)
      (Valid
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(176,32-176,33)
       (FStar.Integers.within_bounds_
        (let ((@lb5 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb5)
          (FStar.ConstantTime.Integers.Secret_@sw @lb5)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb5)
           (FStar.ConstantTime.Integers.Public_@sw @lb5)
           Tm_unit)))
        (Prims.op_Addition
         (FStar.Integers.v
          (let ((@lb5 @x3))
           (ite
            (is-FStar.ConstantTime.Integers.Secret @lb5)
            (FStar.ConstantTime.Integers.Secret_@sw @lb5)
            (ite
             (is-FStar.ConstantTime.Integers.Public @lb5)
             (FStar.ConstantTime.Integers.Public_@sw @lb5)
             Tm_unit)))
          @x4)
         (FStar.Integers.v
          (let ((@lb5 @x3))
           (ite
            (is-FStar.ConstantTime.Integers.Secret @lb5)
            (FStar.ConstantTime.Integers.Secret_@sw @lb5)
            (ite
             (is-FStar.ConstantTime.Integers.Public @lb5)
             (FStar.ConstantTime.Integers.Public_@sw @lb5)
             Tm_unit)))
          @x1))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_63c983b5c13dd5ae75abb6052f4efd16 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_63c983b5c13dd5ae75abb6052f4efd16))
  :named refinement_interpretation_Tm_refine_63c983b5c13dd5ae75abb6052f4efd16))
; haseq for Tm_refine_63c983b5c13dd5ae75abb6052f4efd16
;;; Fact-ids: 
(assert
 (! ;; def=FStar.Integers.fst(150,10-150,52); use=FStar.ConstantTime.Integers.fsti(176,32-176,33)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_63c983b5c13dd5ae75abb6052f4efd16 @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.Integers.int_t
        (let ((@lb3 @x1))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb3)
          (FStar.ConstantTime.Integers.Secret_@sw @lb3)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb3)
           (FStar.ConstantTime.Integers.Public_@sw @lb3)
           Tm_unit)))))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_63c983b5c13dd5ae75abb6052f4efd16 @u0 @x1 @x2))))
    :qid haseqTm_refine_63c983b5c13dd5ae75abb6052f4efd16))
  :named haseqTm_refine_63c983b5c13dd5ae75abb6052f4efd16))
(declare-fun Tm_refine_9ba6d842266e78f23660ec3f11fd55c3 (Universe Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(98,13-98,56); use=FStar.ConstantTime.Integers.fsti(177,35-177,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (HasType (Tm_refine_9ba6d842266e78f23660ec3f11fd55c3 @u0 @x1 @x2) (Tm_type U_zero))
    :pattern ((HasType (Tm_refine_9ba6d842266e78f23660ec3f11fd55c3 @u0 @x1 @x2) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9ba6d842266e78f23660ec3f11fd55c3))
  :named refinement_kinding_Tm_refine_9ba6d842266e78f23660ec3f11fd55c3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(98,13-98,56); use=FStar.ConstantTime.Integers.fsti(177,35-177,43)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9ba6d842266e78f23660ec3f11fd55c3 @u2 @x3 @x4))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.ConstantTime.Integers.secret_int
        @u2
        (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
        (let ((@lb5 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb5)
          (FStar.ConstantTime.Integers.Secret_@l @lb5)
          Tm_unit))
        (let ((@lb5 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb5)
          (FStar.ConstantTime.Integers.Secret_@sw @lb5)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb5)
           (FStar.ConstantTime.Integers.Public_@sw @lb5)
           Tm_unit)))))
      ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(177,35-177,43)
      (Valid
       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(177,35-177,43)
       (FStar.Integers.within_bounds_
        (let ((@lb5 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb5)
          (FStar.ConstantTime.Integers.Secret_@sw @lb5)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb5)
           (FStar.ConstantTime.Integers.Public_@sw @lb5)
           Tm_unit)))
        (Prims.op_Addition
         (FStar.Integers.v
          (let ((@lb5 @x3))
           (ite
            (is-FStar.ConstantTime.Integers.Secret @lb5)
            (FStar.ConstantTime.Integers.Secret_@sw @lb5)
            (ite
             (is-FStar.ConstantTime.Integers.Public @lb5)
             (FStar.ConstantTime.Integers.Public_@sw @lb5)
             Tm_unit)))
          (FStar.ConstantTime.Integers.m
           @u2
           (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
           (let ((@lb5 @x3))
            (ite
             (is-FStar.ConstantTime.Integers.Secret @lb5)
             (FStar.ConstantTime.Integers.Secret_@l @lb5)
             Tm_unit))
           (let ((@lb5 @x3))
            (ite
             (is-FStar.ConstantTime.Integers.Secret @lb5)
             (FStar.ConstantTime.Integers.Secret_@sw @lb5)
             (ite
              (is-FStar.ConstantTime.Integers.Public @lb5)
              (FStar.ConstantTime.Integers.Public_@sw @lb5)
              Tm_unit)))
           @x4))
         (FStar.Integers.v
          (let ((@lb5 @x3))
           (ite
            (is-FStar.ConstantTime.Integers.Secret @lb5)
            (FStar.ConstantTime.Integers.Secret_@sw @lb5)
            (ite
             (is-FStar.ConstantTime.Integers.Public @lb5)
             (FStar.ConstantTime.Integers.Public_@sw @lb5)
             Tm_unit)))
          (FStar.ConstantTime.Integers.m
           @u2
           (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
           (let ((@lb5 @x3))
            (ite
             (is-FStar.ConstantTime.Integers.Secret @lb5)
             (FStar.ConstantTime.Integers.Secret_@l @lb5)
             Tm_unit))
           (let ((@lb5 @x3))
            (ite
             (is-FStar.ConstantTime.Integers.Secret @lb5)
             (FStar.ConstantTime.Integers.Secret_@sw @lb5)
             (ite
              (is-FStar.ConstantTime.Integers.Public @lb5)
              (FStar.ConstantTime.Integers.Public_@sw @lb5)
              Tm_unit)))
           @x1)))))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9ba6d842266e78f23660ec3f11fd55c3 @u2 @x3 @x4)))
    :qid refinement_interpretation_Tm_refine_9ba6d842266e78f23660ec3f11fd55c3))
  :named refinement_interpretation_Tm_refine_9ba6d842266e78f23660ec3f11fd55c3))
; haseq for Tm_refine_9ba6d842266e78f23660ec3f11fd55c3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(98,13-98,56); use=FStar.ConstantTime.Integers.fsti(177,35-177,43)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9ba6d842266e78f23660ec3f11fd55c3 @u0 @x1 @x2)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.ConstantTime.Integers.secret_int
        @u0
        (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u0 @x1)
        (let ((@lb3 @x1))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb3)
          (FStar.ConstantTime.Integers.Secret_@l @lb3)
          Tm_unit))
        (let ((@lb3 @x1))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb3)
          (FStar.ConstantTime.Integers.Secret_@sw @lb3)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb3)
           (FStar.ConstantTime.Integers.Public_@sw @lb3)
           Tm_unit)))))))
    :pattern ((Valid (Prims.hasEq U_zero (Tm_refine_9ba6d842266e78f23660ec3f11fd55c3 @u0 @x1 @x2))))
    :qid haseqTm_refine_9ba6d842266e78f23660ec3f11fd55c3))
  :named haseqTm_refine_9ba6d842266e78f23660ec3f11fd55c3))
(declare-fun Tm_refine_9c3a2276f67d3193c30823647582012f (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(99,10-99,46); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_9c3a2276f67d3193c30823647582012f @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_9c3a2276f67d3193c30823647582012f @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_9c3a2276f67d3193c30823647582012f))
  :named refinement_kinding_Tm_refine_9c3a2276f67d3193c30823647582012f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(99,10-99,46); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_9c3a2276f67d3193c30823647582012f @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.ConstantTime.Integers.secret_int
        @u2
        (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
        (let ((@lb6 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb6)
          (FStar.ConstantTime.Integers.Secret_@l @lb6)
          Tm_unit))
        (let ((@lb6 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb6)
          (FStar.ConstantTime.Integers.Secret_@sw @lb6)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb6)
           (FStar.ConstantTime.Integers.Public_@sw @lb6)
           Tm_unit)))))
      ;; def=FStar.ConstantTime.Integers.fsti(99,28-99,44); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
      (=
       (FStar.ConstantTime.Integers.m
        @u2
        (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
        (let ((@lb6 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb6)
          (FStar.ConstantTime.Integers.Secret_@l @lb6)
          Tm_unit))
        (let ((@lb6 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb6)
          (FStar.ConstantTime.Integers.Secret_@sw @lb6)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb6)
           (FStar.ConstantTime.Integers.Public_@sw @lb6)
           Tm_unit)))
        @x1)
       (FStar.Integers.op_Plus
        (let ((@lb6 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb6)
          (FStar.ConstantTime.Integers.Secret_@sw @lb6)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb6)
           (FStar.ConstantTime.Integers.Public_@sw @lb6)
           Tm_unit)))
        (FStar.ConstantTime.Integers.m
         @u2
         (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
         (let ((@lb6 @x3))
          (ite
           (is-FStar.ConstantTime.Integers.Secret @lb6)
           (FStar.ConstantTime.Integers.Secret_@l @lb6)
           Tm_unit))
         (let ((@lb6 @x3))
          (ite
           (is-FStar.ConstantTime.Integers.Secret @lb6)
           (FStar.ConstantTime.Integers.Secret_@sw @lb6)
           (ite
            (is-FStar.ConstantTime.Integers.Public @lb6)
            (FStar.ConstantTime.Integers.Public_@sw @lb6)
            Tm_unit)))
         @x4)
        (FStar.ConstantTime.Integers.m
         @u2
         (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
         (let ((@lb6 @x3))
          (ite
           (is-FStar.ConstantTime.Integers.Secret @lb6)
           (FStar.ConstantTime.Integers.Secret_@l @lb6)
           Tm_unit))
         (let ((@lb6 @x3))
          (ite
           (is-FStar.ConstantTime.Integers.Secret @lb6)
           (FStar.ConstantTime.Integers.Secret_@sw @lb6)
           (ite
            (is-FStar.ConstantTime.Integers.Public @lb6)
            (FStar.ConstantTime.Integers.Public_@sw @lb6)
            Tm_unit)))
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_9c3a2276f67d3193c30823647582012f @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_9c3a2276f67d3193c30823647582012f))
  :named refinement_interpretation_Tm_refine_9c3a2276f67d3193c30823647582012f))
; haseq for Tm_refine_9c3a2276f67d3193c30823647582012f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(99,10-99,46); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_9c3a2276f67d3193c30823647582012f @u0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.ConstantTime.Integers.secret_int
        @u0
        (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u0 @x1)
        (let ((@lb4 @x1))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb4)
          (FStar.ConstantTime.Integers.Secret_@l @lb4)
          Tm_unit))
        (let ((@lb4 @x1))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb4)
          (FStar.ConstantTime.Integers.Secret_@sw @lb4)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb4)
           (FStar.ConstantTime.Integers.Public_@sw @lb4)
           Tm_unit)))))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_9c3a2276f67d3193c30823647582012f @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_9c3a2276f67d3193c30823647582012f))
  :named haseqTm_refine_9c3a2276f67d3193c30823647582012f))
; Encoding query formula : forall (q: FStar.ConstantTime.Integers.qual)
;   (x:
;   ((match q with
;       | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;       | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)
;     <:
;     Type0))
;   (y:
;   ((match q with
;       | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;       | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)
;     <:
;     Type0)
;     { FStar.Integers.within_bounds' (match q with
;           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;           | FStar.ConstantTime.Integers.Public sw -> sw)
;         (FStar.Integers.v (match q with
;               | FStar.ConstantTime.Integers.Public _ -> x
;               | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.m x) +
;           FStar.Integers.v (match q with
;               | FStar.ConstantTime.Integers.Public _ -> y
;               | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.m y)) }).
;   (* - Could not prove post-condition *)
;   (forall (_:
;       (match q with
;         | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;         | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)).
;       Prims.has_type _
;         (match q with
;           | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;           | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)) /\
;   (forall (k:
;       Prims.pure_post (match q with
;           | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;           | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)).
;       (forall (x:
;           (match q with
;             | FStar.ConstantTime.Integers.Secret #_ l s ->
;               FStar.ConstantTime.Integers.secret_int l s
;             | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)).
;           {:pattern Prims.guard_free (k x)}
;           k x) ==>
;       (~(Public? q) /\ ~(Secret? q) ==> Prims.l_False) /\
;       (forall (b: FStar.Integers.signed_width).
;           q == FStar.ConstantTime.Integers.Public b ==>
;           Public? q /\
;           (forall (any_result: FStar.ConstantTime.Integers.qual).
;               q == any_result ==>
;               (forall (any_result:
;                   FStar.Integers.int_t (match q with
;                       | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                       | FStar.ConstantTime.Integers.Public sw -> sw)).
;                   x == any_result ==>
;                   Public? q /\
;                   (forall (any_result: FStar.ConstantTime.Integers.qual).
;                       q == any_result ==>
;                       (forall (any_result:
;                           FStar.Integers.int_t (match q with
;                               | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                               | FStar.ConstantTime.Integers.Public sw -> sw)).
;                           y == any_result ==>
;                           FStar.Integers.within_bounds' (match q with
;                               | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                               | FStar.ConstantTime.Integers.Public sw -> sw)
;                             (FStar.Integers.v x + FStar.Integers.v y) /\
;                           (forall (return_val:
;                               y:
;                               FStar.Integers.int_t (match q with
;                                   | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                   | FStar.ConstantTime.Integers.Public sw -> sw)
;                                 { FStar.Integers.within_bounds' (match q with
;                                       | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                       | FStar.ConstantTime.Integers.Public sw -> sw)
;                                     (FStar.Integers.v x + FStar.Integers.v y) }).
;                               return_val == y ==>
;                               y == return_val ==>
;                               (forall (any_result:
;                                   FStar.Integers.int_t (match q with
;                                       | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                       | FStar.ConstantTime.Integers.Public sw -> sw)).
;                                   x + y == any_result ==>
;                                   Prims.has_type (x + y)
;                                     (match q with
;                                       | FStar.ConstantTime.Integers.Secret #_ l s ->
;                                         FStar.ConstantTime.Integers.secret_int l s
;                                       | FStar.ConstantTime.Integers.Public s ->
;                                         FStar.Integers.int_t s)))))))) /\
;       (~(Public? q) ==>
;         (forall (b: FStar.IFC.sl)
;             (b: FStar.IFC.lattice_element b)
;             (b: FStar.ConstantTime.Integers.sw).
;             q == FStar.ConstantTime.Integers.Secret b b ==>
;             Secret? q /\
;             (forall (any_result: FStar.ConstantTime.Integers.qual).
;                 q == any_result ==>
;                 (forall (any_result: FStar.IFC.sl).
;                     q.sl == any_result ==>
;                     Secret? q /\
;                     (forall (any_result: FStar.ConstantTime.Integers.qual).
;                         q == any_result ==>
;                         (forall (any_result: FStar.IFC.lattice_element q.sl).
;                             (let FStar.ConstantTime.Integers.Secret l _ = q in
;                               l) ==
;                             any_result ==>
;                             FStar.Integers.width_of_sw (match q with
;                                 | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                 | FStar.ConstantTime.Integers.Public sw -> sw) <>
;                             FStar.Integers.Winfinite /\
;                             FStar.Integers.width_of_sw (match q with
;                                 | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                 | FStar.ConstantTime.Integers.Public sw -> sw) <>
;                             FStar.Integers.W128 /\
;                             (forall (return_val: FStar.ConstantTime.Integers.sw).
;                                 return_val ==
;                                 (match q with
;                                   | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                   | FStar.ConstantTime.Integers.Public sw -> sw) ==>
;                                 Secret? q /\
;                                 (forall (any_result: FStar.ConstantTime.Integers.qual).
;                                     q == any_result ==>
;                                     (forall (any_result:
;                                         FStar.ConstantTime.Integers.secret_int (let
;                                             FStar.ConstantTime.Integers.Secret l _ =
;                                               q
;                                             in
;                                             l)
;                                           (match q with
;                                             | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                             | FStar.ConstantTime.Integers.Public sw -> sw)).
;                                         x == any_result ==>
;                                         Secret? q /\
;                                         (forall (any_result: FStar.ConstantTime.Integers.qual).
;                                             q == any_result ==>
;                                             (forall (any_result:
;                                                 FStar.ConstantTime.Integers.secret_int (let
;                                                     FStar.ConstantTime.Integers.Secret l _ =
;                                                       q
;                                                     in
;                                                     l)
;                                                   (match q with
;                                                     | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                                     | FStar.ConstantTime.Integers.Public sw -> sw)).
;                                                 y == any_result ==>
;                                                 FStar.Integers.within_bounds' (match q with
;                                                     | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                                     | FStar.ConstantTime.Integers.Public sw -> sw)
;                                                   (FStar.Integers.v (FStar.ConstantTime.Integers.m x
;                                                       ) +
;                                                     FStar.Integers.v (FStar.ConstantTime.Integers.m y
;                                                         )) /\
;                                                 (forall (return_val:
;                                                     y:
;                                                     FStar.ConstantTime.Integers.secret_int (let
;                                                         FStar.ConstantTime.Integers.Secret l _ =
;                                                           q
;                                                         in
;                                                         l)
;                                                       (match q with
;                                                         | FStar.ConstantTime.Integers.Secret _ sw ->
;                                                           sw
;                                                         | FStar.ConstantTime.Integers.Public sw ->
;                                                           sw)
;                                                       { FStar.Integers.within_bounds' (match q with
;                                                             | FStar.ConstantTime.Integers.Secret
;                                                               _
;                                                               sw ->
;                                                               sw
;                                                             | FStar.ConstantTime.Integers.Public sw ->
;                                                               sw)
;                                                           (FStar.Integers.v (FStar.ConstantTime.Integers.m
;                                                                   x) +
;                                                             FStar.Integers.v (FStar.ConstantTime.Integers.m
;                                                                   y)) }).
;                                                     return_val == y ==>
;                                                     y == return_val ==>
;                                                     (forall (any_result:
;                                                         z:
;                                                         FStar.ConstantTime.Integers.secret_int (let
;                                                             FStar.ConstantTime.Integers.Secret l _ =
;                                                               q
;                                                             in
;                                                             l)
;                                                           (match q with
;                                                             | FStar.ConstantTime.Integers.Secret
;                                                               _
;                                                               sw ->
;                                                               sw
;                                                             | FStar.ConstantTime.Integers.Public sw ->
;                                                               sw)
;                                                           { FStar.ConstantTime.Integers.m z ==
;                                                             FStar.ConstantTime.Integers.m x +
;                                                             FStar.ConstantTime.Integers.m y }).
;                                                         FStar.ConstantTime.Integers.addition x y ==
;                                                         any_result ==>
;                                                         Prims.has_type (FStar.ConstantTime.Integers.addition
;                                                               x
;                                                               y)
;                                                           (match q with
;                                                             | FStar.ConstantTime.Integers.Secret
;                                                               #_
;                                                               l
;                                                               s ->
;                                                               FStar.ConstantTime.Integers.secret_int
;                                                                 l
;                                                                 s
;                                                             | FStar.ConstantTime.Integers.Public s ->
;                                                               FStar.Integers.int_t s)))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Plus’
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
       (HasType @x0 (FStar.ConstantTime.Integers.qual uu___710))
       (HasType
        @x1
        (let ((@lb3 @x0))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb3)
          (FStar.ConstantTime.Integers.secret_int
           uu___710
           (FStar.ConstantTime.Integers.Secret_@sl @lb3)
           (FStar.ConstantTime.Integers.Secret_@l @lb3)
           (FStar.ConstantTime.Integers.Secret_@sw @lb3))
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb3)
           (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb3))
           Tm_unit))))
       (HasType @x2 (Tm_refine_6453d869f56b2b7dd8bf0c5e7ab6e9ca uu___710 @x0 @x1)))
      ;; def=FStar.ConstantTime.Integers.fsti(175,6-177,56); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
      (and
       ;; def=FStar.ConstantTime.Integers.fsti(175,6-177,56); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
       (forall ((@x3 Term))
        (! (implies
          (HasType
           @x3
           (let ((@lb4 @x0))
            (ite
             (is-FStar.ConstantTime.Integers.Secret @lb4)
             (FStar.ConstantTime.Integers.secret_int
              uu___710
              (FStar.ConstantTime.Integers.Secret_@sl @lb4)
              (FStar.ConstantTime.Integers.Secret_@l @lb4)
              (FStar.ConstantTime.Integers.Secret_@sw @lb4))
             (ite
              (is-FStar.ConstantTime.Integers.Public @lb4)
              (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb4))
              Tm_unit))))
          ;; def=FStar.ConstantTime.Integers.fsti(175,6-177,56); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
          (or
           label_1
           (HasType
            @x3
            (let ((@lb4 @x0))
             (ite
              (is-FStar.ConstantTime.Integers.Secret @lb4)
              (FStar.ConstantTime.Integers.secret_int
               uu___710
               (FStar.ConstantTime.Integers.Secret_@sl @lb4)
               (FStar.ConstantTime.Integers.Secret_@l @lb4)
               (FStar.ConstantTime.Integers.Secret_@sw @lb4))
              (ite
               (is-FStar.ConstantTime.Integers.Public @lb4)
               (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb4))
               Tm_unit))))))
         :qid @query.1))
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType
            @x3
            (Prims.pure_post
             U_zero
             (let ((@lb4 @x0))
              (ite
               (is-FStar.ConstantTime.Integers.Secret @lb4)
               (FStar.ConstantTime.Integers.secret_int
                uu___710
                (FStar.ConstantTime.Integers.Secret_@sl @lb4)
                (FStar.ConstantTime.Integers.Secret_@l @lb4)
                (FStar.ConstantTime.Integers.Secret_@sw @lb4))
               (ite
                (is-FStar.ConstantTime.Integers.Public @lb4)
                (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb4))
                Tm_unit)))))
           ;; def=Prims.fst(368,29-368,90); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
           (forall ((@x4 Term))
            (! ;; def=Prims.fst(368,86-368,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
              (ApplyTT @x3 @x4))
             :pattern ((ApplyTT @x3 @x4))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
          (and
           (implies
            ;; def=FStar.ConstantTime.Integers.fsti(173,12-173,13); use=FStar.ConstantTime.Integers.fsti(175,12-175,13)
            (and
             ;; def=FStar.ConstantTime.Integers.fsti(173,12-173,13); use=FStar.ConstantTime.Integers.fsti(175,12-175,13)
             (not
              ;; def=FStar.ConstantTime.Integers.fsti(173,12-173,13); use=FStar.ConstantTime.Integers.fsti(175,12-175,13)
              (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___710 @x0)))
             ;; def=FStar.ConstantTime.Integers.fsti(173,12-173,13); use=FStar.ConstantTime.Integers.fsti(175,12-175,13)
             (not
              ;; def=FStar.ConstantTime.Integers.fsti(173,12-173,13); use=FStar.ConstantTime.Integers.fsti(175,12-175,13)
              (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___710 @x0))))
            label_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 FStar.Integers.signed_width)
               ;; def=FStar.ConstantTime.Integers.fsti(173,12-176,16); use=FStar.ConstantTime.Integers.fsti(175,12-176,16)
               (= @x0 (FStar.ConstantTime.Integers.Public uu___710 @x4)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
              (and
               ;; def=FStar.ConstantTime.Integers.fsti(164,23-164,32); use=FStar.ConstantTime.Integers.fsti(173,25-173,26)
               (or
                label_3
                ;; def=FStar.ConstantTime.Integers.fsti(164,23-164,32); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___710 @x0)))
               ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 (FStar.ConstantTime.Integers.qual uu___710))
                   ;; def=FStar.ConstantTime.Integers.fsti(164,16-173,13); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                   (= @x0 @x5))
                  ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType
                       @x6
                       (FStar.Integers.int_t
                        (let ((@lb7 @x0))
                         (ite
                          (is-FStar.ConstantTime.Integers.Secret @lb7)
                          (FStar.ConstantTime.Integers.Secret_@sw @lb7)
                          (ite
                           (is-FStar.ConstantTime.Integers.Public @lb7)
                           (FStar.ConstantTime.Integers.Public_@sw @lb7)
                           Tm_unit)))))
                      ;; def=FStar.Integers.fst(149,11-149,12); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                      (= @x1 @x6))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                     (and
                      ;; def=FStar.ConstantTime.Integers.fsti(164,23-164,32); use=FStar.ConstantTime.Integers.fsti(173,33-173,34)
                      (or
                       label_4
                       ;; def=FStar.ConstantTime.Integers.fsti(164,23-164,32); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                       (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___710 @x0)))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 (FStar.ConstantTime.Integers.qual uu___710))
                          ;; def=FStar.ConstantTime.Integers.fsti(164,16-173,13); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                          (= @x0 @x7))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType
                              @x8
                              (FStar.Integers.int_t
                               (let ((@lb9 @x0))
                                (ite
                                 (is-FStar.ConstantTime.Integers.Secret @lb9)
                                 (FStar.ConstantTime.Integers.Secret_@sw @lb9)
                                 (ite
                                  (is-FStar.ConstantTime.Integers.Public @lb9)
                                  (FStar.ConstantTime.Integers.Public_@sw @lb9)
                                  Tm_unit)))))
                             ;; def=FStar.Integers.fst(150,10-150,52); use=FStar.ConstantTime.Integers.fsti(176,32-176,45)
                             (= @x2 @x8))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                            (and
                             ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(176,34-176,45)
                             (or
                              label_5
                              ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(176,34-176,45)
                              (Valid
                               ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(176,34-176,45)
                               (FStar.Integers.within_bounds_
                                (let ((@lb9 @x0))
                                 (ite
                                  (is-FStar.ConstantTime.Integers.Secret @lb9)
                                  (FStar.ConstantTime.Integers.Secret_@sw @lb9)
                                  (ite
                                   (is-FStar.ConstantTime.Integers.Public @lb9)
                                   (FStar.ConstantTime.Integers.Public_@sw @lb9)
                                   Tm_unit)))
                                (Prims.op_Addition
                                 (FStar.Integers.v
                                  (let ((@lb9 @x0))
                                   (ite
                                    (is-FStar.ConstantTime.Integers.Secret @lb9)
                                    (FStar.ConstantTime.Integers.Secret_@sw @lb9)
                                    (ite
                                     (is-FStar.ConstantTime.Integers.Public @lb9)
                                     (FStar.ConstantTime.Integers.Public_@sw @lb9)
                                     Tm_unit)))
                                  @x1)
                                 (FStar.Integers.v
                                  (let ((@lb9 @x0))
                                   (ite
                                    (is-FStar.ConstantTime.Integers.Secret @lb9)
                                    (FStar.ConstantTime.Integers.Secret_@sw @lb9)
                                    (ite
                                     (is-FStar.ConstantTime.Integers.Public @lb9)
                                     (FStar.ConstantTime.Integers.Public_@sw @lb9)
                                     Tm_unit)))
                                  @x2)))))
                             ;; def=Prims.fst(322,2-322,58); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x9
                                  (Tm_refine_63c983b5c13dd5ae75abb6052f4efd16 uu___710 @x0 @x1))
                                 ;; def=Prims.fst(322,26-322,41); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                 (= @x9 @x2)
                                 ;; def=FStar.Integers.fst(150,11-150,12); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                 (= @x2 @x9))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x10
                                     (FStar.Integers.int_t
                                      (let ((@lb11 @x0))
                                       (ite
                                        (is-FStar.ConstantTime.Integers.Secret @lb11)
                                        (FStar.ConstantTime.Integers.Secret_@sw @lb11)
                                        (ite
                                         (is-FStar.ConstantTime.Integers.Public @lb11)
                                         (FStar.ConstantTime.Integers.Public_@sw @lb11)
                                         Tm_unit)))))
                                    ;; def=FStar.ConstantTime.Integers.fsti(174,10-176,45); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                    (=
                                     (FStar.Integers.op_Plus
                                      (let ((@lb11 @x0))
                                       (ite
                                        (is-FStar.ConstantTime.Integers.Secret @lb11)
                                        (FStar.ConstantTime.Integers.Secret_@sw @lb11)
                                        (ite
                                         (is-FStar.ConstantTime.Integers.Public @lb11)
                                         (FStar.ConstantTime.Integers.Public_@sw @lb11)
                                         Tm_unit)))
                                      @x1
                                      @x2)
                                     @x10))
                                   ;; def=FStar.ConstantTime.Integers.fsti(176,20-176,45); use=FStar.ConstantTime.Integers.fsti(176,20-176,45)
                                   (or
                                    label_6
                                    (HasType
                                     (FStar.Integers.op_Plus
                                      (let ((@lb11 @x0))
                                       (ite
                                        (is-FStar.ConstantTime.Integers.Secret @lb11)
                                        (FStar.ConstantTime.Integers.Secret_@sw @lb11)
                                        (ite
                                         (is-FStar.ConstantTime.Integers.Public @lb11)
                                         (FStar.ConstantTime.Integers.Public_@sw @lb11)
                                         Tm_unit)))
                                      @x1
                                      @x2)
                                     (let ((@lb11 @x0))
                                      (ite
                                       (is-FStar.ConstantTime.Integers.Secret @lb11)
                                       (FStar.ConstantTime.Integers.secret_int
                                        uu___710
                                        (FStar.ConstantTime.Integers.Secret_@sl @lb11)
                                        (FStar.ConstantTime.Integers.Secret_@l @lb11)
                                        (FStar.ConstantTime.Integers.Secret_@sw @lb11))
                                       (ite
                                        (is-FStar.ConstantTime.Integers.Public @lb11)
                                        (FStar.Integers.int_t
                                         (FStar.ConstantTime.Integers.Public_@sw @lb11))
                                        Tm_unit))))))
                                  :qid @query.10)))
                               :qid @query.9))))
                           :qid @query.8)))
                        :qid @query.7))))
                    :qid @query.6)))
                 :qid @query.5))))
             :qid @query.4))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
            (not
             ;; def=FStar.ConstantTime.Integers.fsti(173,12-173,13); use=FStar.ConstantTime.Integers.fsti(175,12-175,13)
             (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___710 @x0)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (FStar.IFC.sl uu___710))
               ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 (FStar.IFC.lattice_element uu___710 @x4))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 FStar.ConstantTime.Integers.sw)
                      ;; def=FStar.ConstantTime.Integers.fsti(173,12-177,18); use=FStar.ConstantTime.Integers.fsti(175,12-177,18)
                      (= @x0 (FStar.ConstantTime.Integers.Secret uu___710 @x4 @x5 @x6)))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                     (and
                      ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(173,25-173,26)
                      (or
                       label_7
                       ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                       (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___710 @x0)))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 (FStar.ConstantTime.Integers.qual uu___710))
                          ;; def=FStar.ConstantTime.Integers.fsti(120,4-173,13); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                          (= @x0 @x7))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 (FStar.IFC.sl uu___710))
                             ;; def=FStar.ConstantTime.Integers.fsti(94,15-137,67); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                             (=
                              (FStar.ConstantTime.Integers.__proj__Secret__item__sl uu___710 @x0)
                              @x8))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                            (and
                             ;; def=FStar.ConstantTime.Integers.fsti(137,23-137,32); use=FStar.ConstantTime.Integers.fsti(173,25-173,26)
                             (or
                              label_8
                              ;; def=FStar.ConstantTime.Integers.fsti(137,23-137,32); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                              (BoxBool_proj_0
                               (FStar.ConstantTime.Integers.uu___is_Secret uu___710 @x0)))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 (FStar.ConstantTime.Integers.qual uu___710))
                                 ;; def=FStar.ConstantTime.Integers.fsti(137,16-173,13); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                 (= @x0 @x9))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x10
                                     (FStar.IFC.lattice_element
                                      uu___710
                                      (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                       uu___710
                                       @x0)))
                                    ;; def=FStar.ConstantTime.Integers.fsti(95,15-159,29); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                    (=
                                     (let ((@lb11 @x0))
                                      (ite
                                       (is-FStar.ConstantTime.Integers.Secret @lb11)
                                       (FStar.ConstantTime.Integers.Secret_@l @lb11)
                                       Tm_unit))
                                     @x10))
                                   ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                   (and
                                    ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(177,22-177,31)
                                    (or
                                     label_9
                                     ;; def=FStar.ConstantTime.Integers.fsti(32,24-32,50); use=FStar.ConstantTime.Integers.fsti(177,22-177,31)
                                     (not
                                      (=
                                       (FStar.Integers.width_of_sw
                                        (let ((@lb11 @x0))
                                         (ite
                                          (is-FStar.ConstantTime.Integers.Secret @lb11)
                                          (FStar.ConstantTime.Integers.Secret_@sw @lb11)
                                          (ite
                                           (is-FStar.ConstantTime.Integers.Public @lb11)
                                           (FStar.ConstantTime.Integers.Public_@sw @lb11)
                                           Tm_unit))))
                                       FStar.Integers.Winfinite@tok)))
                                    ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(177,22-177,31)
                                    (or
                                     label_10
                                     ;; def=FStar.ConstantTime.Integers.fsti(33,9-33,30); use=FStar.ConstantTime.Integers.fsti(177,22-177,31)
                                     (not
                                      (=
                                       (FStar.Integers.width_of_sw
                                        (let ((@lb11 @x0))
                                         (ite
                                          (is-FStar.ConstantTime.Integers.Secret @lb11)
                                          (FStar.ConstantTime.Integers.Secret_@sw @lb11)
                                          (ite
                                           (is-FStar.ConstantTime.Integers.Public @lb11)
                                           (FStar.ConstantTime.Integers.Public_@sw @lb11)
                                           Tm_unit))))
                                       FStar.Integers.W128@tok)))
                                    ;; def=Prims.fst(322,2-322,58); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (and
                                        (HasType @x11 FStar.ConstantTime.Integers.sw)
                                        ;; def=Prims.fst(322,26-322,41); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                        (=
                                         @x11
                                         (let ((@lb12 @x0))
                                          (ite
                                           (is-FStar.ConstantTime.Integers.Secret @lb12)
                                           (FStar.ConstantTime.Integers.Secret_@sw @lb12)
                                           (ite
                                            (is-FStar.ConstantTime.Integers.Public @lb12)
                                            (FStar.ConstantTime.Integers.Public_@sw @lb12)
                                            Tm_unit)))))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                       (and
                                        ;; def=FStar.ConstantTime.Integers.fsti(158,23-158,32); use=FStar.ConstantTime.Integers.fsti(173,25-173,26)
                                        (or
                                         label_11
                                         ;; def=FStar.ConstantTime.Integers.fsti(158,23-158,32); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                         (BoxBool_proj_0
                                          (FStar.ConstantTime.Integers.uu___is_Secret uu___710 @x0)))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                        (forall ((@x12 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x12
                                             (FStar.ConstantTime.Integers.qual uu___710))
                                            ;; def=FStar.ConstantTime.Integers.fsti(158,16-173,13); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                            (= @x0 @x12))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                           (forall ((@x13 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x13
                                                (FStar.ConstantTime.Integers.secret_int
                                                 uu___710
                                                 (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                                  uu___710
                                                  @x0)
                                                 (let ((@lb14 @x0))
                                                  (ite
                                                   (is-FStar.ConstantTime.Integers.Secret @lb14)
                                                   (FStar.ConstantTime.Integers.Secret_@l @lb14)
                                                   Tm_unit))
                                                 (let ((@lb14 @x0))
                                                  (ite
                                                   (is-FStar.ConstantTime.Integers.Secret @lb14)
                                                   (FStar.ConstantTime.Integers.Secret_@sw @lb14)
                                                   (ite
                                                    (is-FStar.ConstantTime.Integers.Public @lb14)
                                                    (FStar.ConstantTime.Integers.Public_@sw @lb14)
                                                    Tm_unit)))))
                                               ;; def=FStar.ConstantTime.Integers.fsti(97,14-177,33); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                               (= @x1 @x13))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                              (and
                                               ;; def=FStar.ConstantTime.Integers.fsti(158,23-158,32); use=FStar.ConstantTime.Integers.fsti(173,33-173,34)
                                               (or
                                                label_12
                                                ;; def=FStar.ConstantTime.Integers.fsti(158,23-158,32); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                                (BoxBool_proj_0
                                                 (FStar.ConstantTime.Integers.uu___is_Secret
                                                  uu___710
                                                  @x0)))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                               (forall ((@x14 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x14
                                                    (FStar.ConstantTime.Integers.qual uu___710))
                                                   ;; def=FStar.ConstantTime.Integers.fsti(158,16-173,13); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                                   (= @x0 @x14))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                                  (forall ((@x15 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x15
                                                       (FStar.ConstantTime.Integers.secret_int
                                                        uu___710
                                                        (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                                         uu___710
                                                         @x0)
                                                        (let ((@lb16 @x0))
                                                         (ite
                                                          (is-FStar.ConstantTime.Integers.Secret
                                                           @lb16)
                                                          (FStar.ConstantTime.Integers.Secret_@l
                                                           @lb16)
                                                          Tm_unit))
                                                        (let ((@lb16 @x0))
                                                         (ite
                                                          (is-FStar.ConstantTime.Integers.Secret
                                                           @lb16)
                                                          (FStar.ConstantTime.Integers.Secret_@sw
                                                           @lb16)
                                                          (ite
                                                           (is-FStar.ConstantTime.Integers.Public
                                                            @lb16)
                                                           (FStar.ConstantTime.Integers.Public_@sw
                                                            @lb16)
                                                           Tm_unit)))))
                                                      ;; def=FStar.ConstantTime.Integers.fsti(98,13-177,56); use=FStar.ConstantTime.Integers.fsti(177,35-177,56)
                                                      (= @x2 @x15))
                                                     ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                                     (and
                                                      ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(177,45-177,56)
                                                      (or
                                                       label_13
                                                       ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(177,45-177,56)
                                                       (Valid
                                                        ;; def=FStar.Integers.fst(86,30-86,51); use=FStar.ConstantTime.Integers.fsti(177,45-177,56)
                                                        (FStar.Integers.within_bounds_
                                                         (let ((@lb16 @x0))
                                                          (ite
                                                           (is-FStar.ConstantTime.Integers.Secret
                                                            @lb16)
                                                           (FStar.ConstantTime.Integers.Secret_@sw
                                                            @lb16)
                                                           (ite
                                                            (is-FStar.ConstantTime.Integers.Public
                                                             @lb16)
                                                            (FStar.ConstantTime.Integers.Public_@sw
                                                             @lb16)
                                                            Tm_unit)))
                                                         (Prims.op_Addition
                                                          (FStar.Integers.v
                                                           (let ((@lb16 @x0))
                                                            (ite
                                                             (is-FStar.ConstantTime.Integers.Secret
                                                              @lb16)
                                                             (FStar.ConstantTime.Integers.Secret_@sw
                                                              @lb16)
                                                             (ite
                                                              (is-FStar.ConstantTime.Integers.Public
                                                               @lb16)
                                                              (FStar.ConstantTime.Integers.Public_@sw
                                                               @lb16)
                                                              Tm_unit)))
                                                           (FStar.ConstantTime.Integers.m
                                                            uu___710
                                                            (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                                             uu___710
                                                             @x0)
                                                            (let ((@lb16 @x0))
                                                             (ite
                                                              (is-FStar.ConstantTime.Integers.Secret
                                                               @lb16)
                                                              (FStar.ConstantTime.Integers.Secret_@l
                                                               @lb16)
                                                              Tm_unit))
                                                            (let ((@lb16 @x0))
                                                             (ite
                                                              (is-FStar.ConstantTime.Integers.Secret
                                                               @lb16)
                                                              (FStar.ConstantTime.Integers.Secret_@sw
                                                               @lb16)
                                                              (ite
                                                               (is-FStar.ConstantTime.Integers.Public
                                                                @lb16)
                                                               (FStar.ConstantTime.Integers.Public_@sw
                                                                @lb16)
                                                               Tm_unit)))
                                                            @x1))
                                                          (FStar.Integers.v
                                                           (let ((@lb16 @x0))
                                                            (ite
                                                             (is-FStar.ConstantTime.Integers.Secret
                                                              @lb16)
                                                             (FStar.ConstantTime.Integers.Secret_@sw
                                                              @lb16)
                                                             (ite
                                                              (is-FStar.ConstantTime.Integers.Public
                                                               @lb16)
                                                              (FStar.ConstantTime.Integers.Public_@sw
                                                               @lb16)
                                                              Tm_unit)))
                                                           (FStar.ConstantTime.Integers.m
                                                            uu___710
                                                            (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                                             uu___710
                                                             @x0)
                                                            (let ((@lb16 @x0))
                                                             (ite
                                                              (is-FStar.ConstantTime.Integers.Secret
                                                               @lb16)
                                                              (FStar.ConstantTime.Integers.Secret_@l
                                                               @lb16)
                                                              Tm_unit))
                                                            (let ((@lb16 @x0))
                                                             (ite
                                                              (is-FStar.ConstantTime.Integers.Secret
                                                               @lb16)
                                                              (FStar.ConstantTime.Integers.Secret_@sw
                                                               @lb16)
                                                              (ite
                                                               (is-FStar.ConstantTime.Integers.Public
                                                                @lb16)
                                                               (FStar.ConstantTime.Integers.Public_@sw
                                                                @lb16)
                                                               Tm_unit)))
                                                            @x2))))))
                                                      ;; def=Prims.fst(322,2-322,58); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                                      (forall ((@x16 Term))
                                                       (! (implies
                                                         (and
                                                          (HasType
                                                           @x16
                                                           (Tm_refine_9ba6d842266e78f23660ec3f11fd55c3
                                                            uu___710
                                                            @x0
                                                            @x1))
                                                          ;; def=Prims.fst(322,26-322,41); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                                          (= @x16 @x2)
                                                          ;; def=FStar.ConstantTime.Integers.fsti(98,14-177,56); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                                          (= @x2 @x16))
                                                         ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                                         (forall ((@x17 Term))
                                                          (! (implies
                                                            (and
                                                             (HasType
                                                              @x17
                                                              (Tm_refine_9c3a2276f67d3193c30823647582012f
                                                               uu___710
                                                               @x0
                                                               @x1
                                                               @x2))
                                                             ;; def=FStar.ConstantTime.Integers.fsti(174,10-177,56); use=FStar.ConstantTime.Integers.fsti(175,6-177,56)
                                                             (=
                                                              (FStar.ConstantTime.Integers.addition
                                                               uu___710
                                                               (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                                                uu___710
                                                                @x0)
                                                               (let ((@lb18 @x0))
                                                                (ite
                                                                 (is-FStar.ConstantTime.Integers.Secret
                                                                  @lb18)
                                                                 (FStar.ConstantTime.Integers.Secret_@l
                                                                  @lb18)
                                                                 Tm_unit))
                                                               (let ((@lb18 @x0))
                                                                (ite
                                                                 (is-FStar.ConstantTime.Integers.Secret
                                                                  @lb18)
                                                                 (FStar.ConstantTime.Integers.Secret_@sw
                                                                  @lb18)
                                                                 (ite
                                                                  (is-FStar.ConstantTime.Integers.Public
                                                                   @lb18)
                                                                  (FStar.ConstantTime.Integers.Public_@sw
                                                                   @lb18)
                                                                  Tm_unit)))
                                                               @x1
                                                               @x2)
                                                              @x17))
                                                            ;; def=FStar.ConstantTime.Integers.fsti(177,22-177,56); use=FStar.ConstantTime.Integers.fsti(177,22-177,56)
                                                            (or
                                                             label_14
                                                             (HasType
                                                              (FStar.ConstantTime.Integers.addition
                                                               uu___710
                                                               (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                                                uu___710
                                                                @x0)
                                                               (let ((@lb18 @x0))
                                                                (ite
                                                                 (is-FStar.ConstantTime.Integers.Secret
                                                                  @lb18)
                                                                 (FStar.ConstantTime.Integers.Secret_@l
                                                                  @lb18)
                                                                 Tm_unit))
                                                               (let ((@lb18 @x0))
                                                                (ite
                                                                 (is-FStar.ConstantTime.Integers.Secret
                                                                  @lb18)
                                                                 (FStar.ConstantTime.Integers.Secret_@sw
                                                                  @lb18)
                                                                 (ite
                                                                  (is-FStar.ConstantTime.Integers.Public
                                                                   @lb18)
                                                                  (FStar.ConstantTime.Integers.Public_@sw
                                                                   @lb18)
                                                                  Tm_unit)))
                                                               @x1
                                                               @x2)
                                                              (let ((@lb18 @x0))
                                                               (ite
                                                                (is-FStar.ConstantTime.Integers.Secret
                                                                 @lb18)
                                                                (FStar.ConstantTime.Integers.secret_int
                                                                 uu___710
                                                                 (FStar.ConstantTime.Integers.Secret_@sl
                                                                  @lb18)
                                                                 (FStar.ConstantTime.Integers.Secret_@l
                                                                  @lb18)
                                                                 (FStar.ConstantTime.Integers.Secret_@sw
                                                                  @lb18))
                                                                (ite
                                                                 (is-FStar.ConstantTime.Integers.Public
                                                                  @lb18)
                                                                 (FStar.Integers.int_t
                                                                  (FStar.ConstantTime.Integers.Public_@sw
                                                                   @lb18))
                                                                 Tm_unit))))))
                                                           :qid @query.24)))
                                                        :qid @query.23))))
                                                    :qid @query.22)))
                                                 :qid @query.21))))
                                             :qid @query.20)))
                                          :qid @query.19))))
                                      :qid @query.18))))
                                  :qid @query.17)))
                               :qid @query.16))))
                           :qid @query.15)))
                        :qid @query.14))))
                    :qid @query.13)))
                 :qid @query.12)))
              :qid @query.11)))))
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

; QUERY ID: (FStar.ConstantTime.Integers.op_Plus, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(declare-fun FStar.ConstantTime.Integers.addition_mod (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_2a0ca6dabc593086647a11e771108331 (Universe Term Term Term Term Term) Term)
(declare-fun Tm_abs_8c9347fe812cba85779d4d47714ff197 (Universe Term Term Term Term Term) Term)
(declare-fun Tm_refine_afcd8faae553e79d8470c62fb6399dd3 (Universe Term Term Term Term Term) Term)
; Equation for FStar.ConstantTime.Integers.addition_mod
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition_mod; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(76,4-76,16); use=FStar.ConstantTime.Integers.fst(76,4-76,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (=
     (FStar.ConstantTime.Integers.addition_mod @u0 @x1 @x2 @x3 @x4 @x5)
     (FStar.IFC.join
      @u0
      U_zero
      @x1
      @x2
      (FStar.Ghost.hide
       @u0
       (FStar.IFC.__proj__SemiLattice__item__carrier
        @u0
        (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
       (ApplyTT
        (ApplyTT
         (ApplyTT
          (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0)
          (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
         (FStar.Ghost.reveal
          @u0
          (FStar.IFC.__proj__SemiLattice__item__carrier
           @u0
           (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
          @x2))
        (FStar.Ghost.reveal
         @u0
         (FStar.IFC.__proj__SemiLattice__item__carrier
          @u0
          (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
         @x2)))
      (FStar.Integers.int_t @x3)
      (FStar.IFC.map
       U_zero
       U_zero
       @u0
       (FStar.Integers.int_t @x3)
       (FStar.IFC.protected
        @u0
        U_zero
        @x1
        (FStar.Ghost.hide
         @u0
         (FStar.IFC.__proj__SemiLattice__item__carrier
          @u0
          (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
         (ApplyTT
          (ApplyTT
           (ApplyTT
            (FStar.IFC.__proj__SemiLattice__item__lub@tok @u0)
            (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
           (FStar.Ghost.reveal
            @u0
            (FStar.IFC.__proj__SemiLattice__item__carrier
             @u0
             (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
            @x2))
          (FStar.Ghost.reveal
           @u0
           (FStar.IFC.__proj__SemiLattice__item__carrier
            @u0
            (FStar.Ghost.reveal (U_succ @u0) (FStar.IFC.semilattice @u0) @x1))
           @x2)))
        (FStar.Integers.int_t @x3))
       @x1
       @x2
       @x4
       (Tm_abs_8c9347fe812cba85779d4d47714ff197 @u0 @x1 @x2 @x3 @x4 @x5))))
    :pattern ((FStar.ConstantTime.Integers.addition_mod @u0 @x1 @x2 @x3 @x4 @x5))
    :qid equation_FStar.ConstantTime.Integers.addition_mod))
  :named equation_FStar.ConstantTime.Integers.addition_mod))
; haseq for Tm_refine_afcd8faae553e79d8470c62fb6399dd3
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition_mod; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(109,10-109,52); use=FStar.ConstantTime.Integers.fst(76,4-76,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (Valid
      (Prims.hasEq U_zero (Tm_refine_afcd8faae553e79d8470c62fb6399dd3 @u0 @x1 @x2 @x3 @x4 @x5)))
     (Valid (Prims.hasEq U_zero (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3))))
    :pattern
     ((Valid
       (Prims.hasEq U_zero (Tm_refine_afcd8faae553e79d8470c62fb6399dd3 @u0 @x1 @x2 @x3 @x4 @x5))))
    :qid haseqTm_refine_afcd8faae553e79d8470c62fb6399dd3))
  :named haseqTm_refine_afcd8faae553e79d8470c62fb6399dd3))
; haseq for Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b
;;; Fact-ids: Name FStar.ConstantTime.Integers.__proj__Secret__item__sl; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 0)) (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b @u0)))
     (Valid (Prims.hasEq (U_succ (U_unif 0)) (FStar.ConstantTime.Integers.qual @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ (U_unif 0)) (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b @u0))))
    :qid haseqTm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b))
  :named haseqTm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b))
; interpretation_Tm_abs_2a0ca6dabc593086647a11e771108331
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition_mod; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(84,6-84,23); use=FStar.ConstantTime.Integers.fst(84,6-84,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_2a0ca6dabc593086647a11e771108331 @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (FStar.IFC.hide
      @u1
      U_zero
      @x2
      @x3
      (FStar.Integers.int_t @x4)
      (FStar.Integers.op_Plus_Percent @x4 @x6 @x0)))
    :pattern ((ApplyTT (Tm_abs_2a0ca6dabc593086647a11e771108331 @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_2a0ca6dabc593086647a11e771108331))
  :named interpretation_Tm_abs_2a0ca6dabc593086647a11e771108331))
; interpretation_Tm_abs_8c9347fe812cba85779d4d47714ff197
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition_mod; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(83,6-84,23); use=FStar.ConstantTime.Integers.fst(83,6-84,23)
  (forall ((@x0 Term) (@u1 Universe) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term))
   (! (=
     (ApplyTT (Tm_abs_8c9347fe812cba85779d4d47714ff197 @u1 @x2 @x3 @x4 @x5 @x6) @x0)
     (FStar.IFC.join
      @u1
      U_zero
      @x2
      @x3
      @x3
      (FStar.Integers.int_t @x4)
      (FStar.IFC.map
       U_zero
       U_zero
       @u1
       (FStar.Integers.int_t @x4)
       (FStar.IFC.protected @u1 U_zero @x2 @x3 (FStar.Integers.int_t @x4))
       @x2
       @x3
       @x6
       (Tm_abs_2a0ca6dabc593086647a11e771108331 @u1 @x2 @x3 @x4 @x6 @x0))))
    :pattern ((ApplyTT (Tm_abs_8c9347fe812cba85779d4d47714ff197 @u1 @x2 @x3 @x4 @x5 @x6) @x0))
    :qid interpretation_Tm_abs_8c9347fe812cba85779d4d47714ff197))
  :named interpretation_Tm_abs_8c9347fe812cba85779d4d47714ff197))
; refinement_interpretation
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition_mod; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(109,10-109,52); use=FStar.ConstantTime.Integers.fst(76,4-76,16)
  (forall
    ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term) (@x6 Term) (@x7 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_afcd8faae553e79d8470c62fb6399dd3 @u2 @x3 @x4 @x5 @x6 @x7))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ConstantTime.Integers.secret_int @u2 @x3 @x4 @x5))
      ;; def=FStar.ConstantTime.Integers.fsti(109,31-109,48); use=FStar.ConstantTime.Integers.fst(76,4-76,16)
      (=
       (FStar.ConstantTime.Integers.m @u2 @x3 @x4 @x5 @x1)
       (FStar.Integers.op_Plus_Percent
        @x5
        (FStar.ConstantTime.Integers.m @u2 @x3 @x4 @x5 @x6)
        (FStar.ConstantTime.Integers.m @u2 @x3 @x4 @x5 @x7)))))
    :pattern
     ((HasTypeFuel @u0 @x1 (Tm_refine_afcd8faae553e79d8470c62fb6399dd3 @u2 @x3 @x4 @x5 @x6 @x7)))
    :qid refinement_interpretation_Tm_refine_afcd8faae553e79d8470c62fb6399dd3))
  :named refinement_interpretation_Tm_refine_afcd8faae553e79d8470c62fb6399dd3))
; refinement kinding
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition_mod; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(109,10-109,52); use=FStar.ConstantTime.Integers.fst(76,4-76,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType (Tm_refine_afcd8faae553e79d8470c62fb6399dd3 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_afcd8faae553e79d8470c62fb6399dd3 @u0 @x1 @x2 @x3 @x4 @x5) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_afcd8faae553e79d8470c62fb6399dd3))
  :named refinement_kinding_Tm_refine_afcd8faae553e79d8470c62fb6399dd3))
; refinement kinding
;;; Fact-ids: Name FStar.ConstantTime.Integers.__proj__Secret__item__sl; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(120,4-120,10)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b @u0) (Tm_type (U_succ (U_unif 0))))
    :pattern
     ((HasType (Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b @u0) (Tm_type (U_succ (U_unif 0)))))
    :qid refinement_kinding_Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b))
  :named refinement_kinding_Tm_refine_ddc7ec5e94038c3a6be9095cc0d63e9b))
; free var typing
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition_mod; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(76,4-76,16); use=FStar.ConstantTime.Integers.fst(76,4-76,16)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (implies
     (and
      (HasType @x1 (FStar.IFC.sl @u0))
      (HasType @x2 (FStar.IFC.lattice_element @u0 @x1))
      (HasType @x3 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
      (HasType @x4 (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3))
      (HasType @x5 (FStar.ConstantTime.Integers.secret_int @u0 @x1 @x2 @x3)))
     (HasType
      (FStar.ConstantTime.Integers.addition_mod @u0 @x1 @x2 @x3 @x4 @x5)
      (Tm_refine_afcd8faae553e79d8470c62fb6399dd3 @u0 @x1 @x2 @x3 @x4 @x5)))
    :pattern ((FStar.ConstantTime.Integers.addition_mod @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_FStar.ConstantTime.Integers.addition_mod))
  :named typing_FStar.ConstantTime.Integers.addition_mod))
; typing_Tm_abs_2a0ca6dabc593086647a11e771108331
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition_mod; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(84,6-84,23); use=FStar.ConstantTime.Integers.fst(84,6-84,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_2a0ca6dabc593086647a11e771108331 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_dd89c8d855aa8396177e1dd4b922c3e7 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_2a0ca6dabc593086647a11e771108331 @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_2a0ca6dabc593086647a11e771108331))
  :named typing_Tm_abs_2a0ca6dabc593086647a11e771108331))
; typing_Tm_abs_8c9347fe812cba85779d4d47714ff197
;;; Fact-ids: Name FStar.ConstantTime.Integers.addition_mod; Namespace FStar.ConstantTime.Integers
(assert
 (! ;; def=FStar.ConstantTime.Integers.fst(83,6-84,23); use=FStar.ConstantTime.Integers.fst(83,6-84,23)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (HasType
     (Tm_abs_8c9347fe812cba85779d4d47714ff197 @u0 @x1 @x2 @x3 @x4 @x5)
     (Tm_arrow_7796a682af6cad72dd1fb5cc4cd161c2 @u0 @x1 @x2 @x3 @x4))
    :pattern ((Tm_abs_8c9347fe812cba85779d4d47714ff197 @u0 @x1 @x2 @x3 @x4 @x5))
    :qid typing_Tm_abs_8c9347fe812cba85779d4d47714ff197))
  :named typing_Tm_abs_8c9347fe812cba85779d4d47714ff197))
(push) ;; push{1
; universe local constant
(declare-fun uu___534 () Universe)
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
(declare-fun Tm_refine_e8548b995a5e4b2004cd95147c2f725f (Universe) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(184,11-184,85); use=FStar.ConstantTime.Integers.fsti(184,11-184,85)
  (forall ((@u0 Universe))
   (! (HasType (Tm_refine_e8548b995a5e4b2004cd95147c2f725f @u0) (Tm_type (U_succ (U_unif 402))))
    :pattern
     ((HasType (Tm_refine_e8548b995a5e4b2004cd95147c2f725f @u0) (Tm_type (U_succ (U_unif 402)))))
    :qid refinement_kinding_Tm_refine_e8548b995a5e4b2004cd95147c2f725f))
  :named refinement_kinding_Tm_refine_e8548b995a5e4b2004cd95147c2f725f))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(184,11-184,85); use=FStar.ConstantTime.Integers.fsti(184,11-184,85)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_e8548b995a5e4b2004cd95147c2f725f @u2))
     (and
      (HasTypeFuel @u0 @x1 (FStar.ConstantTime.Integers.qual @u2))
      ;; def=FStar.ConstantTime.Integers.fsti(184,26-184,47); use=FStar.ConstantTime.Integers.fsti(184,26-184,47)
      (BoxBool_proj_0
       (FStar.Integers.uu___is_Unsigned
        (let ((@lb3 @x1))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb3)
          (FStar.ConstantTime.Integers.Secret_@sw @lb3)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb3)
           (FStar.ConstantTime.Integers.Public_@sw @lb3)
           Tm_unit)))))
      ;; def=FStar.ConstantTime.Integers.fsti(184,51-184,82); use=FStar.ConstantTime.Integers.fsti(184,51-184,82)
      (not
       (=
        (let
          ((@lb3
            (let ((@lb3 @x1))
             (ite
              (is-FStar.ConstantTime.Integers.Secret @lb3)
              (FStar.ConstantTime.Integers.Secret_@sw @lb3)
              (ite
               (is-FStar.ConstantTime.Integers.Public @lb3)
               (FStar.ConstantTime.Integers.Public_@sw @lb3)
               Tm_unit)))))
         (ite
          (is-FStar.Integers.Signed @lb3)
          (FStar.Integers.Signed_@_0 @lb3)
          (ite (is-FStar.Integers.Unsigned @lb3) (FStar.Integers.Unsigned_@_0 @lb3) Tm_unit)))
        FStar.Integers.W128@tok))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_e8548b995a5e4b2004cd95147c2f725f @u2)))
    :qid refinement_interpretation_Tm_refine_e8548b995a5e4b2004cd95147c2f725f))
  :named refinement_interpretation_Tm_refine_e8548b995a5e4b2004cd95147c2f725f))
; haseq for Tm_refine_e8548b995a5e4b2004cd95147c2f725f
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(184,11-184,85); use=FStar.ConstantTime.Integers.fsti(184,11-184,85)
  (forall ((@u0 Universe))
   (! (iff
     (Valid (Prims.hasEq (U_succ (U_unif 402)) (Tm_refine_e8548b995a5e4b2004cd95147c2f725f @u0)))
     (Valid (Prims.hasEq (U_succ (U_unif 402)) (FStar.ConstantTime.Integers.qual @u0))))
    :pattern
     ((Valid (Prims.hasEq (U_succ (U_unif 402)) (Tm_refine_e8548b995a5e4b2004cd95147c2f725f @u0))))
    :qid haseqTm_refine_e8548b995a5e4b2004cd95147c2f725f))
  :named haseqTm_refine_e8548b995a5e4b2004cd95147c2f725f))








(declare-fun Tm_refine_82c35c6b5e59b873350a81a1c2063be3 (Universe Term Term Term) Term)
; refinement kinding
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(109,10-109,52); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (HasType (Tm_refine_82c35c6b5e59b873350a81a1c2063be3 @u0 @x1 @x2 @x3) (Tm_type U_zero))
    :pattern
     ((HasType (Tm_refine_82c35c6b5e59b873350a81a1c2063be3 @u0 @x1 @x2 @x3) (Tm_type U_zero)))
    :qid refinement_kinding_Tm_refine_82c35c6b5e59b873350a81a1c2063be3))
  :named refinement_kinding_Tm_refine_82c35c6b5e59b873350a81a1c2063be3))
; refinement_interpretation
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(109,10-109,52); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
  (forall ((@u0 Fuel) (@x1 Term) (@u2 Universe) (@x3 Term) (@x4 Term) (@x5 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 (Tm_refine_82c35c6b5e59b873350a81a1c2063be3 @u2 @x3 @x4 @x5))
     (and
      (HasTypeFuel
       @u0
       @x1
       (FStar.ConstantTime.Integers.secret_int
        @u2
        (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
        (let ((@lb6 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb6)
          (FStar.ConstantTime.Integers.Secret_@l @lb6)
          Tm_unit))
        (let ((@lb6 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb6)
          (FStar.ConstantTime.Integers.Secret_@sw @lb6)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb6)
           (FStar.ConstantTime.Integers.Public_@sw @lb6)
           Tm_unit)))))
      ;; def=FStar.ConstantTime.Integers.fsti(109,31-109,48); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
      (=
       (FStar.ConstantTime.Integers.m
        @u2
        (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
        (let ((@lb6 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb6)
          (FStar.ConstantTime.Integers.Secret_@l @lb6)
          Tm_unit))
        (let ((@lb6 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb6)
          (FStar.ConstantTime.Integers.Secret_@sw @lb6)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb6)
           (FStar.ConstantTime.Integers.Public_@sw @lb6)
           Tm_unit)))
        @x1)
       (FStar.Integers.op_Plus_Percent
        (let ((@lb6 @x3))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb6)
          (FStar.ConstantTime.Integers.Secret_@sw @lb6)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb6)
           (FStar.ConstantTime.Integers.Public_@sw @lb6)
           Tm_unit)))
        (FStar.ConstantTime.Integers.m
         @u2
         (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
         (let ((@lb6 @x3))
          (ite
           (is-FStar.ConstantTime.Integers.Secret @lb6)
           (FStar.ConstantTime.Integers.Secret_@l @lb6)
           Tm_unit))
         (let ((@lb6 @x3))
          (ite
           (is-FStar.ConstantTime.Integers.Secret @lb6)
           (FStar.ConstantTime.Integers.Secret_@sw @lb6)
           (ite
            (is-FStar.ConstantTime.Integers.Public @lb6)
            (FStar.ConstantTime.Integers.Public_@sw @lb6)
            Tm_unit)))
         @x4)
        (FStar.ConstantTime.Integers.m
         @u2
         (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u2 @x3)
         (let ((@lb6 @x3))
          (ite
           (is-FStar.ConstantTime.Integers.Secret @lb6)
           (FStar.ConstantTime.Integers.Secret_@l @lb6)
           Tm_unit))
         (let ((@lb6 @x3))
          (ite
           (is-FStar.ConstantTime.Integers.Secret @lb6)
           (FStar.ConstantTime.Integers.Secret_@sw @lb6)
           (ite
            (is-FStar.ConstantTime.Integers.Public @lb6)
            (FStar.ConstantTime.Integers.Public_@sw @lb6)
            Tm_unit)))
         @x5)))))
    :pattern ((HasTypeFuel @u0 @x1 (Tm_refine_82c35c6b5e59b873350a81a1c2063be3 @u2 @x3 @x4 @x5)))
    :qid refinement_interpretation_Tm_refine_82c35c6b5e59b873350a81a1c2063be3))
  :named refinement_interpretation_Tm_refine_82c35c6b5e59b873350a81a1c2063be3))
; haseq for Tm_refine_82c35c6b5e59b873350a81a1c2063be3
;;; Fact-ids: 
(assert
 (! ;; def=FStar.ConstantTime.Integers.fsti(109,10-109,52); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
  (forall ((@u0 Universe) (@x1 Term) (@x2 Term) (@x3 Term))
   (! (iff
     (Valid (Prims.hasEq U_zero (Tm_refine_82c35c6b5e59b873350a81a1c2063be3 @u0 @x1 @x2 @x3)))
     (Valid
      (Prims.hasEq
       U_zero
       (FStar.ConstantTime.Integers.secret_int
        @u0
        (FStar.ConstantTime.Integers.__proj__Secret__item__sl @u0 @x1)
        (let ((@lb4 @x1))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb4)
          (FStar.ConstantTime.Integers.Secret_@l @lb4)
          Tm_unit))
        (let ((@lb4 @x1))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb4)
          (FStar.ConstantTime.Integers.Secret_@sw @lb4)
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb4)
           (FStar.ConstantTime.Integers.Public_@sw @lb4)
           Tm_unit)))))))
    :pattern
     ((Valid (Prims.hasEq U_zero (Tm_refine_82c35c6b5e59b873350a81a1c2063be3 @u0 @x1 @x2 @x3))))
    :qid haseqTm_refine_82c35c6b5e59b873350a81a1c2063be3))
  :named haseqTm_refine_82c35c6b5e59b873350a81a1c2063be3))
; Encoding query formula : forall (q:
;   FStar.ConstantTime.Integers.qual
;     { Unsigned? (match q with
;           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;           | FStar.ConstantTime.Integers.Public sw -> sw) /\
;       (match
;           match q with
;           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;           | FStar.ConstantTime.Integers.Public sw -> sw
;         with
;         | FStar.Integers.Signed w -> w
;         | FStar.Integers.Unsigned w -> w) <>
;       FStar.Integers.W128 })
;   (x:
;   ((match q with
;       | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;       | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)
;     <:
;     Type0))
;   (y:
;   ((match q with
;       | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;       | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)
;     <:
;     Type0)).
;   (* - Could not prove post-condition *)
;   (forall (_:
;       (match q with
;         | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;         | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)).
;       Prims.has_type _
;         (match q with
;           | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;           | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)) /\
;   (forall (k:
;       Prims.pure_post (match q with
;           | FStar.ConstantTime.Integers.Secret #_ l s -> FStar.ConstantTime.Integers.secret_int l s
;           | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)).
;       (forall (x:
;           (match q with
;             | FStar.ConstantTime.Integers.Secret #_ l s ->
;               FStar.ConstantTime.Integers.secret_int l s
;             | FStar.ConstantTime.Integers.Public s -> FStar.Integers.int_t s)).
;           {:pattern Prims.guard_free (k x)}
;           k x) ==>
;       (~(Public? q) /\ ~(Secret? q) ==> Prims.l_False) /\
;       (forall (b: FStar.Integers.signed_width).
;           q == FStar.ConstantTime.Integers.Public b ==>
;           Unsigned? (match q with
;               | FStar.ConstantTime.Integers.Secret _ sw -> sw
;               | FStar.ConstantTime.Integers.Public sw -> sw) /\
;           (forall (return_val: sw: FStar.Integers.signed_width{Unsigned? sw}).
;               return_val ==
;               (match q with
;                 | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                 | FStar.ConstantTime.Integers.Public sw -> sw) ==>
;               (Unsigned? (match q with
;                     | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                     | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                 (match
;                     match q with
;                     | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                     | FStar.ConstantTime.Integers.Public sw -> sw
;                   with
;                   | FStar.Integers.Signed w -> w
;                   | FStar.Integers.Unsigned w -> w) <>
;                 FStar.Integers.W128 ==>
;                 Public? q) /\
;               (forall (any_result:
;                   q:
;                   FStar.ConstantTime.Integers.qual
;                     { Unsigned? (match q with
;                           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                           | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                       (match
;                           match q with
;                           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                           | FStar.ConstantTime.Integers.Public sw -> sw
;                         with
;                         | FStar.Integers.Signed w -> w
;                         | FStar.Integers.Unsigned w -> w) <>
;                       FStar.Integers.W128 }).
;                   q == any_result ==>
;                   (forall (any_result:
;                       FStar.Integers.int_t (match q with
;                           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                           | FStar.ConstantTime.Integers.Public sw -> sw)).
;                       x == any_result ==>
;                       (Unsigned? (match q with
;                             | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                             | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                         (match
;                             match q with
;                             | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                             | FStar.ConstantTime.Integers.Public sw -> sw
;                           with
;                           | FStar.Integers.Signed w -> w
;                           | FStar.Integers.Unsigned w -> w) <>
;                         FStar.Integers.W128 ==>
;                         Public? q) /\
;                       (forall (any_result:
;                           q:
;                           FStar.ConstantTime.Integers.qual
;                             { Unsigned? (match q with
;                                   | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                   | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                               (match
;                                   match q with
;                                   | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                   | FStar.ConstantTime.Integers.Public sw -> sw
;                                 with
;                                 | FStar.Integers.Signed w -> w
;                                 | FStar.Integers.Unsigned w -> w) <>
;                               FStar.Integers.W128 }).
;                           q == any_result ==>
;                           (forall (any_result:
;                               FStar.Integers.int_t (match q with
;                                   | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                   | FStar.ConstantTime.Integers.Public sw -> sw)).
;                               y == any_result ==>
;                               (forall (any_result:
;                                   FStar.Integers.int_t (match q with
;                                       | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                       | FStar.ConstantTime.Integers.Public sw -> sw)).
;                                   x +% y == any_result ==>
;                                   Prims.has_type (x +% y)
;                                     (match q with
;                                       | FStar.ConstantTime.Integers.Secret #_ l s ->
;                                         FStar.ConstantTime.Integers.secret_int l s
;                                       | FStar.ConstantTime.Integers.Public s ->
;                                         FStar.Integers.int_t s)))))))) /\
;       (~(Public? q) ==>
;         (forall (b: FStar.IFC.sl)
;             (b: FStar.IFC.lattice_element b)
;             (b: FStar.ConstantTime.Integers.sw).
;             q == FStar.ConstantTime.Integers.Secret b b ==>
;             (Unsigned? (match q with
;                   | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                   | FStar.ConstantTime.Integers.Public sw -> sw) /\
;               (match
;                   match q with
;                   | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                   | FStar.ConstantTime.Integers.Public sw -> sw
;                 with
;                 | FStar.Integers.Signed w -> w
;                 | FStar.Integers.Unsigned w -> w) <>
;               FStar.Integers.W128 ==>
;               Secret? q) /\
;             (forall (any_result:
;                 q:
;                 FStar.ConstantTime.Integers.qual
;                   { Unsigned? (match q with
;                         | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                         | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                     (match
;                         match q with
;                         | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                         | FStar.ConstantTime.Integers.Public sw -> sw
;                       with
;                       | FStar.Integers.Signed w -> w
;                       | FStar.Integers.Unsigned w -> w) <>
;                     FStar.Integers.W128 }).
;                 q == any_result ==>
;                 (forall (any_result: FStar.IFC.sl).
;                     q.sl == any_result ==>
;                     (Unsigned? (match q with
;                           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                           | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                       (match
;                           match q with
;                           | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                           | FStar.ConstantTime.Integers.Public sw -> sw
;                         with
;                         | FStar.Integers.Signed w -> w
;                         | FStar.Integers.Unsigned w -> w) <>
;                       FStar.Integers.W128 ==>
;                       Secret? q) /\
;                     (forall (any_result:
;                         q:
;                         FStar.ConstantTime.Integers.qual
;                           { Unsigned? (match q with
;                                 | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                 | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                             (match
;                                 match q with
;                                 | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                 | FStar.ConstantTime.Integers.Public sw -> sw
;                               with
;                               | FStar.Integers.Signed w -> w
;                               | FStar.Integers.Unsigned w -> w) <>
;                             FStar.Integers.W128 }).
;                         q == any_result ==>
;                         (forall (any_result: FStar.IFC.lattice_element q.sl).
;                             (let FStar.ConstantTime.Integers.Secret l _ = q in
;                               l) ==
;                             any_result ==>
;                             Unsigned? (match q with
;                                 | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                 | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                             FStar.Integers.width_of_sw (match q with
;                                 | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                 | FStar.ConstantTime.Integers.Public sw -> sw) <>
;                             FStar.Integers.W128 /\
;                             (forall (return_val:
;                                 sw:
;                                 FStar.Integers.signed_width
;                                   { Unsigned? sw /\
;                                     FStar.Integers.width_of_sw sw <> FStar.Integers.W128 }).
;                                 return_val ==
;                                 (match q with
;                                   | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                   | FStar.ConstantTime.Integers.Public sw -> sw) ==>
;                                 (Unsigned? (match q with
;                                       | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                       | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                                   (match
;                                       match q with
;                                       | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                       | FStar.ConstantTime.Integers.Public sw -> sw
;                                     with
;                                     | FStar.Integers.Signed w -> w
;                                     | FStar.Integers.Unsigned w -> w) <>
;                                   FStar.Integers.W128 ==>
;                                   Secret? q) /\
;                                 (forall (any_result:
;                                     q:
;                                     FStar.ConstantTime.Integers.qual
;                                       { Unsigned? (match q with
;                                             | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                             | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                                         (match
;                                             match q with
;                                             | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                             | FStar.ConstantTime.Integers.Public sw -> sw
;                                           with
;                                           | FStar.Integers.Signed w -> w
;                                           | FStar.Integers.Unsigned w -> w) <>
;                                         FStar.Integers.W128 }).
;                                     q == any_result ==>
;                                     (forall (any_result:
;                                         FStar.ConstantTime.Integers.secret_int (let
;                                             FStar.ConstantTime.Integers.Secret l _ =
;                                               q
;                                             in
;                                             l)
;                                           (match q with
;                                             | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                             | FStar.ConstantTime.Integers.Public sw -> sw)).
;                                         x == any_result ==>
;                                         (Unsigned? (match q with
;                                               | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                               | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                                           (match
;                                               match q with
;                                               | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                               | FStar.ConstantTime.Integers.Public sw -> sw
;                                             with
;                                             | FStar.Integers.Signed w -> w
;                                             | FStar.Integers.Unsigned w -> w) <>
;                                           FStar.Integers.W128 ==>
;                                           Secret? q) /\
;                                         (forall (any_result:
;                                             q:
;                                             FStar.ConstantTime.Integers.qual
;                                               { Unsigned? (match q with
;                                                     | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                                     | FStar.ConstantTime.Integers.Public sw -> sw) /\
;                                                 (match
;                                                     match q with
;                                                     | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                                     | FStar.ConstantTime.Integers.Public sw -> sw
;                                                   with
;                                                   | FStar.Integers.Signed w -> w
;                                                   | FStar.Integers.Unsigned w -> w) <>
;                                                 FStar.Integers.W128 }).
;                                             q == any_result ==>
;                                             (forall (any_result:
;                                                 FStar.ConstantTime.Integers.secret_int (let
;                                                     FStar.ConstantTime.Integers.Secret l _ =
;                                                       q
;                                                     in
;                                                     l)
;                                                   (match q with
;                                                     | FStar.ConstantTime.Integers.Secret _ sw -> sw
;                                                     | FStar.ConstantTime.Integers.Public sw -> sw)).
;                                                 y == any_result ==>
;                                                 (forall (any_result:
;                                                     z:
;                                                     FStar.ConstantTime.Integers.secret_int (let
;                                                         FStar.ConstantTime.Integers.Secret l _ =
;                                                           q
;                                                         in
;                                                         l)
;                                                       (match q with
;                                                         | FStar.ConstantTime.Integers.Secret _ sw ->
;                                                           sw
;                                                         | FStar.ConstantTime.Integers.Public sw ->
;                                                           sw)
;                                                       { FStar.ConstantTime.Integers.m z ==
;                                                         FStar.ConstantTime.Integers.m x +%
;                                                         FStar.ConstantTime.Integers.m y }).
;                                                     FStar.ConstantTime.Integers.addition_mod x y ==
;                                                     any_result ==>
;                                                     Prims.has_type (FStar.ConstantTime.Integers.addition_mod
;                                                           x
;                                                           y)
;                                                       (match q with
;                                                         | FStar.ConstantTime.Integers.Secret #_ l s ->
;                                                           FStar.ConstantTime.Integers.secret_int l s
;                                                         | FStar.ConstantTime.Integers.Public s ->
;                                                           FStar.Integers.int_t s))))))))))))))
; Context: While encoding a query
; While typechecking the top-level declaration ‘let op_Plus_Percent’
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
       (HasType @x0 (Tm_refine_e8548b995a5e4b2004cd95147c2f725f uu___534))
       (HasType
        @x1
        (let ((@lb3 @x0))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb3)
          (FStar.ConstantTime.Integers.secret_int
           uu___534
           (FStar.ConstantTime.Integers.Secret_@sl @lb3)
           (FStar.ConstantTime.Integers.Secret_@l @lb3)
           (FStar.ConstantTime.Integers.Secret_@sw @lb3))
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb3)
           (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb3))
           Tm_unit))))
       (HasType
        @x2
        (let ((@lb3 @x0))
         (ite
          (is-FStar.ConstantTime.Integers.Secret @lb3)
          (FStar.ConstantTime.Integers.secret_int
           uu___534
           (FStar.ConstantTime.Integers.Secret_@sl @lb3)
           (FStar.ConstantTime.Integers.Secret_@l @lb3)
           (FStar.ConstantTime.Integers.Secret_@sw @lb3))
          (ite
           (is-FStar.ConstantTime.Integers.Public @lb3)
           (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb3))
           Tm_unit)))))
      ;; def=FStar.ConstantTime.Integers.fsti(188,6-190,60); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
      (and
       ;; def=FStar.ConstantTime.Integers.fsti(188,6-190,60); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
       (forall ((@x3 Term))
        (! (implies
          (HasType
           @x3
           (let ((@lb4 @x0))
            (ite
             (is-FStar.ConstantTime.Integers.Secret @lb4)
             (FStar.ConstantTime.Integers.secret_int
              uu___534
              (FStar.ConstantTime.Integers.Secret_@sl @lb4)
              (FStar.ConstantTime.Integers.Secret_@l @lb4)
              (FStar.ConstantTime.Integers.Secret_@sw @lb4))
             (ite
              (is-FStar.ConstantTime.Integers.Public @lb4)
              (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb4))
              Tm_unit))))
          ;; def=FStar.ConstantTime.Integers.fsti(188,6-190,60); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
          (or
           label_1
           (HasType
            @x3
            (let ((@lb4 @x0))
             (ite
              (is-FStar.ConstantTime.Integers.Secret @lb4)
              (FStar.ConstantTime.Integers.secret_int
               uu___534
               (FStar.ConstantTime.Integers.Secret_@sl @lb4)
               (FStar.ConstantTime.Integers.Secret_@l @lb4)
               (FStar.ConstantTime.Integers.Secret_@sw @lb4))
              (ite
               (is-FStar.ConstantTime.Integers.Public @lb4)
               (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb4))
               Tm_unit))))))
         :qid @query.1))
       (forall ((@x3 Term))
        (! (implies
          (and
           (HasType
            @x3
            (Prims.pure_post
             U_zero
             (let ((@lb4 @x0))
              (ite
               (is-FStar.ConstantTime.Integers.Secret @lb4)
               (FStar.ConstantTime.Integers.secret_int
                uu___534
                (FStar.ConstantTime.Integers.Secret_@sl @lb4)
                (FStar.ConstantTime.Integers.Secret_@l @lb4)
                (FStar.ConstantTime.Integers.Secret_@sw @lb4))
               (ite
                (is-FStar.ConstantTime.Integers.Public @lb4)
                (FStar.Integers.int_t (FStar.ConstantTime.Integers.Public_@sw @lb4))
                Tm_unit)))))
           ;; def=Prims.fst(368,29-368,90); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
           (forall ((@x4 Term))
            (! ;; def=Prims.fst(368,86-368,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
             (Valid
              ;; def=Prims.fst(368,86-368,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
              (ApplyTT @x3 @x4))
             :pattern ((ApplyTT @x3 @x4))
             :qid @query.3)))
          ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
          (and
           (implies
            ;; def=FStar.ConstantTime.Integers.fsti(184,13-184,14); use=FStar.ConstantTime.Integers.fsti(188,12-188,13)
            (and
             ;; def=FStar.ConstantTime.Integers.fsti(184,13-184,14); use=FStar.ConstantTime.Integers.fsti(188,12-188,13)
             (not
              ;; def=FStar.ConstantTime.Integers.fsti(184,13-184,14); use=FStar.ConstantTime.Integers.fsti(188,12-188,13)
              (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___534 @x0)))
             ;; def=FStar.ConstantTime.Integers.fsti(184,13-184,14); use=FStar.ConstantTime.Integers.fsti(188,12-188,13)
             (not
              ;; def=FStar.ConstantTime.Integers.fsti(184,13-184,14); use=FStar.ConstantTime.Integers.fsti(188,12-188,13)
              (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___534 @x0))))
            label_2)
           ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
           (forall ((@x4 Term))
            (! (implies
              (and
               (HasType @x4 FStar.Integers.signed_width)
               ;; def=FStar.ConstantTime.Integers.fsti(184,13-189,16); use=FStar.ConstantTime.Integers.fsti(188,12-189,16)
               (= @x0 (FStar.ConstantTime.Integers.Public uu___534 @x4)))
              ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
              (and
               ;; def=FStar.Integers.fst(189,18-189,30); use=FStar.ConstantTime.Integers.fsti(189,20-189,29)
               (or
                label_3
                ;; def=FStar.Integers.fst(189,18-189,30); use=FStar.ConstantTime.Integers.fsti(189,20-189,29)
                (BoxBool_proj_0
                 (FStar.Integers.uu___is_Unsigned
                  (let ((@lb5 @x0))
                   (ite
                    (is-FStar.ConstantTime.Integers.Secret @lb5)
                    (FStar.ConstantTime.Integers.Secret_@sw @lb5)
                    (ite
                     (is-FStar.ConstantTime.Integers.Public @lb5)
                     (FStar.ConstantTime.Integers.Public_@sw @lb5)
                     Tm_unit))))))
               ;; def=Prims.fst(322,2-322,58); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
               (forall ((@x5 Term))
                (! (implies
                  (and
                   (HasType @x5 Tm_refine_1a740a9f8cbf46a0601ff7b7099651c9)
                   ;; def=Prims.fst(322,26-322,41); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                   (=
                    @x5
                    (let ((@lb6 @x0))
                     (ite
                      (is-FStar.ConstantTime.Integers.Secret @lb6)
                      (FStar.ConstantTime.Integers.Secret_@sw @lb6)
                      (ite
                       (is-FStar.ConstantTime.Integers.Public @lb6)
                       (FStar.ConstantTime.Integers.Public_@sw @lb6)
                       Tm_unit)))))
                  ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                  (and
                   (implies
                    ;; def=FStar.ConstantTime.Integers.fsti(184,25-184,83); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                    (and
                     ;; def=FStar.ConstantTime.Integers.fsti(184,26-184,47); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                     (BoxBool_proj_0
                      (FStar.Integers.uu___is_Unsigned
                       (let ((@lb6 @x0))
                        (ite
                         (is-FStar.ConstantTime.Integers.Secret @lb6)
                         (FStar.ConstantTime.Integers.Secret_@sw @lb6)
                         (ite
                          (is-FStar.ConstantTime.Integers.Public @lb6)
                          (FStar.ConstantTime.Integers.Public_@sw @lb6)
                          Tm_unit)))))
                     ;; def=FStar.ConstantTime.Integers.fsti(184,51-184,82); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                     (not
                      (=
                       (let
                         ((@lb6
                           (let ((@lb6 @x0))
                            (ite
                             (is-FStar.ConstantTime.Integers.Secret @lb6)
                             (FStar.ConstantTime.Integers.Secret_@sw @lb6)
                             (ite
                              (is-FStar.ConstantTime.Integers.Public @lb6)
                              (FStar.ConstantTime.Integers.Public_@sw @lb6)
                              Tm_unit)))))
                        (ite
                         (is-FStar.Integers.Signed @lb6)
                         (FStar.Integers.Signed_@_0 @lb6)
                         (ite
                          (is-FStar.Integers.Unsigned @lb6)
                          (FStar.Integers.Unsigned_@_0 @lb6)
                          Tm_unit)))
                       FStar.Integers.W128@tok)))
                    ;; def=FStar.ConstantTime.Integers.fsti(164,23-164,32); use=FStar.ConstantTime.Integers.fsti(185,16-185,17)
                    (or
                     label_4
                     ;; def=FStar.ConstantTime.Integers.fsti(164,23-164,32); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                     (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___534 @x0))))
                   ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                   (forall ((@x6 Term))
                    (! (implies
                      (and
                       (HasType @x6 (Tm_refine_e8548b995a5e4b2004cd95147c2f725f uu___534))
                       ;; def=FStar.ConstantTime.Integers.fsti(164,16-184,14); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                       (= @x0 @x6))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType
                           @x7
                           (FStar.Integers.int_t
                            (let ((@lb8 @x0))
                             (ite
                              (is-FStar.ConstantTime.Integers.Secret @lb8)
                              (FStar.ConstantTime.Integers.Secret_@sw @lb8)
                              (ite
                               (is-FStar.ConstantTime.Integers.Public @lb8)
                               (FStar.ConstantTime.Integers.Public_@sw @lb8)
                               Tm_unit)))))
                          ;; def=FStar.Integers.fst(190,12-190,13); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                          (= @x1 @x7))
                         ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                         (and
                          (implies
                           ;; def=FStar.ConstantTime.Integers.fsti(184,25-184,83); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                           (and
                            ;; def=FStar.ConstantTime.Integers.fsti(184,26-184,47); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                            (BoxBool_proj_0
                             (FStar.Integers.uu___is_Unsigned
                              (let ((@lb8 @x0))
                               (ite
                                (is-FStar.ConstantTime.Integers.Secret @lb8)
                                (FStar.ConstantTime.Integers.Secret_@sw @lb8)
                                (ite
                                 (is-FStar.ConstantTime.Integers.Public @lb8)
                                 (FStar.ConstantTime.Integers.Public_@sw @lb8)
                                 Tm_unit)))))
                            ;; def=FStar.ConstantTime.Integers.fsti(184,51-184,82); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                            (not
                             (=
                              (let
                                ((@lb8
                                  (let ((@lb8 @x0))
                                   (ite
                                    (is-FStar.ConstantTime.Integers.Secret @lb8)
                                    (FStar.ConstantTime.Integers.Secret_@sw @lb8)
                                    (ite
                                     (is-FStar.ConstantTime.Integers.Public @lb8)
                                     (FStar.ConstantTime.Integers.Public_@sw @lb8)
                                     Tm_unit)))))
                               (ite
                                (is-FStar.Integers.Signed @lb8)
                                (FStar.Integers.Signed_@_0 @lb8)
                                (ite
                                 (is-FStar.Integers.Unsigned @lb8)
                                 (FStar.Integers.Unsigned_@_0 @lb8)
                                 Tm_unit)))
                              FStar.Integers.W128@tok)))
                           ;; def=FStar.ConstantTime.Integers.fsti(164,23-164,32); use=FStar.ConstantTime.Integers.fsti(186,16-186,17)
                           (or
                            label_5
                            ;; def=FStar.ConstantTime.Integers.fsti(164,23-164,32); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                            (BoxBool_proj_0
                             (FStar.ConstantTime.Integers.uu___is_Public uu___534 @x0))))
                          ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                          (forall ((@x8 Term))
                           (! (implies
                             (and
                              (HasType @x8 (Tm_refine_e8548b995a5e4b2004cd95147c2f725f uu___534))
                              ;; def=FStar.ConstantTime.Integers.fsti(164,16-184,14); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                              (= @x0 @x8))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType
                                  @x9
                                  (FStar.Integers.int_t
                                   (let ((@lb10 @x0))
                                    (ite
                                     (is-FStar.ConstantTime.Integers.Secret @lb10)
                                     (FStar.ConstantTime.Integers.Secret_@sw @lb10)
                                     (ite
                                      (is-FStar.ConstantTime.Integers.Public @lb10)
                                      (FStar.ConstantTime.Integers.Public_@sw @lb10)
                                      Tm_unit)))))
                                 ;; def=FStar.Integers.fst(191,12-191,13); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                 (= @x2 @x9))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x10
                                     (FStar.Integers.int_t
                                      (let ((@lb11 @x0))
                                       (ite
                                        (is-FStar.ConstantTime.Integers.Secret @lb11)
                                        (FStar.ConstantTime.Integers.Secret_@sw @lb11)
                                        (ite
                                         (is-FStar.ConstantTime.Integers.Public @lb11)
                                         (FStar.ConstantTime.Integers.Public_@sw @lb11)
                                         Tm_unit)))))
                                    ;; def=FStar.ConstantTime.Integers.fsti(187,10-189,46); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                    (=
                                     (FStar.Integers.op_Plus_Percent
                                      (let ((@lb11 @x0))
                                       (ite
                                        (is-FStar.ConstantTime.Integers.Secret @lb11)
                                        (FStar.ConstantTime.Integers.Secret_@sw @lb11)
                                        (ite
                                         (is-FStar.ConstantTime.Integers.Public @lb11)
                                         (FStar.ConstantTime.Integers.Public_@sw @lb11)
                                         Tm_unit)))
                                      @x1
                                      @x2)
                                     @x10))
                                   ;; def=FStar.ConstantTime.Integers.fsti(189,20-189,46); use=FStar.ConstantTime.Integers.fsti(189,20-189,46)
                                   (or
                                    label_6
                                    (HasType
                                     (FStar.Integers.op_Plus_Percent
                                      (let ((@lb11 @x0))
                                       (ite
                                        (is-FStar.ConstantTime.Integers.Secret @lb11)
                                        (FStar.ConstantTime.Integers.Secret_@sw @lb11)
                                        (ite
                                         (is-FStar.ConstantTime.Integers.Public @lb11)
                                         (FStar.ConstantTime.Integers.Public_@sw @lb11)
                                         Tm_unit)))
                                      @x1
                                      @x2)
                                     (let ((@lb11 @x0))
                                      (ite
                                       (is-FStar.ConstantTime.Integers.Secret @lb11)
                                       (FStar.ConstantTime.Integers.secret_int
                                        uu___534
                                        (FStar.ConstantTime.Integers.Secret_@sl @lb11)
                                        (FStar.ConstantTime.Integers.Secret_@l @lb11)
                                        (FStar.ConstantTime.Integers.Secret_@sw @lb11))
                                       (ite
                                        (is-FStar.ConstantTime.Integers.Public @lb11)
                                        (FStar.Integers.int_t
                                         (FStar.ConstantTime.Integers.Public_@sw @lb11))
                                        Tm_unit))))))
                                  :qid @query.10)))
                               :qid @query.9)))
                            :qid @query.8))))
                        :qid @query.7)))
                     :qid @query.6))))
                 :qid @query.5))))
             :qid @query.4))
           (implies
            ;; def=Prims.fst(355,19-355,21); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
            (not
             ;; def=FStar.ConstantTime.Integers.fsti(184,13-184,14); use=FStar.ConstantTime.Integers.fsti(188,12-188,13)
             (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Public uu___534 @x0)))
            ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
            (forall ((@x4 Term))
             (! (implies
               (HasType @x4 (FStar.IFC.sl uu___534))
               ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
               (forall ((@x5 Term))
                (! (implies
                  (HasType @x5 (FStar.IFC.lattice_element uu___534 @x4))
                  ;; def=Prims.fst(381,28-381,49); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                  (forall ((@x6 Term))
                   (! (implies
                     (and
                      (HasType @x6 FStar.ConstantTime.Integers.sw)
                      ;; def=FStar.ConstantTime.Integers.fsti(184,13-190,18); use=FStar.ConstantTime.Integers.fsti(188,12-190,18)
                      (= @x0 (FStar.ConstantTime.Integers.Secret uu___534 @x4 @x5 @x6)))
                     ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                     (and
                      (implies
                       ;; def=FStar.ConstantTime.Integers.fsti(184,25-184,83); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                       (and
                        ;; def=FStar.ConstantTime.Integers.fsti(184,26-184,47); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                        (BoxBool_proj_0
                         (FStar.Integers.uu___is_Unsigned
                          (let ((@lb7 @x0))
                           (ite
                            (is-FStar.ConstantTime.Integers.Secret @lb7)
                            (FStar.ConstantTime.Integers.Secret_@sw @lb7)
                            (ite
                             (is-FStar.ConstantTime.Integers.Public @lb7)
                             (FStar.ConstantTime.Integers.Public_@sw @lb7)
                             Tm_unit)))))
                        ;; def=FStar.ConstantTime.Integers.fsti(184,51-184,82); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                        (not
                         (=
                          (let
                            ((@lb7
                              (let ((@lb7 @x0))
                               (ite
                                (is-FStar.ConstantTime.Integers.Secret @lb7)
                                (FStar.ConstantTime.Integers.Secret_@sw @lb7)
                                (ite
                                 (is-FStar.ConstantTime.Integers.Public @lb7)
                                 (FStar.ConstantTime.Integers.Public_@sw @lb7)
                                 Tm_unit)))))
                           (ite
                            (is-FStar.Integers.Signed @lb7)
                            (FStar.Integers.Signed_@_0 @lb7)
                            (ite
                             (is-FStar.Integers.Unsigned @lb7)
                             (FStar.Integers.Unsigned_@_0 @lb7)
                             Tm_unit)))
                          FStar.Integers.W128@tok)))
                       ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(185,16-185,17)
                       (or
                        label_7
                        ;; def=FStar.ConstantTime.Integers.fsti(120,4-120,10); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                        (BoxBool_proj_0 (FStar.ConstantTime.Integers.uu___is_Secret uu___534 @x0))))
                      ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                      (forall ((@x7 Term))
                       (! (implies
                         (and
                          (HasType @x7 (Tm_refine_e8548b995a5e4b2004cd95147c2f725f uu___534))
                          ;; def=FStar.ConstantTime.Integers.fsti(120,4-184,14); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                          (= @x0 @x7))
                         ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                         (forall ((@x8 Term))
                          (! (implies
                            (and
                             (HasType @x8 (FStar.IFC.sl uu___534))
                             ;; def=FStar.ConstantTime.Integers.fsti(104,19-137,67); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                             (=
                              (FStar.ConstantTime.Integers.__proj__Secret__item__sl uu___534 @x0)
                              @x8))
                            ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                            (and
                             (implies
                              ;; def=FStar.ConstantTime.Integers.fsti(184,25-184,83); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                              (and
                               ;; def=FStar.ConstantTime.Integers.fsti(184,26-184,47); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                               (BoxBool_proj_0
                                (FStar.Integers.uu___is_Unsigned
                                 (let ((@lb9 @x0))
                                  (ite
                                   (is-FStar.ConstantTime.Integers.Secret @lb9)
                                   (FStar.ConstantTime.Integers.Secret_@sw @lb9)
                                   (ite
                                    (is-FStar.ConstantTime.Integers.Public @lb9)
                                    (FStar.ConstantTime.Integers.Public_@sw @lb9)
                                    Tm_unit)))))
                               ;; def=FStar.ConstantTime.Integers.fsti(184,51-184,82); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                               (not
                                (=
                                 (let
                                   ((@lb9
                                     (let ((@lb9 @x0))
                                      (ite
                                       (is-FStar.ConstantTime.Integers.Secret @lb9)
                                       (FStar.ConstantTime.Integers.Secret_@sw @lb9)
                                       (ite
                                        (is-FStar.ConstantTime.Integers.Public @lb9)
                                        (FStar.ConstantTime.Integers.Public_@sw @lb9)
                                        Tm_unit)))))
                                  (ite
                                   (is-FStar.Integers.Signed @lb9)
                                   (FStar.Integers.Signed_@_0 @lb9)
                                   (ite
                                    (is-FStar.Integers.Unsigned @lb9)
                                    (FStar.Integers.Unsigned_@_0 @lb9)
                                    Tm_unit)))
                                 FStar.Integers.W128@tok)))
                              ;; def=FStar.ConstantTime.Integers.fsti(137,23-137,32); use=FStar.ConstantTime.Integers.fsti(185,16-185,17)
                              (or
                               label_8
                               ;; def=FStar.ConstantTime.Integers.fsti(137,23-137,32); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                               (BoxBool_proj_0
                                (FStar.ConstantTime.Integers.uu___is_Secret uu___534 @x0))))
                             ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                             (forall ((@x9 Term))
                              (! (implies
                                (and
                                 (HasType @x9 (Tm_refine_e8548b995a5e4b2004cd95147c2f725f uu___534))
                                 ;; def=FStar.ConstantTime.Integers.fsti(137,16-184,14); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                 (= @x0 @x9))
                                ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                (forall ((@x10 Term))
                                 (! (implies
                                   (and
                                    (HasType
                                     @x10
                                     (FStar.IFC.lattice_element
                                      uu___534
                                      (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                       uu___534
                                       @x0)))
                                    ;; def=FStar.ConstantTime.Integers.fsti(105,19-159,29); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                    (=
                                     (let ((@lb11 @x0))
                                      (ite
                                       (is-FStar.ConstantTime.Integers.Secret @lb11)
                                       (FStar.ConstantTime.Integers.Secret_@l @lb11)
                                       Tm_unit))
                                     @x10))
                                   ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                   (and
                                    ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,38); use=FStar.ConstantTime.Integers.fsti(190,22-190,31)
                                    (or
                                     label_9
                                     ;; def=FStar.ConstantTime.Integers.fsti(106,26-106,38); use=FStar.ConstantTime.Integers.fsti(190,22-190,31)
                                     (BoxBool_proj_0
                                      (FStar.Integers.uu___is_Unsigned
                                       (let ((@lb11 @x0))
                                        (ite
                                         (is-FStar.ConstantTime.Integers.Secret @lb11)
                                         (FStar.ConstantTime.Integers.Secret_@sw @lb11)
                                         (ite
                                          (is-FStar.ConstantTime.Integers.Public @lb11)
                                          (FStar.ConstantTime.Integers.Public_@sw @lb11)
                                          Tm_unit))))))
                                    ;; def=FStar.ConstantTime.Integers.fsti(106,42-106,64); use=FStar.ConstantTime.Integers.fsti(190,22-190,31)
                                    (or
                                     label_10
                                     ;; def=FStar.ConstantTime.Integers.fsti(106,42-106,64); use=FStar.ConstantTime.Integers.fsti(190,22-190,31)
                                     (not
                                      (=
                                       (FStar.Integers.width_of_sw
                                        (let ((@lb11 @x0))
                                         (ite
                                          (is-FStar.ConstantTime.Integers.Secret @lb11)
                                          (FStar.ConstantTime.Integers.Secret_@sw @lb11)
                                          (ite
                                           (is-FStar.ConstantTime.Integers.Public @lb11)
                                           (FStar.ConstantTime.Integers.Public_@sw @lb11)
                                           Tm_unit))))
                                       FStar.Integers.W128@tok)))
                                    ;; def=Prims.fst(322,2-322,58); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                    (forall ((@x11 Term))
                                     (! (implies
                                       (and
                                        (HasType @x11 Tm_refine_2f33eaeacd7f7afb3221609236dd744b)
                                        ;; def=Prims.fst(322,26-322,41); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                        (=
                                         @x11
                                         (let ((@lb12 @x0))
                                          (ite
                                           (is-FStar.ConstantTime.Integers.Secret @lb12)
                                           (FStar.ConstantTime.Integers.Secret_@sw @lb12)
                                           (ite
                                            (is-FStar.ConstantTime.Integers.Public @lb12)
                                            (FStar.ConstantTime.Integers.Public_@sw @lb12)
                                            Tm_unit)))))
                                       ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                       (and
                                        (implies
                                         ;; def=FStar.ConstantTime.Integers.fsti(184,25-184,83); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                         (and
                                          ;; def=FStar.ConstantTime.Integers.fsti(184,26-184,47); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                          (BoxBool_proj_0
                                           (FStar.Integers.uu___is_Unsigned
                                            (let ((@lb12 @x0))
                                             (ite
                                              (is-FStar.ConstantTime.Integers.Secret @lb12)
                                              (FStar.ConstantTime.Integers.Secret_@sw @lb12)
                                              (ite
                                               (is-FStar.ConstantTime.Integers.Public @lb12)
                                               (FStar.ConstantTime.Integers.Public_@sw @lb12)
                                               Tm_unit)))))
                                          ;; def=FStar.ConstantTime.Integers.fsti(184,51-184,82); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                          (not
                                           (=
                                            (let
                                              ((@lb12
                                                (let ((@lb12 @x0))
                                                 (ite
                                                  (is-FStar.ConstantTime.Integers.Secret @lb12)
                                                  (FStar.ConstantTime.Integers.Secret_@sw @lb12)
                                                  (ite
                                                   (is-FStar.ConstantTime.Integers.Public @lb12)
                                                   (FStar.ConstantTime.Integers.Public_@sw @lb12)
                                                   Tm_unit)))))
                                             (ite
                                              (is-FStar.Integers.Signed @lb12)
                                              (FStar.Integers.Signed_@_0 @lb12)
                                              (ite
                                               (is-FStar.Integers.Unsigned @lb12)
                                               (FStar.Integers.Unsigned_@_0 @lb12)
                                               Tm_unit)))
                                            FStar.Integers.W128@tok)))
                                         ;; def=FStar.ConstantTime.Integers.fsti(158,23-158,32); use=FStar.ConstantTime.Integers.fsti(185,16-185,17)
                                         (or
                                          label_11
                                          ;; def=FStar.ConstantTime.Integers.fsti(158,23-158,32); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                          (BoxBool_proj_0
                                           (FStar.ConstantTime.Integers.uu___is_Secret uu___534 @x0))))
                                        ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                        (forall ((@x12 Term))
                                         (! (implies
                                           (and
                                            (HasType
                                             @x12
                                             (Tm_refine_e8548b995a5e4b2004cd95147c2f725f uu___534))
                                            ;; def=FStar.ConstantTime.Integers.fsti(158,16-184,14); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                            (= @x0 @x12))
                                           ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                           (forall ((@x13 Term))
                                            (! (implies
                                              (and
                                               (HasType
                                                @x13
                                                (FStar.ConstantTime.Integers.secret_int
                                                 uu___534
                                                 (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                                  uu___534
                                                  @x0)
                                                 (let ((@lb14 @x0))
                                                  (ite
                                                   (is-FStar.ConstantTime.Integers.Secret @lb14)
                                                   (FStar.ConstantTime.Integers.Secret_@l @lb14)
                                                   Tm_unit))
                                                 (let ((@lb14 @x0))
                                                  (ite
                                                   (is-FStar.ConstantTime.Integers.Secret @lb14)
                                                   (FStar.ConstantTime.Integers.Secret_@sw @lb14)
                                                   (ite
                                                    (is-FStar.ConstantTime.Integers.Public @lb14)
                                                    (FStar.ConstantTime.Integers.Public_@sw @lb14)
                                                    Tm_unit)))))
                                               ;; def=FStar.ConstantTime.Integers.fsti(107,18-190,33); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                               (= @x1 @x13))
                                              ;; def=Prims.fst(427,77-427,89); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                              (and
                                               (implies
                                                ;; def=FStar.ConstantTime.Integers.fsti(184,25-184,83); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                                (and
                                                 ;; def=FStar.ConstantTime.Integers.fsti(184,26-184,47); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                                 (BoxBool_proj_0
                                                  (FStar.Integers.uu___is_Unsigned
                                                   (let ((@lb14 @x0))
                                                    (ite
                                                     (is-FStar.ConstantTime.Integers.Secret @lb14)
                                                     (FStar.ConstantTime.Integers.Secret_@sw @lb14)
                                                     (ite
                                                      (is-FStar.ConstantTime.Integers.Public @lb14)
                                                      (FStar.ConstantTime.Integers.Public_@sw @lb14)
                                                      Tm_unit)))))
                                                 ;; def=FStar.ConstantTime.Integers.fsti(184,51-184,82); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                                 (not
                                                  (=
                                                   (let
                                                     ((@lb14
                                                       (let ((@lb14 @x0))
                                                        (ite
                                                         (is-FStar.ConstantTime.Integers.Secret
                                                          @lb14)
                                                         (FStar.ConstantTime.Integers.Secret_@sw
                                                          @lb14)
                                                         (ite
                                                          (is-FStar.ConstantTime.Integers.Public
                                                           @lb14)
                                                          (FStar.ConstantTime.Integers.Public_@sw
                                                           @lb14)
                                                          Tm_unit)))))
                                                    (ite
                                                     (is-FStar.Integers.Signed @lb14)
                                                     (FStar.Integers.Signed_@_0 @lb14)
                                                     (ite
                                                      (is-FStar.Integers.Unsigned @lb14)
                                                      (FStar.Integers.Unsigned_@_0 @lb14)
                                                      Tm_unit)))
                                                   FStar.Integers.W128@tok)))
                                                ;; def=FStar.ConstantTime.Integers.fsti(158,23-158,32); use=FStar.ConstantTime.Integers.fsti(186,16-186,17)
                                                (or
                                                 label_12
                                                 ;; def=FStar.ConstantTime.Integers.fsti(158,23-158,32); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                                 (BoxBool_proj_0
                                                  (FStar.ConstantTime.Integers.uu___is_Secret
                                                   uu___534
                                                   @x0))))
                                               ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                               (forall ((@x14 Term))
                                                (! (implies
                                                  (and
                                                   (HasType
                                                    @x14
                                                    (Tm_refine_e8548b995a5e4b2004cd95147c2f725f
                                                     uu___534))
                                                   ;; def=FStar.ConstantTime.Integers.fsti(158,16-184,14); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                                   (= @x0 @x14))
                                                  ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                                  (forall ((@x15 Term))
                                                   (! (implies
                                                     (and
                                                      (HasType
                                                       @x15
                                                       (FStar.ConstantTime.Integers.secret_int
                                                        uu___534
                                                        (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                                         uu___534
                                                         @x0)
                                                        (let ((@lb16 @x0))
                                                         (ite
                                                          (is-FStar.ConstantTime.Integers.Secret
                                                           @lb16)
                                                          (FStar.ConstantTime.Integers.Secret_@l
                                                           @lb16)
                                                          Tm_unit))
                                                        (let ((@lb16 @x0))
                                                         (ite
                                                          (is-FStar.ConstantTime.Integers.Secret
                                                           @lb16)
                                                          (FStar.ConstantTime.Integers.Secret_@sw
                                                           @lb16)
                                                          (ite
                                                           (is-FStar.ConstantTime.Integers.Public
                                                            @lb16)
                                                           (FStar.ConstantTime.Integers.Public_@sw
                                                            @lb16)
                                                           Tm_unit)))))
                                                      ;; def=FStar.ConstantTime.Integers.fsti(108,18-190,60); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                                      (= @x2 @x15))
                                                     ;; def=Prims.fst(419,66-419,102); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                                     (forall ((@x16 Term))
                                                      (! (implies
                                                        (and
                                                         (HasType
                                                          @x16
                                                          (Tm_refine_82c35c6b5e59b873350a81a1c2063be3
                                                           uu___534
                                                           @x0
                                                           @x1
                                                           @x2))
                                                         ;; def=FStar.ConstantTime.Integers.fsti(187,10-190,60); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
                                                         (=
                                                          (FStar.ConstantTime.Integers.addition_mod
                                                           uu___534
                                                           (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                                            uu___534
                                                            @x0)
                                                           (let ((@lb17 @x0))
                                                            (ite
                                                             (is-FStar.ConstantTime.Integers.Secret
                                                              @lb17)
                                                             (FStar.ConstantTime.Integers.Secret_@l
                                                              @lb17)
                                                             Tm_unit))
                                                           (let ((@lb17 @x0))
                                                            (ite
                                                             (is-FStar.ConstantTime.Integers.Secret
                                                              @lb17)
                                                             (FStar.ConstantTime.Integers.Secret_@sw
                                                              @lb17)
                                                             (ite
                                                              (is-FStar.ConstantTime.Integers.Public
                                                               @lb17)
                                                              (FStar.ConstantTime.Integers.Public_@sw
                                                               @lb17)
                                                              Tm_unit)))
                                                           @x1
                                                           @x2)
                                                          @x16))
                                                        ;; def=FStar.ConstantTime.Integers.fsti(190,22-190,60); use=FStar.ConstantTime.Integers.fsti(190,22-190,60)
                                                        (or
                                                         label_13
                                                         (HasType
                                                          (FStar.ConstantTime.Integers.addition_mod
                                                           uu___534
                                                           (FStar.ConstantTime.Integers.__proj__Secret__item__sl
                                                            uu___534
                                                            @x0)
                                                           (let ((@lb17 @x0))
                                                            (ite
                                                             (is-FStar.ConstantTime.Integers.Secret
                                                              @lb17)
                                                             (FStar.ConstantTime.Integers.Secret_@l
                                                              @lb17)
                                                             Tm_unit))
                                                           (let ((@lb17 @x0))
                                                            (ite
                                                             (is-FStar.ConstantTime.Integers.Secret
                                                              @lb17)
                                                             (FStar.ConstantTime.Integers.Secret_@sw
                                                              @lb17)
                                                             (ite
                                                              (is-FStar.ConstantTime.Integers.Public
                                                               @lb17)
                                                              (FStar.ConstantTime.Integers.Public_@sw
                                                               @lb17)
                                                              Tm_unit)))
                                                           @x1
                                                           @x2)
                                                          (let ((@lb17 @x0))
                                                           (ite
                                                            (is-FStar.ConstantTime.Integers.Secret
                                                             @lb17)
                                                            (FStar.ConstantTime.Integers.secret_int
                                                             uu___534
                                                             (FStar.ConstantTime.Integers.Secret_@sl
                                                              @lb17)
                                                             (FStar.ConstantTime.Integers.Secret_@l
                                                              @lb17)
                                                             (FStar.ConstantTime.Integers.Secret_@sw
                                                              @lb17))
                                                            (ite
                                                             (is-FStar.ConstantTime.Integers.Public
                                                              @lb17)
                                                             (FStar.Integers.int_t
                                                              (FStar.ConstantTime.Integers.Public_@sw
                                                               @lb17))
                                                             Tm_unit))))))
                                                       :qid @query.23)))
                                                    :qid @query.22)))
                                                 :qid @query.21))))
                                             :qid @query.20)))
                                          :qid @query.19))))
                                      :qid @query.18))))
                                  :qid @query.17)))
                               :qid @query.16))))
                           :qid @query.15)))
                        :qid @query.14))))
                    :qid @query.13)))
                 :qid @query.12)))
              :qid @query.11)))))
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

; QUERY ID: (FStar.ConstantTime.Integers.op_Plus_Percent, 1)
; STATUS: unsat
; Z3 invocation started by F*
; F* version: 2026.07.26~dev -- commit hash: 8d8025158cbb38b6c1ee2b1be38ca29baec0995b
; Z3 version (according to F*): 5.0.0

(pop) ;; 1}pop
(push) ;; push{1
; universe local constant
(declare-fun uu___534 () Universe)
(declare-fun label_1 () Bool)
; Encoding query formula : forall (q: FStar.ConstantTime.Integers.qual).
;   Unsigned? (match q with
;       | FStar.ConstantTime.Integers.Secret _ sw -> sw
;       | FStar.ConstantTime.Integers.Public sw -> sw) ==>
;   Prims.hasEq FStar.Integers.width
; Context: While encoding a query
; While checking for top-level effects
; While typechecking the top-level declaration ‘let op_Plus_Percent’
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
   ;; def=FStar.ConstantTime.Integers.fsti(188,6-190,60); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
   (forall ((@x0 Term))
    (! (implies
      (and
       (HasType @x0 (FStar.ConstantTime.Integers.qual uu___534))
       ;; def=FStar.ConstantTime.Integers.fsti(184,26-184,47); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
       (BoxBool_proj_0
        (FStar.Integers.uu___is_Unsigned
         (let ((@lb1 @x0))
          (ite
           (is-FStar.ConstantTime.Integers.Secret @lb1)
           (FStar.ConstantTime.Integers.Secret_@sw @lb1)
           (ite
            (is-FStar.ConstantTime.Integers.Public @lb1)
            (FStar.ConstantTime.Integers.Public_@sw @lb1)
            Tm_unit))))))
      ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(184,51-184,62)
      (or
       label_1
       ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
       (Valid
        ;; def=Prims.fst(90,23-90,30); use=FStar.ConstantTime.Integers.fsti(188,6-190,60)
        (Prims.hasEq U_zero FStar.Integers.width))))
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

; QUERY ID: (FStar.ConstantTime.Integers.op_Plus_Percent, 2)
; STATUS: unsat
