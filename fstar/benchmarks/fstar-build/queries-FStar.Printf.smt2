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
(declare-fun FStar.Printf.Bool () Term)
; data constructor proxy: FStar.Printf.Bool
(declare-fun FStar.Printf.Bool@tok () Term)
; Constructor
(declare-fun FStar.Printf.Char () Term)
; data constructor proxy: FStar.Printf.Char
(declare-fun FStar.Printf.Char@tok () Term)
; Constructor
(declare-fun FStar.Printf.Extension (Term) Term)
; Projector
(declare-fun FStar.Printf.Extension_@_0 (Term) Term)
; Constructor
(declare-fun FStar.Printf.I16 () Term)
; data constructor proxy: FStar.Printf.I16
(declare-fun FStar.Printf.I16@tok () Term)
; Constructor
(declare-fun FStar.Printf.I32 () Term)
; data constructor proxy: FStar.Printf.I32
(declare-fun FStar.Printf.I32@tok () Term)
; Constructor
(declare-fun FStar.Printf.I64 () Term)
; data constructor proxy: FStar.Printf.I64
(declare-fun FStar.Printf.I64@tok () Term)
; Constructor
(declare-fun FStar.Printf.I8 () Term)
; data constructor proxy: FStar.Printf.I8
(declare-fun FStar.Printf.I8@tok () Term)
; Constructor
(declare-fun FStar.Printf.Int () Term)
; data constructor proxy: FStar.Printf.Int
(declare-fun FStar.Printf.Int@tok () Term)
; Constructor
(declare-fun FStar.Printf.MkExtension (Term Term) Term)
; Projector
(declare-fun FStar.Printf.MkExtension_@a (Term) Term)
; Projector
(declare-fun FStar.Printf.MkExtension_@f (Term) Term)
; Constructor
(declare-fun FStar.Printf.String () Term)
; data constructor proxy: FStar.Printf.String
(declare-fun FStar.Printf.String@tok () Term)
; Constructor
(declare-fun FStar.Printf.U16 () Term)
; data constructor proxy: FStar.Printf.U16
(declare-fun FStar.Printf.U16@tok () Term)
; Constructor
(declare-fun FStar.Printf.U32 () Term)
; data constructor proxy: FStar.Printf.U32
(declare-fun FStar.Printf.U32@tok () Term)
; Constructor
(declare-fun FStar.Printf.U64 () Term)
; data constructor proxy: FStar.Printf.U64
(declare-fun FStar.Printf.U64@tok () Term)
; Constructor
(declare-fun FStar.Printf.U8 () Term)
; data constructor proxy: FStar.Printf.U8
(declare-fun FStar.Printf.U8@tok () Term)
; Constructor
(declare-fun FStar.Printf.arg () Term)
; Constructor
(declare-fun FStar.Printf.extension () Term)
(declare-fun FStar.Printf.uu___is_Extension (Term) Term)
(declare-fun Prims.bool () Term)
(declare-fun Prims.eqtype () Term)
(declare-fun Prims.hasEq (Universe Term) Term)
(declare-fun Prims.prop () Term)
(declare-fun Prims.string () Term)
; _: a -> string
(declare-fun Tm_arrow_0575962b42215e638c71fb8fb97e2262 (Term) Term)
(declare-fun Tm_refine_3beb8710e53474127cdc6910faff6866 () Term)
(declare-fun Tm_refine_9d6af3f3535473623f7aec2f0501897f () Term)
; Discriminator definition
(define-fun is-FStar.Printf.Bool ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 134) (= __@x0 FStar.Printf.Bool)))
; Discriminator definition
(define-fun is-FStar.Printf.Char ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 138) (= __@x0 FStar.Printf.Char)))
; Discriminator definition
(define-fun is-FStar.Printf.Extension ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 158)
  (= __@x0 (FStar.Printf.Extension (FStar.Printf.Extension_@_0 __@x0)))))
; Discriminator definition
(define-fun is-FStar.Printf.I16 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 152) (= __@x0 FStar.Printf.I16)))
; Discriminator definition
(define-fun is-FStar.Printf.I32 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 154) (= __@x0 FStar.Printf.I32)))
; Discriminator definition
(define-fun is-FStar.Printf.I64 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 156) (= __@x0 FStar.Printf.I64)))
; Discriminator definition
(define-fun is-FStar.Printf.I8 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 150) (= __@x0 FStar.Printf.I8)))
; Discriminator definition
(define-fun is-FStar.Printf.Int ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 136) (= __@x0 FStar.Printf.Int)))
; Discriminator definition
(define-fun is-FStar.Printf.MkExtension ((__@x0 Term)) Bool
 (and
  (= (Term_constr_id __@x0) 112)
  (=
   __@x0
   (FStar.Printf.MkExtension (FStar.Printf.MkExtension_@a __@x0) (FStar.Printf.MkExtension_@f __@x0)))))
; Discriminator definition
(define-fun is-FStar.Printf.String ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 140) (= __@x0 FStar.Printf.String)))
; Discriminator definition
(define-fun is-FStar.Printf.U16 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 144) (= __@x0 FStar.Printf.U16)))
; Discriminator definition
(define-fun is-FStar.Printf.U32 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 146) (= __@x0 FStar.Printf.U32)))
; Discriminator definition
(define-fun is-FStar.Printf.U64 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 148) (= __@x0 FStar.Printf.U64)))
; Discriminator definition
(define-fun is-FStar.Printf.U8 ((__@x0 Term)) Bool
 (and (= (Term_constr_id __@x0) 142) (= __@x0 FStar.Printf.U8)))
; interpretation_Tm_arrow_0575962b42215e638c71fb8fb97e2262
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(28,19-28,49); use=FStar.Printf.fst(28,34-28,49)
  (forall ((@x0 Term) (@x1 Term))
   (! (iff
     (HasTypeZ @x0 (Tm_arrow_0575962b42215e638c71fb8fb97e2262 @x1))
     (and
      ;; def=FStar.Printf.fst(28,19-28,49); use=FStar.Printf.fst(28,34-28,49)
      (forall ((@x2 Term))
       (! (implies (HasType @x2 @x1) (HasType (ApplyTT @x0 @x2) Prims.string))
        :pattern ((ApplyTT @x0 @x2))
        :qid FStar.Printf_interpretation_Tm_arrow_0575962b42215e638c71fb8fb97e2262.1))
      (IsTotFun @x0)))
    :pattern ((HasTypeZ @x0 (Tm_arrow_0575962b42215e638c71fb8fb97e2262 @x1)))
    :qid FStar.Printf_interpretation_Tm_arrow_0575962b42215e638c71fb8fb97e2262))
  :named FStar.Printf_interpretation_Tm_arrow_0575962b42215e638c71fb8fb97e2262))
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
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 134 (Term_constr_id FStar.Printf.Bool)) :named constructor_distinct_FStar.Printf.Bool))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 138 (Term_constr_id FStar.Printf.Char)) :named constructor_distinct_FStar.Printf.Char))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
  (forall ((@x0 Term))
   (! (= 158 (Term_constr_id (FStar.Printf.Extension @x0)))
    :pattern ((FStar.Printf.Extension @x0))
    :qid constructor_distinct_FStar.Printf.Extension))
  :named constructor_distinct_FStar.Printf.Extension))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 152 (Term_constr_id FStar.Printf.I16)) :named constructor_distinct_FStar.Printf.I16))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 154 (Term_constr_id FStar.Printf.I32)) :named constructor_distinct_FStar.Printf.I32))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 156 (Term_constr_id FStar.Printf.I64)) :named constructor_distinct_FStar.Printf.I64))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 150 (Term_constr_id FStar.Printf.I8)) :named constructor_distinct_FStar.Printf.I8))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 136 (Term_constr_id FStar.Printf.Int)) :named constructor_distinct_FStar.Printf.Int))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(28,4-28,15); use=FStar.Printf.fst(28,4-28,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= 112 (Term_constr_id (FStar.Printf.MkExtension @x0 @x1)))
    :pattern ((FStar.Printf.MkExtension @x0 @x1))
    :qid constructor_distinct_FStar.Printf.MkExtension))
  :named constructor_distinct_FStar.Printf.MkExtension))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 140 (Term_constr_id FStar.Printf.String)) :named constructor_distinct_FStar.Printf.String))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 144 (Term_constr_id FStar.Printf.U16)) :named constructor_distinct_FStar.Printf.U16))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 146 (Term_constr_id FStar.Printf.U32)) :named constructor_distinct_FStar.Printf.U32))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 148 (Term_constr_id FStar.Printf.U64)) :named constructor_distinct_FStar.Printf.U64))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 142 (Term_constr_id FStar.Printf.U8)) :named constructor_distinct_FStar.Printf.U8))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= 128 (Term_constr_id FStar.Printf.arg)) :named constructor_distinct_FStar.Printf.arg))
; Constructor distinct
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! (= 104 (Term_constr_id FStar.Printf.extension))
  :named constructor_distinct_FStar.Printf.extension))
; Constructor distinct
;;; Fact-ids: Name Prims.bool; Namespace Prims
(assert
 (! (= 107 (Term_constr_id Prims.bool)) :named constructor_distinct_Prims.bool))
; Constructor distinct
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (= 203 (Term_constr_id Prims.string)) :named constructor_distinct_Prims.string))
; data constructor typing elim
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Printf.Extension @x1) FStar.Printf.arg)
     (HasTypeFuel @u0 @x1 FStar.Printf.extension))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Printf.Extension @x1) FStar.Printf.arg))
    :qid data_elim_FStar.Printf.Extension))
  :named data_elim_FStar.Printf.Extension))
; data constructor typing elim
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(28,4-28,15); use=FStar.Printf.fst(28,4-28,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Printf.MkExtension @x1 @x2) FStar.Printf.extension)
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 (Tm_arrow_0575962b42215e638c71fb8fb97e2262 @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Printf.MkExtension @x1 @x2) FStar.Printf.extension))
    :qid data_elim_FStar.Printf.MkExtension))
  :named data_elim_FStar.Printf.MkExtension))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(45,4-45,8); use=FStar.Printf.fst(45,4-45,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.Bool FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.Bool FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.Bool@tok))
  :named data_typing_intro_FStar.Printf.Bool@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(47,4-47,8); use=FStar.Printf.fst(47,4-47,8)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.Char FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.Char FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.Char@tok))
  :named data_typing_intro_FStar.Printf.Char@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel @u0 @x1 FStar.Printf.extension)
     (HasTypeFuel @u0 (FStar.Printf.Extension @x1) FStar.Printf.arg))
    :pattern ((HasTypeFuel @u0 (FStar.Printf.Extension @x1) FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.Extension@tok))
  :named data_typing_intro_FStar.Printf.Extension@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(54,4-54,7); use=FStar.Printf.fst(54,4-54,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.I16 FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.I16 FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.I16@tok))
  :named data_typing_intro_FStar.Printf.I16@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(55,4-55,7); use=FStar.Printf.fst(55,4-55,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.I32 FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.I32 FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.I32@tok))
  :named data_typing_intro_FStar.Printf.I32@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(56,4-56,7); use=FStar.Printf.fst(56,4-56,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.I64 FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.I64 FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.I64@tok))
  :named data_typing_intro_FStar.Printf.I64@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(53,4-53,6); use=FStar.Printf.fst(53,4-53,6)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.I8 FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.I8 FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.I8@tok))
  :named data_typing_intro_FStar.Printf.I8@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(46,4-46,7); use=FStar.Printf.fst(46,4-46,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.Int FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.Int FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.Int@tok))
  :named data_typing_intro_FStar.Printf.Int@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(28,4-28,15); use=FStar.Printf.fst(28,4-28,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (and
      (HasTypeFuel @u0 @x1 (Tm_type U_zero))
      (HasTypeFuel @u0 @x2 (Tm_arrow_0575962b42215e638c71fb8fb97e2262 @x1)))
     (HasTypeFuel @u0 (FStar.Printf.MkExtension @x1 @x2) FStar.Printf.extension))
    :pattern ((HasTypeFuel @u0 (FStar.Printf.MkExtension @x1 @x2) FStar.Printf.extension))
    :qid data_typing_intro_FStar.Printf.MkExtension@tok))
  :named data_typing_intro_FStar.Printf.MkExtension@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(48,4-48,10); use=FStar.Printf.fst(48,4-48,10)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.String FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.String FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.String@tok))
  :named data_typing_intro_FStar.Printf.String@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(50,4-50,7); use=FStar.Printf.fst(50,4-50,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.U16 FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.U16 FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.U16@tok))
  :named data_typing_intro_FStar.Printf.U16@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(51,4-51,7); use=FStar.Printf.fst(51,4-51,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.U32 FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.U32 FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.U32@tok))
  :named data_typing_intro_FStar.Printf.U32@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(52,4-52,7); use=FStar.Printf.fst(52,4-52,7)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.U64 FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.U64 FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.U64@tok))
  :named data_typing_intro_FStar.Printf.U64@tok))
; data constructor typing intro
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(49,4-49,6); use=FStar.Printf.fst(49,4-49,6)
  (forall ((@u0 Fuel))
   (! (HasTypeFuel @u0 FStar.Printf.U8 FStar.Printf.arg)
    :pattern ((HasTypeFuel @u0 FStar.Printf.U8 FStar.Printf.arg))
    :qid data_typing_intro_FStar.Printf.U8@tok))
  :named data_typing_intro_FStar.Printf.U8@tok))
; Discriminator equation
;;; Fact-ids: Name FStar.Printf.uu___is_Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
  (forall ((@x0 Term))
   (! (= (FStar.Printf.uu___is_Extension @x0) (BoxBool (is-FStar.Printf.Extension @x0)))
    :pattern ((FStar.Printf.uu___is_Extension @x0))
    :qid disc_equation_FStar.Printf.Extension))
  :named disc_equation_FStar.Printf.Extension))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.Bool@tok FStar.Printf.Bool) :named equality_tok_FStar.Printf.Bool@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.Char@tok FStar.Printf.Char) :named equality_tok_FStar.Printf.Char@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.I16@tok FStar.Printf.I16) :named equality_tok_FStar.Printf.I16@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.I32@tok FStar.Printf.I32) :named equality_tok_FStar.Printf.I32@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.I64@tok FStar.Printf.I64) :named equality_tok_FStar.Printf.I64@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.I8@tok FStar.Printf.I8) :named equality_tok_FStar.Printf.I8@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.Int@tok FStar.Printf.Int) :named equality_tok_FStar.Printf.Int@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.String@tok FStar.Printf.String) :named equality_tok_FStar.Printf.String@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.U16@tok FStar.Printf.U16) :named equality_tok_FStar.Printf.U16@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.U32@tok FStar.Printf.U32) :named equality_tok_FStar.Printf.U32@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.U64@tok FStar.Printf.U64) :named equality_tok_FStar.Printf.U64@tok))
; equality for proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (= FStar.Printf.U8@tok FStar.Printf.U8) :named equality_tok_FStar.Printf.U8@tok))
; Equation for Prims.eqtype
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (= Prims.eqtype Tm_refine_9d6af3f3535473623f7aec2f0501897f) :named equation_Prims.eqtype))
; inversion axiom
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(44,5-44,8); use=FStar.Printf.fst(44,5-44,8)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) @x1 FStar.Printf.arg)
     (or
      (is-FStar.Printf.Bool @x1)
      (is-FStar.Printf.Int @x1)
      (is-FStar.Printf.Char @x1)
      (is-FStar.Printf.String @x1)
      (is-FStar.Printf.U8 @x1)
      (is-FStar.Printf.U16 @x1)
      (is-FStar.Printf.U32 @x1)
      (is-FStar.Printf.U64 @x1)
      (is-FStar.Printf.I8 @x1)
      (is-FStar.Printf.I16 @x1)
      (is-FStar.Printf.I32 @x1)
      (is-FStar.Printf.I64 @x1)
      (is-FStar.Printf.Extension @x1)))
    :pattern ((HasTypeFuel (SFuel @u0) @x1 FStar.Printf.arg))
    :qid fuel_guarded_inversion_FStar.Printf.arg))
  :named fuel_guarded_inversion_FStar.Printf.arg))
; inversion axiom
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(27,5-27,14); use=FStar.Printf.fst(27,5-27,14)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies (HasTypeFuel @u0 @x1 FStar.Printf.extension) (is-FStar.Printf.MkExtension @x1))
    :pattern ((HasTypeFuel @u0 @x1 FStar.Printf.extension))
    :qid fuel_guarded_inversion_FStar.Printf.extension))
  :named fuel_guarded_inversion_FStar.Printf.extension))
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
; function token typing
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named function_token_typing_Prims.string))
; haseq for Tm_refine_3beb8710e53474127cdc6910faff6866
;;; Fact-ids: Name FStar.Printf.__proj__Extension__item___0; Namespace FStar.Printf
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_3beb8710e53474127cdc6910faff6866))
   (Valid (Prims.hasEq (U_succ U_zero) FStar.Printf.arg)))
  :named haseqTm_refine_3beb8710e53474127cdc6910faff6866))
; haseq for Tm_refine_9d6af3f3535473623f7aec2f0501897f
;;; Fact-ids: Name Prims.eqtype; Namespace Prims
(assert
 (! (iff
   (Valid (Prims.hasEq (U_succ U_zero) Tm_refine_9d6af3f3535473623f7aec2f0501897f))
   (Valid (Prims.hasEq (U_succ U_zero) (Tm_type U_zero))))
  :named haseqTm_refine_9d6af3f3535473623f7aec2f0501897f))
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.arg (Tm_type (U_succ U_zero))) :named kinding_FStar.Printf.arg@tok))
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.extension (Tm_type (U_succ U_zero)))
  :named kinding_FStar.Printf.extension@tok))
; kinding_Tm_arrow_0575962b42215e638c71fb8fb97e2262
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(28,19-28,49); use=FStar.Printf.fst(28,34-28,49)
  (forall ((@x0 Term))
   (! (HasType (Tm_arrow_0575962b42215e638c71fb8fb97e2262 @x0) (Tm_type U_zero))
    :pattern ((HasType (Tm_arrow_0575962b42215e638c71fb8fb97e2262 @x0) (Tm_type U_zero)))
    :qid kinding_Tm_arrow_0575962b42215e638c71fb8fb97e2262))
  :named kinding_Tm_arrow_0575962b42215e638c71fb8fb97e2262))
; Projection inverse
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
  (forall ((@x0 Term))
   (! (= (FStar.Printf.Extension_@_0 (FStar.Printf.Extension @x0)) @x0)
    :pattern ((FStar.Printf.Extension @x0))
    :qid projection_inverse_FStar.Printf.Extension_@_0))
  :named projection_inverse_FStar.Printf.Extension_@_0))
; Projection inverse
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(28,4-28,15); use=FStar.Printf.fst(28,4-28,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Printf.MkExtension_@a (FStar.Printf.MkExtension @x0 @x1)) @x0)
    :pattern ((FStar.Printf.MkExtension @x0 @x1))
    :qid projection_inverse_FStar.Printf.MkExtension_@a))
  :named projection_inverse_FStar.Printf.MkExtension_@a))
; Projection inverse
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(28,4-28,15); use=FStar.Printf.fst(28,4-28,15)
  (forall ((@x0 Term) (@x1 Term))
   (! (= (FStar.Printf.MkExtension_@f (FStar.Printf.MkExtension @x0 @x1)) @x1)
    :pattern ((FStar.Printf.MkExtension @x0 @x1))
    :qid projection_inverse_FStar.Printf.MkExtension_@f))
  :named projection_inverse_FStar.Printf.MkExtension_@f))
; refinement_interpretation
;;; Fact-ids: Name FStar.Printf.__proj__Extension__item___0; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (iff
     (HasTypeFuel @u0 @x1 Tm_refine_3beb8710e53474127cdc6910faff6866)
     (and
      (HasTypeFuel @u0 @x1 FStar.Printf.arg)
      ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
      (BoxBool_proj_0 (FStar.Printf.uu___is_Extension @x1))))
    :pattern ((HasTypeFuel @u0 @x1 Tm_refine_3beb8710e53474127cdc6910faff6866))
    :qid refinement_interpretation_Tm_refine_3beb8710e53474127cdc6910faff6866))
  :named refinement_interpretation_Tm_refine_3beb8710e53474127cdc6910faff6866))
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
;;; Fact-ids: Name FStar.Printf.__proj__Extension__item___0; Namespace FStar.Printf
(assert
 (! (HasType Tm_refine_3beb8710e53474127cdc6910faff6866 (Tm_type (U_succ U_zero)))
  :named refinement_kinding_Tm_refine_3beb8710e53474127cdc6910faff6866))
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
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
  (forall ((@u0 Fuel) (@x1 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Printf.Extension @x1) FStar.Printf.arg)
     (Valid (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Printf.Extension @x1))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Printf.Extension @x1) FStar.Printf.arg))
    :qid subterm_ordering_FStar.Printf.Extension))
  :named subterm_ordering_FStar.Printf.Extension))
; subterm ordering
;;; Fact-ids: Name FStar.Printf.extension; Namespace FStar.Printf; Name FStar.Printf.MkExtension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(28,4-28,15); use=FStar.Printf.fst(28,4-28,15)
  (forall ((@u0 Fuel) (@x1 Term) (@x2 Term))
   (! (implies
     (HasTypeFuel (SFuel @u0) (FStar.Printf.MkExtension @x1 @x2) FStar.Printf.extension)
     (and
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x1 (FStar.Printf.MkExtension @x1 @x2)))
      (Valid
       (Prims.precedes U_zero U_zero Prims.lex_t Prims.lex_t @x2 (FStar.Printf.MkExtension @x1 @x2)))))
    :pattern ((HasTypeFuel (SFuel @u0) (FStar.Printf.MkExtension @x1 @x2) FStar.Printf.extension))
    :qid subterm_ordering_FStar.Printf.MkExtension))
  :named subterm_ordering_FStar.Printf.MkExtension))
; free var typing
;;; Fact-ids: Name FStar.Printf.uu___is_Extension; Namespace FStar.Printf
(assert
 (! ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
  (forall ((@x0 Term))
   (! (implies
     (HasType @x0 FStar.Printf.arg)
     (HasType (FStar.Printf.uu___is_Extension @x0) Prims.bool))
    :pattern ((FStar.Printf.uu___is_Extension @x0))
    :qid typing_FStar.Printf.uu___is_Extension))
  :named typing_FStar.Printf.uu___is_Extension))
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
;;; Fact-ids: Name Prims.string; Namespace Prims
(assert
 (! (HasType Prims.string Prims.eqtype) :named typing_Prims.string))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.Bool@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.Bool@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.Char@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.Char@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.I16@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.I16@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.I32@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.I32@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.I64@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.I64@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.I8@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.I8@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.Int@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.Int@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.String@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.String@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.U16@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.U16@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.U32@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.U32@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.U64@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.U64@tok))
; typing for data constructor proxy
;;; Fact-ids: Name FStar.Printf.arg; Namespace FStar.Printf; Name FStar.Printf.Bool; Namespace FStar.Printf; Name FStar.Printf.Int; Namespace FStar.Printf; Name FStar.Printf.Char; Namespace FStar.Printf; Name FStar.Printf.String; Namespace FStar.Printf; Name FStar.Printf.U8; Namespace FStar.Printf; Name FStar.Printf.U16; Namespace FStar.Printf; Name FStar.Printf.U32; Namespace FStar.Printf; Name FStar.Printf.U64; Namespace FStar.Printf; Name FStar.Printf.I8; Namespace FStar.Printf; Name FStar.Printf.I16; Namespace FStar.Printf; Name FStar.Printf.I32; Namespace FStar.Printf; Name FStar.Printf.I64; Namespace FStar.Printf; Name FStar.Printf.Extension; Namespace FStar.Printf
(assert
 (! (HasType FStar.Printf.U8@tok FStar.Printf.arg) :named typing_tok_FStar.Printf.U8@tok))
(push) ;; push{1
(declare-fun label_1 () Bool)

; Encoding query formula : forall (projectee: _: FStar.Printf.arg{Extension? _}).
;   (* - Could not prove post-condition *) ~(Extension? projectee) ==> Prims.l_False
; Context: While encoding a query
; While typechecking the top-level declaration ‘let __proj__Extension__item___0’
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
       (HasType @x0 Tm_refine_3beb8710e53474127cdc6910faff6866)
       ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
       (not
        ;; def=FStar.Printf.fst(57,4-57,13); use=FStar.Printf.fst(57,4-57,13)
        (BoxBool_proj_0 (FStar.Printf.uu___is_Extension @x0))))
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

; QUERY ID: (FStar.Printf.__proj__Extension__item___0, 1)
; STATUS: unsat
