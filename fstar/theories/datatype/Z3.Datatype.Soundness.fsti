module Z3.Datatype.Soundness

open Z3.Ast.Syntax
open Z3.Ast.Tags
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module I = Z3.Arith.Integer.Semantics
module R = Z3.Proof.Clause
module B = Z3.Bool.TruthTable
module BS = Z3.Bool.Syntax
module Scope = Z3.Ast.Scope
module L = FStar.List.Tot
module N = Z3.Bool.NormalForm
module CS = Z3.Proof.ClausalSemantics

val lemma_recognizer_tag (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires Some? (S.find_recognizer f cs))
          (ensures f.interp == Some Z3.Datatype.Syntax.op_recognizer)


val lemma_accessor_tag (f:func_decl) (cs:list S.constructor_case)
  : Lemma (requires Some? (S.find_accessor f cs))
          (ensures f.interp == Some Z3.Datatype.Syntax.op_accessor)


val lemma_recognizer_dispatch (s:S.checked_schema) (f:func_decl)
  : Lemma (requires Some? (S.find_recognizer f s.cases))
          (ensures T.classify f == T.Other /\ I.classify f == I.Other /\
                   not (L.mem f (S.signature s)))

val lemma_accessor_dispatch (s:S.checked_schema) (f:func_decl)
  : Lemma (requires Some? (S.find_accessor f s.cases))
          (ensures T.classify f == T.Other /\ I.classify f == I.Other /\
                   not (L.mem f (S.signature s)) /\
                   S.find_recognizer f s.cases == None)

val lemma_recognizer (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (f:func_decl) (arg:expr)
  : Lemma (requires Some? (S.find_recognizer f s.cases) /\ Scope.scoped [] (App f [arg]))
          (ensures T.truth s bc eq other (App f [arg]) ==
                   V.recognize (Some?.v (S.find_recognizer f s.cases)).constructor
                     (T.evaluate s bc eq other arg))

val lemma_arguments_index (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (args:list expr) (ss:list sort) (n:nat)
  : Lemma (requires Scope.scoped_args [] args /\ sorts_match args ss /\ n < L.length ss)
          (ensures n < L.length args /\
                   n < L.length (T.evaluate_arguments s bc eq other args ss) /\
                   Scope.scoped [] (L.index args n) /\
                   get_sort (L.index args n) == L.index ss n /\
                   L.index (T.evaluate_arguments s bc eq other args ss) n ==
                     T.evaluate s bc eq other (L.index args n))


val lemma_accessor (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (f:func_decl) (g:func_decl) (args:list expr)
  : Lemma (requires Some? (S.find_accessor f s.cases) /\
                    g == (Some?.v (S.find_accessor f s.cases)).matched_case.constructor /\
                    L.mem g (S.signature s) /\ Scope.scoped [] (App f [App g args]))
          (ensures
            (let r = Some?.v (S.find_accessor f s.cases) in
             r.field < L.length args /\
             Scope.scoped [] (L.index args r.field) /\
             T.evaluate s bc eq other (App f [App g args]) ==
             T.evaluate s bc eq other (L.index args r.field)))

let rec field_equalities (xs ys:list expr) : Tot (list expr) (decreases xs) =
  match xs, ys with
  | x :: rest, y :: tail -> R.mk_eq_expr x y :: field_equalities rest tail
  | _, _ -> []

val lemma_field_equalities (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (xs ys:list expr) (ss:list sort)
  : Lemma (requires Scope.scoped_args [] xs /\ Scope.scoped_args [] ys /\
                    sorts_match xs ss /\ sorts_match ys ss)
          (ensures Scope.scoped_args [] (field_equalities xs ys) /\
                   (forall (e:expr). L.mem e (field_equalities xs ys) ==> get_sort e == bool_sort) /\
                   (T.evaluate_arguments s bc eq other xs ss ==
                    T.evaluate_arguments s bc eq other ys ss <==>
                    B.geval_args (T.truth s bc eq other) B.And (L.map B.Atom (field_equalities xs ys))))


let rewrite (s:S.checked_schema) (e:expr) : option expr =
  match e with
  | App f [condition; a; b] ->
    if T.classify f = T.Choice (get_sort a) then
      if condition = R.true_expr then Some a
      else if condition = R.false_expr || a = b then Some b
      else None
    else None
  | App f [App g args] ->
    if not (L.mem g (S.signature s)) then None
    else (match S.find_recognizer f s.cases with
      | Some c -> Some (if c.constructor = g then R.true_expr else R.false_expr)
      | None ->
        (match S.find_accessor f s.cases with
         | Some r ->
           if r.matched_case.constructor = g && r.field < L.length args
           then Some (L.index args r.field) else None
         | None -> None))
  | App f [App g xs; App h ys] ->
    if f = R.eq_decl g.range && g.range = h.range &&
       L.mem g (S.signature s) && L.mem h (S.signature s) then
      if g <> h then Some R.false_expr
      else let fields = field_equalities xs ys in
        Some (App (R.and_decl fields) fields)
    else None
  | _ -> None

val lemma_boolean_domain (es:list expr)
  : Lemma (requires forall (e:expr). L.mem e es ==> get_sort e == bool_sort)
          (ensures T.boolean_sorts (R.boolean_domain es) /\ sorts_match es (R.boolean_domain es))


val lemma_conjunction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (es:list expr)
  : Lemma (requires Scope.scoped_args [] es /\
                    (forall (e:expr). L.mem e es ==> get_sort e == bool_sort))
          (ensures T.truth s bc eq other (App (R.and_decl es) es) ==
                   B.geval_args (T.truth s bc eq other) B.And (L.map B.Atom es))

val lemma_rewrite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (e result:expr)
  : Lemma (requires Scope.scoped [] e /\ Scope.scoped [] result /\
                    get_sort e == get_sort result /\ rewrite s e == Some result)
          (ensures T.evaluate s bc eq other e == T.evaluate s bc eq other result)

let rec normalize (s:S.checked_schema) (fuel:nat) (e:expr)
  : Tot (option expr) (decreases %[fuel; e]) =
  if fuel = 0 || not (Scope.scoped [] e) then None
  else
    let next = fuel - 1 in
    let rebuilt =
      match e with
      | App f args ->
        (match normalize_args s next args with
         | Some es -> Some (App f es)
         | None -> None)
      | _ -> Some e in
    match rebuilt with
    | None -> None
    | Some source ->
      if not (Scope.scoped [] source && get_sort source = get_sort e) then None
      else
        let target = match rewrite s source with Some result -> result | None -> source in
        if not (Scope.scoped [] target && get_sort target = get_sort source) then None
        else if target = source then Some target
        else normalize s next target

and normalize_args (s:S.checked_schema) (fuel:nat) (es:list expr)
  : Tot (option (list expr)) (decreases %[fuel; es]) =
  match es with
  | [] -> Some []
  | e :: rest ->
    (match normalize s fuel e, normalize_args s fuel rest with
     | Some x, Some xs -> Some (x :: xs)
     | _, _ -> None)

val lemma_normalize (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (fuel:nat) (e result:expr)
  : Lemma (requires Scope.scoped [] e /\ normalize s fuel e == Some result)
          (ensures Scope.scoped [] result /\ get_sort result == get_sort e /\
                   T.evaluate s bc eq other e == T.evaluate s bc eq other result)


val lemma_normalize_args (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (fuel:nat) (xs ys:list expr) (ss:list sort)
  : Lemma (requires Scope.scoped_args [] xs /\ sorts_match xs ss /\
                    normalize_args s fuel xs == Some ys)
          (ensures Scope.scoped_args [] ys /\ sorts_match ys ss /\
                   T.evaluate_arguments s bc eq other xs ss == T.evaluate_arguments s bc eq other ys ss)


let recognizer_of (s:S.checked_schema) (subject:expr) (constructor:func_decl) (e:expr) : bool =
  match e with
  | App f [arg] ->
    arg = subject &&
    (match S.find_recognizer f s.cases with Some c -> c.constructor = constructor | None -> false)
  | _ -> false

let rec has_recognizer (s:S.checked_schema) (subject:expr) (constructor:func_decl) (es:list expr)
  : Tot bool (decreases es) =
  match es with
  | [] -> false
  | e :: rest -> recognizer_of s subject constructor e || has_recognizer s subject constructor rest

let rec covered (s:S.checked_schema) (subject:expr) (constructors:list func_decl) (es:list expr)
  : Tot bool (decreases constructors) =
  match constructors with
  | [] -> true
  | c :: rest -> has_recognizer s subject c es && covered s subject rest es

let rec subject_of (s:S.checked_schema) (es:list expr) : Tot (option expr) (decreases es) =
  match es with
  | [] -> None
  | App f [arg] :: rest ->
    if Some? (S.find_recognizer f s.cases) then Some arg else subject_of s rest
  | _ :: rest -> subject_of s rest

let exhaustive (s:S.checked_schema) (e:expr) : bool =
  match e with
  | App f es ->
    T.classify f = T.Nary B.Or &&
    (match subject_of s es with
     | Some subject ->
       V.datatype_sort (S.signature s) (get_sort subject) &&
       covered s subject (V.constructors_of (S.signature s) (get_sort subject)) es
     | None -> false)
  | _ -> false

val lemma_subject (s:S.checked_schema) (es:list expr)
  : Lemma (requires Scope.scoped_args [] es /\ Some? (subject_of s es))
          (ensures Scope.scoped [] (Some?.v (subject_of s es)))


val lemma_covered (s:S.checked_schema) (subject:expr)
                      (constructors:list func_decl) (es:list expr) (f:func_decl)
  : Lemma (requires covered s subject constructors es /\ L.mem f constructors)
          (ensures has_recognizer s subject f es)


val lemma_has_recognizer (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (subject:expr) (f:func_decl) (es:list expr)
  : Lemma (requires Scope.scoped [] subject /\ Scope.scoped_args [] es /\
                    V.recognize f (T.evaluate s bc eq other subject) /\
                    has_recognizer s subject f es)
          (ensures B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom es))


val lemma_exhaustive (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (e:expr)
  : Lemma (requires Scope.scoped [] e /\ exhaustive s e)
          (ensures T.truth s bc eq other e)

let selector_of (s:S.checked_schema) (constructor:func_decl)
                (subject:expr) (index:nat) (e:expr) : bool =
  match e with
  | App f [arg] ->
    arg = subject &&
    (match S.find_accessor f s.cases with
     | Some r -> r.matched_case.constructor = constructor && r.field = index
     | None -> false)
  | _ -> false

let rec selectors (s:S.checked_schema) (constructor:func_decl)
                  (subject:expr) (index:nat) (es:list expr)
  : Tot bool (decreases es) =
  match es with
  | [] -> true
  | e :: rest -> selector_of s constructor subject index e &&
                 selectors s constructor subject (index + 1) rest

(* Proof-only helpers (no statement change): the head of a selector list,
   and one step of list indexing. Each is proved in its own small query, so
   lemma_selector_index no longer has to rediscover them in its larger
   context (there it needed fuel retries on one pin after the ghost
   migration). *)
val lemma_selector_head (s:S.checked_schema) (constructor:func_decl)
                        (subject:expr) (index:nat) (e:expr) (rest:list expr)
  : Lemma (requires selectors s constructor subject index (e :: rest))
          (ensures selector_of s constructor subject index e /\
                   selectors s constructor subject (index + 1) rest)

val lemma_index_step (e:expr) (rest:list expr) (n:pos)
  : Lemma (requires n < L.length (e :: rest))
          (ensures L.index (e :: rest) n == L.index rest (n - 1))

val lemma_selector_shift (s:S.checked_schema) (constructor:func_decl) (subject:expr)
                         (index:nat) (n:pos) (e:expr)
  : Lemma (requires selector_of s constructor subject (index + 1 + (n - 1)) e)
          (ensures selector_of s constructor subject (index + n) e)

val lemma_selector_index (s:S.checked_schema) (constructor:func_decl)
                             (subject:expr) (index:nat) (es:list expr) (n:nat)
  : Lemma (requires selectors s constructor subject index es /\ n < L.length es)
          (ensures selector_of s constructor subject (index + n) (L.index es n))


val lemma_selector_value (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (constructor:func_decl) (subject:expr) (index:nat) (e:expr)
  : Lemma (requires Scope.scoped [] subject /\ Scope.scoped [] e /\
                    V.recognize constructor (T.evaluate s bc eq other subject) /\
                    selector_of s constructor subject index e)
          (ensures index < L.length (V.fields (T.evaluate s bc eq other subject)) /\
                   T.evaluate s bc eq other e ==
                   L.index (V.fields (T.evaluate s bc eq other subject)) index)

let rebuild (s:S.checked_schema) (constructor:func_decl) (subject:expr) (candidate:expr) : bool =
  match candidate with
  | App f args ->
    f = constructor && L.mem f (S.signature s) &&
    L.length args = L.length f.domain && selectors s f subject 0 args
  | _ -> false

val lemma_rebuild (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (constructor:func_decl) (subject candidate:expr)
  : Lemma (requires Scope.scoped [] subject /\ Scope.scoped [] candidate /\
                    V.recognize constructor (T.evaluate s bc eq other subject) /\
                    rebuild s constructor subject candidate)
          (ensures T.evaluate s bc eq other candidate == T.evaluate s bc eq other subject)

let reconstruction (s:S.checked_schema) (guard conclusion:expr) : bool =
  match guard, conclusion with
  | App tester [subject], App equality [a; b] ->
    equality = R.eq_decl (get_sort subject) &&
    (match S.find_recognizer tester s.cases with
     | Some c ->
       (a = subject && rebuild s c.constructor subject b) ||
       (b = subject && rebuild s c.constructor subject a)
     | None -> false)
  | _, _ -> false

val lemma_reconstruction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (guard conclusion:expr)
  : Lemma (requires Scope.scoped [] guard /\ Scope.scoped [] conclusion /\
                    reconstruction s guard conclusion /\ T.truth s bc eq other guard)
          (ensures T.truth s bc eq other conclusion)

let reconstruction_pair (s:S.checked_schema) (negative conclusion:expr) : bool =
  match negative with
  | App negation [guard] -> T.classify negation = T.Negation && reconstruction s guard conclusion
  | _ -> false

let guarded_reconstruction (s:S.checked_schema) (e:expr) : bool =
  match e with
  | App disjunction [a; b] ->
    T.classify disjunction = T.Nary B.Or &&
    (reconstruction_pair s a b || reconstruction_pair s b a)
  | _ -> false

val lemma_reconstruction_pair (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (negative conclusion:expr)
  : Lemma (requires Scope.scoped [] negative /\ Scope.scoped [] conclusion /\
                    reconstruction_pair s negative conclusion)
          (ensures T.truth s bc eq other negative || T.truth s bc eq other conclusion)

val lemma_guarded_reconstruction (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (e:expr)
  : Lemma (requires Scope.scoped [] e /\ guarded_reconstruction s e)
          (ensures T.truth s bc eq other e)

let symmetric_equality (e:expr) : bool =
  match e with
  | App f [App g [a; b]; App h [c; d]] ->
    f = R.eq_decl bool_sort && g = R.eq_decl (get_sort a) && h = g && a = d && b = c
  | _ -> false

val lemma_symmetric_equality (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (e:expr)
  : Lemma (requires Scope.scoped [] e /\ symmetric_equality e)
          (ensures T.truth s bc eq other e)

let axiom (s:S.checked_schema) (e:expr) : bool =
  symmetric_equality e || exhaustive s e || guarded_reconstruction s e

val lemma_axiom (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (e:expr)
  : Lemma (requires Scope.scoped [] e /\ axiom s e)
          (ensures T.truth s bc eq other e)

let formula (s:S.checked_schema) (axioms:bool) (e:expr) : option B.skeleton =
  if get_sort e <> bool_sort then None
  else match normalize s 64 e with
  | None -> None
  | Some result -> Some (if axioms && axiom s result then B.Bool true else T.cut 64 result)

val lemma_formula (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (axioms:bool) (e:expr) (f:B.skeleton)
  : Lemma (requires Scope.scoped [] e /\ formula s axioms e == Some f)
          (ensures B.geval (T.truth s bc eq other) f == T.truth s bc eq other e)

let rec formulas (s:S.checked_schema) (es:list expr) : Tot (option (list B.skeleton)) (decreases es) =
  match es with
  | [] -> Some []
  | e :: rest ->
    (match formula s false e, formulas s rest with
     | Some f, Some fs -> Some (f :: fs)
     | _, _ -> None)

val lemma_formulas (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (es:list expr) (fs:list B.skeleton)
  : Lemma (requires Scope.scoped_args [] es /\ formulas s es == Some fs)
          (ensures B.geval_args (T.truth s bc eq other) B.And fs == T.truths s bc eq other es)


let rec context_budget (fuel:nat) (f:B.skeleton)
  : Tot (option nat) (decreases f) =
  if fuel = 0 then None
  else match f with
  | B.Atom _ | B.Bool _ -> Some (fuel - 1)
  | B.Not a -> context_budget (fuel - 1) a
  | B.Eq a b | B.Implies a b ->
    (match context_budget (fuel - 1) a with
     | None -> None
     | Some remaining -> context_budget remaining b)
  | B.Nary _ args -> context_args_budget (fuel - 1) args

and context_args_budget (fuel:nat) (args:list B.skeleton)
  : Tot (option nat) (decreases args) =
  match args with
  | [] -> Some fuel
  | a :: rest ->
    (match context_budget fuel a with
     | None -> None
     | Some remaining -> context_args_budget remaining rest)

let shape_equivalence (f:B.skeleton) : bool =
  match f with
  | B.Eq a b -> N.shape_equal 32 (N.normalize false a) (N.normalize false b)
  | _ -> false

let propositional_core (bounded_context:bool) (f:B.skeleton) : bool =
  if shape_equivalence f then true else
  let simplified = N.normalize false f in
  if simplified = B.Bool true then true
  else if N.clause_tautology simplified then true
  (* Bound repeated contextual traversals, not the number of distinct atoms. *)
  else if (not bounded_context || Some? (context_budget 256 f)) &&
          N.equivalent f (B.Bool true) then true
  else
    let atoms = B.unique (B.support simplified) in
    (* `if`, not `&&`: F*'s normalizer reduces both operands of `&&`, so a
       normalized check of a formula over more than 12 atoms would still
       enumerate all its rows; the executable result is the same. *)
    if L.length atoms <= 12 then B.check_rows atoms (fun _ -> false) simplified (B.Bool true) else false

val lemma_propositional_core (rho:expr -> bool) (bounded_context:bool) (f:B.skeleton)
  : Lemma (requires propositional_core bounded_context f) (ensures B.eval rho f)

let propositional (f:B.skeleton) : bool = propositional_core false f

val lemma_propositional (rho:expr -> bool) (f:B.skeleton)
  : Lemma (requires propositional f) (ensures B.eval rho f)

let bounded_propositional (f:B.skeleton) : bool = propositional_core true f

val lemma_bounded_propositional (rho:expr -> bool) (f:B.skeleton)
  : Lemma (requires bounded_propositional f) (ensures B.eval rho f)

val lemma_propositional_core_g (sigma:expr -> GTot bool) (bounded_context:bool) (f:B.skeleton)
  : Lemma (requires propositional_core bounded_context f) (ensures B.geval sigma f)

val lemma_propositional_g (sigma:expr -> GTot bool) (f:B.skeleton)
  : Lemma (requires propositional f) (ensures B.geval sigma f)

val lemma_bounded_propositional_g (sigma:expr -> GTot bool) (f:B.skeleton)
  : Lemma (requires bounded_propositional f) (ensures B.geval sigma f)

val lemma_true_member (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (facts:list expr) (e:expr)
  : Lemma (requires T.truths s bc eq other facts /\ L.mem e facts)
          (ensures T.truth s bc eq other e)


let literals (e:expr) : list expr =
  if e = R.false_expr then []
  else match e with
  | App f es -> if T.classify f = T.Nary B.Or then es else [e]
  | _ -> [e]

let eliminated (units:list expr) (e:expr) : bool =
  L.mem (R.mk_not_expr e) units ||
  (match e with
   | App f [a] -> T.classify f = T.Negation && L.mem a units
   | _ -> false)

let rec resolved (units:list expr) (conclusion:expr) (clause:list expr)
  : Tot bool (decreases clause) =
  match clause with
  | [] -> true
  | e :: rest ->
    (eliminated units e || e = conclusion || L.mem e (literals conclusion)) &&
    resolved units conclusion rest

let simple_consequence (facts:list expr) (conclusion:expr) : bool =
  L.mem conclusion facts ||
  (match facts with
   | [a; App f [source; target]] ->
     a = source && conclusion = target &&
     (T.classify f = T.Equality bool_sort || T.classify f = T.Implication)
   | _ -> false) ||
  (match facts with
   | [] -> false
   | c :: units -> resolved units conclusion (literals c))

val lemma_literals (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (e:expr)
  : Lemma (requires Scope.scoped [] e /\ get_sort e == bool_sort)
          (ensures B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom (literals e)) ==
                   T.truth s bc eq other e)

val lemma_eliminated (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (units:list expr) (e:expr)
  : Lemma (requires T.truths s bc eq other units /\ eliminated units e /\ T.truth s bc eq other e)
          (ensures False)

val lemma_clausal_disjunction (rho:CS.valuation) (es:list expr)
  : Lemma (CS.clause_holds rho es == B.geval_args rho B.Or (L.map B.Atom es))


val lemma_literal_member (rho:expr -> GTot bool) (es:list expr) (e:expr)
  : Lemma (requires L.mem e es /\ rho e)
          (ensures B.geval_args rho B.Or (L.map B.Atom es))

val lemma_resolved (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (units:list expr) (conclusion:expr) (clause:list expr)
  : Lemma (requires T.truths s bc eq other units /\ Scope.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ resolved units conclusion clause /\
                    B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom clause))
          (ensures T.truth s bc eq other conclusion)

val lemma_simple_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ Scope.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ simple_consequence facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let rec shared_boundaries (depth:nat) (es:list expr) : Tot (list expr) (decreases es) =
  match es with
  | [] -> []
  | e :: rest ->
    L.append (B.intersect (BS.boolean_nodes depth e) (BS.boolean_nodes_args depth rest))
      (shared_boundaries depth rest)

let reflection_boundaries (depth:nat) (facts:list expr) (conclusion:expr) : list expr =
  let common = shared_boundaries depth (conclusion :: facts) in
  B.unique (L.append common
    (match conclusion with
     | App f [a; b] ->
       if T.classify f = T.Equality bool_sort then
         B.intersect (BS.boolean_nodes depth a) (BS.boolean_nodes depth b)
       else []
     | _ -> []))

let boolean_consequence_at (depth:nat) (facts:list expr) (conclusion:expr) : bool =
  let premise = App (R.and_decl facts) facts in
  let boundaries = reflection_boundaries depth facts conclusion in
  propositional (B.Implies (T.cut_with_boundaries boundaries depth premise)
                          (T.cut_with_boundaries boundaries depth conclusion))

let boolean_consequence (facts:list expr) (conclusion:expr) : bool =
  boolean_consequence_at 2 facts conclusion ||
  boolean_consequence_at 4 facts conclusion ||
  boolean_consequence_at 8 facts conclusion

val lemma_boolean_consequence_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (depth:nat) (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ Scope.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ boolean_consequence_at depth facts conclusion)
          (ensures T.truth s bc eq other conclusion)

val lemma_boolean_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ Scope.scoped [] conclusion /\
                    get_sort conclusion == bool_sort /\ boolean_consequence facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let rec reconstruction_from (s:S.checked_schema) (facts:list expr) (conclusion:expr)
  : Tot bool (decreases facts) =
  match facts with
  | [] -> false
  | f :: rest -> reconstruction s f conclusion || reconstruction_from s rest conclusion

val lemma_reconstruction_from (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                  (facts:list expr) (conclusion:expr)
  : Lemma (requires Scope.scoped_args [] facts /\ Scope.scoped [] conclusion /\
                    T.truths s bc eq other facts /\ reconstruction_from s facts conclusion)
          (ensures T.truth s bc eq other conclusion)


let rec excluded_atoms (facts:list expr) : Tot (list expr) (decreases facts) =
  match facts with
  | [] -> []
  | App f [a] :: rest ->
    if T.classify f = T.Negation then a :: excluded_atoms rest else excluded_atoms rest
  | _ :: rest -> excluded_atoms rest

let exclusion_clause (facts:list expr) (conclusion:expr) : expr =
  let es = conclusion :: excluded_atoms facts in
  App (R.or_decl es) es

let exhaustiveness_from (s:S.checked_schema) (facts:list expr) (conclusion:expr) : bool =
  match conclusion with
  | App f [_] ->
    Some? (S.find_recognizer f s.cases) &&
    Scope.scoped [] (exclusion_clause facts conclusion) && exhaustive s (exclusion_clause facts conclusion)
  | _ -> false

val lemma_excluded_atoms (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (facts:list expr)
  : Lemma (requires T.truths s bc eq other facts)
          (ensures not (B.geval_args (T.truth s bc eq other) B.Or (L.map B.Atom (excluded_atoms facts))))


val lemma_exhaustiveness_from (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ exhaustiveness_from s facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let transport_exclusion (s:S.checked_schema) (equation fact:expr) : option expr =
  match equation, fact with
  | App equality [a; b], App negation [App recognizer [subject]] ->
    if equality = R.eq_decl (get_sort a) && T.classify negation = T.Negation &&
       Some? (S.find_recognizer recognizer s.cases) && (subject = a || subject = b) then
      let target = if subject = a then b else a in
      let result = App negation [App recognizer [target]] in
      if Scope.scoped [] result then Some result else None
    else None
  | _, _ -> None

val lemma_transport_exclusion (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (equation fact result:expr)
  : Lemma (requires T.truth s bc eq other equation /\ T.truth s bc eq other fact /\
                    transport_exclusion s equation fact == Some result)
          (ensures T.truth s bc eq other result)

let rec transport_exclusions (s:S.checked_schema) (equation:expr) (facts:list expr)
  : Tot (list expr) (decreases facts) =
  match facts with
  | [] -> []
  | fact :: rest ->
    let tail = transport_exclusions s equation rest in
    match transport_exclusion s equation fact with
    | Some result -> result :: tail
    | None -> tail

val lemma_transport_exclusions (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                   (equation:expr) (facts:list expr)
  : Lemma (requires T.truth s bc eq other equation /\ T.truths s bc eq other facts)
          (ensures T.truths s bc eq other (transport_exclusions s equation facts))


let rec equality_exclusions (s:S.checked_schema) (equations facts:list expr)
  : Tot (list expr) (decreases equations) =
  match equations with
  | [] -> facts
  | equation :: rest ->
    L.append (transport_exclusions s equation facts) (equality_exclusions s rest facts)

val lemma_truths_append (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                            (xs ys:list expr)
  : Lemma (requires T.truths s bc eq other xs /\ T.truths s bc eq other ys)
          (ensures T.truths s bc eq other (L.append xs ys))


val lemma_equality_exclusions (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (equations facts:list expr)
  : Lemma (requires T.truths s bc eq other equations /\ T.truths s bc eq other facts)
          (ensures T.truths s bc eq other (equality_exclusions s equations facts))


let normalized_consequence (s:S.checked_schema) (facts:list expr) (conclusion:expr) : bool =
  match formulas s facts, formula s true conclusion with
  | Some fs, Some c -> propositional (B.Implies (B.Nary B.And fs) c)
  | _, _ -> false

val lemma_normalized_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                 (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ Scope.scoped_args [] facts /\
                    Scope.scoped [] conclusion /\ normalized_consequence s facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let equality_consequence (s:S.checked_schema) (facts:list expr) (conclusion:expr) : bool =
  let expanded = equality_exclusions s facts facts in
  Scope.scoped_args [] expanded &&
  (exhaustiveness_from s expanded conclusion || normalized_consequence s expanded conclusion)

val lemma_equality_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ Scope.scoped [] conclusion /\
                    equality_consequence s facts conclusion)
          (ensures T.truth s bc eq other conclusion)

let consequence (s:S.checked_schema) (facts:list expr) (conclusion:expr) : bool =
  Scope.scoped_args [] facts && Scope.scoped [] conclusion && get_sort conclusion = bool_sort &&
  (axiom s conclusion || simple_consequence facts conclusion || boolean_consequence facts conclusion ||
   reconstruction_from s facts conclusion || exhaustiveness_from s facts conclusion ||
   normalized_consequence s facts conclusion || equality_consequence s facts conclusion)

val lemma_consequence (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (facts:list expr) (conclusion:expr)
  : Lemma (requires T.truths s bc eq other facts /\ consequence s facts conclusion)
          (ensures T.truth s bc eq other conclusion)
