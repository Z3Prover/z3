(*
   theories/quantifier/Z3.Quantifier.NnfReplay.fst

   Local replay of the negation-normal-form certificates that Z3's NNF
   converter (src/ast/normal_forms/nnf.cpp) attaches to `nnf-neg` and
   `nnf-pos` proof nodes, for the Sorted route (Z3.Proof.Checker), with a
   soundness theorem in the Sorted semantics (Z3.Semantics.Core) whose only
   model hypotheses are the universal and existential quantifier laws
   (Q.forall_model, E.exists_model). Z3.Document.Soundness derives both from
   R1 of one inhabited typed root model; nothing here assumes a cache or a
   body fact.

   Certificate protocol (the existing native marshalling, unchanged; see
   Z3.Native.Proof.marshal_binder): the node's premises are empty and its
   rule is `QuantifierIntroduction c`. The entries of `c` are the proof
   steps below the node, premises first; an entry built from a binder rule
   whose only premise is `proof-bind` records the binder sorts and has the
   body proof (an OPEN proof) as its premise. The certificate is replayed
   only when its ROOT entry is `nnf-neg` or `nnf-pos` (an NNF certificate)
   or `quant-intro` (a scoped rewrite certificate, below); every other
   certificate keeps the previous treatment.

   Scoped rewrite certificates (quant-intro root, Z3 rewriter_def.h
   proof-bind/quant-intro). Under such a root, and ONLY there, two more
   entry kinds are replayed (an NNF certificate is replayed exactly as
   before):
     quant-intro (sorts bs, premise [j]):
                    `(Q bs. A) ~ (Q bs. B)` with Q forall or exists on BOTH
                    sides, both binder lists equal to bs, Boolean bodies,
                    and j concluding `A ~ B` (read at `L.rev bs @ scope`):
                    the positive quantifier step of the calculus below;
     rewrite (no sorts, no premise):
     `l ~ r` accepted only by an executable local check
     that makes it true at EVERY typed environment of every
     scope where both sides are typed: the typed Int
                    equivalence Z3.Arith.Soundness.equivalent (linear
                    normal forms over the Int carrier; opaque Int-valued
                    terms are atoms); one of the three ITE laws of
                    bool_rewriter::mk_ite_core at EVERY result sort (Bool,
                    Int, Real, uninterpreted, datatype, array), with one
                    canonical `ite` declaration (T.classify = Choice s,
                    i.e. exactly T.ite_decl s) on both sides and on the
                    nested ite, canonical not/or/and, and conditions and
                    branches compared by exact identity:
                      (ite (not c) x y) ~ (ite c y x), also oriented
                        (ite c x y) ~ (ite (not c) y x);
                      (ite c1 x (ite c2 x y)) ~ (ite (or c1 c2) x y);
                      (ite c1 (ite c2 x y) y) ~ (ite (and c1 c2) x y),
                      and the fused complement form
                      (ite (not a) (ite c2 x y) y) ~ (ite (or a (not c2)) y x);
                    where the `or`/`and` is binary or flattened one level
                    (its operands are the operands of c1 followed by those
                    of c2, each opened only if it is the same canonical
                    connective, as the producer's mk_and builds it); their
                    meaning is the choice the Sorted semantics already
                    gives every `ite` (lemma_ite_rewritten_at), never the
                    values of the branches, so a Real or other theory
                    subterm stays an opaque operand; at Int, a permutation
                    and regrouping of the factors of nested canonical Int
                    products (product_permuted: a node is opened only when
                    its declaration is Z3.Arith.Integer.Semantics's `Calculate Mul`;
                    every other expression, numerals included, is one
                    factor; equal factor multisets by exact identity, at
                    most 64 factors per side), true by the integer product
                    the Sorted semantics gives `*` (lemma_product_permuted_at);
                    for Boolean sides, a
                    regrouping of nested canonical and/or (equal operand
                    lists, or, for at most 12 operands per side, lists
                    included in each other; operands compared by exact
                    identity); or the
                    propositional equivalence of the Boolean cuts (T.cut
                    64, else the coarser T.cut 2, decided by
                    Z3.Datatype.Soundness.bounded_propositional, the check the
                    Sorted route uses for top-level rewrites; atoms are
                    compared syntactically, so a de Bruijn index is read at
                    the one scope of the step).
     elim-unused (no sorts, no premise):
                    `(Q bs. body) ~ e` (ast_manager::mk_elim_unused_vars
                    exports iff(q, e)) with Q forall or exists, accepted
                    only when e is z3's elim_unused_vars result recomputed
                    from the left side: the same quantifier over the used
                    binders in order with the body renumbered, or the bare
                    renumbered body when no binder is used (at most 64
                    binders, both sides shallow). True at every typed
                    environment of every scope where both sides are typed
                    (lemma_unused_eliminated_at): a removed binder ranges
                    over a carrier the interpretation itself inhabits (the
                    value of a nullary symbol), so no hypothesis is added.
     der (no sorts, no premise):
                    `(forall bs. (or l1 .. ln)) ~ (forall bs. b')` (der.cpp
                    reduce1, ast_manager::mk_der exports iff(q, e)) with one
                    eliminated binder: the literals are read in the order of
                    z3's flatten_or, which reduce1 applies to the body (ln
                    l1 .. ln-1 when no literal is itself opened), or in
                    source order; li is the first literal `(not (= x t))`
                    or `(not (= t x))` with x a binder of bs not occurring
                    in t, and b' is the disjunction of the other literals in
                    that order (ast_util mk_or: false, the single literal,
                    or the canonical `or`) with x replaced by t lifted under
                    nested binders; the binder list is kept (elim-unused
                    drops x in a separate step). True at every typed
                    environment of every scope where both sides are typed
                    (lemma_der_at), from the universal law alone: the
                    witness for x is t's own value, no carrier is assumed
                    inhabited, and both orders have the truth of the
                    source disjunction (lemma_flat_order).
     pull-quant (no sorts, no premise):
                    `e ~ q` (pull_quant.cpp, ast_manager::mk_pull_quant
                    exports iff(e, q)): either e is a canonical and/or with
                    exactly one forall/exists child (Q bs. b) and q is
                    (Q bs. (op c1' .. b .. cn')) with every other child
                    lifted over bs (pulled), or e is a nested forall and q
                    its flattening (Z3.Quantifier.Semantics.flatten); at most 64
                    pulled binders, both sides shallow. True at every typed
                    environment of every scope where both sides are typed
                    (lemma_pull_ok_at): forall under `and` and exists under
                    `or` read the inhabited carriers of the interpretation
                    (inhabitant_of), the other cases and the flattening
                    need none. Top-level pull-quant nodes keep the existing
                    closed flattening check (SP.quantifier_flattening).
   With `refl`, `trans` and `monotonicity` these replay the body proofs of
   a quant-intro root; nothing is read from the rule names alone.

   Judgments. Every replayed entry concludes `l ~ r` (or `l = r`): the
   values of l and r are equal. A NEGATIVE step `nnf-neg` concludes
   `(not s) ~ t`: its target t is equivalent to the negation of its source
   s. A POSITIVE step `nnf-pos` concludes `s ~ t`. The polarity of a child
   is a fixed function of the source connective and the child position
   (the process_ functions of nnf.cpp), and a child fact is
     P(c, r):  `c ~ r`                                  (positive child)
     N(c, r):  `(not c) ~ r`, or the skip `r ~ r` with r = mk_not(c)
               (ast_util.cpp mk_not: (not x) -> x, true -> false,
               false -> true, otherwise (not c))        (negative child)
   Operators are identified only by the canonical classifier
   `Z3.Semantics.Core.classify` (name, domain, range, interpretation and
   parameters), never by name alone.

   The local rules (pol = true for nnf-pos, false for nnf-neg; Q = P if
   pol else N; children in the producer's order):
     and/or(c1..cn)  -> pol: same op, else dual op over (t1..tn);  Q(ci,ti)
     not(x)          -> t;                       [Q'(x,t)] with Q' = N if pol else P
     =>(a,b)         -> pol: (or na' b'), else (and a' b');  [Q'(a,_), Q(b,b')]
     ite(c,x,y):Bool -> (and (or nc' x') (or c' y'));  [P(c,c'), N(c,nc'), Q(x,x'), Q(y,y')]
     =(a,b):Bool / xor(a,b) -> with E = (pol for =, not pol for xor):
                        E: (and (or na' b') (or a' nb')), else (and (or a' b') (or na' nb'))
                        [P(a,a'), N(a,na'), P(b,b'), N(b,nb')]
     Q bs. A (forall/exists, sorts = bs)
                     -> pol: Q bs. B, else (dual Q) bs. B;  [Q(A,B) at L.rev bs @ scope]
   plus `refl`, `trans` (two premises, middle terms equal), `monotonicity`
   (same declaration; premises match the changed arguments in order, every
   premise consumed) and `sk`: a closed Skolem step `a ~ b` whose equation
   `(= a b)` is one of the node's assertions, or an OPEN (dependent) Skolem
   step whose universal closure `(forall cb. (= a b))` is one of them and
   whose dependencies are typed at every scope the guard assigns it. On the
   epsilon route those assertions include the choice equations of the
   certified epsilon context (Z3.Proof.Checker.epsilon_context) and the
   closures of the certified dependent context
   (Z3.Proof.Checker.dependent_context, Z3.Quantifier.DependentSkolem), so an inner
   Skolem step is accepted only when its definition passed the eligibility,
   ordering and freshness gates, and it is TRUE only in the choice extension
   of the model (one joint choice per argument tuple for a dependent step),
   which is where the epsilon theorem evaluates the document. An open step
   is read at its scope through the closure by coincidence
   (lemma_closure_edge). Every other entry kind (apply-def, labels, lambda,
   the hnf.cpp variant whose body is not the negation of its source, ...,
   and `rewrite`/`quant-intro` under an NNF root) leaves the node PENDING.

   Scopes. The existing guard (Z3.Proof.BinderScope.binder_scopes /
   scope_entries_checked, Z3.Proof.BinderScopeSoundness) assigns every entry the scopes at
   which the root uses it: the root at `[]`, the premise of an entry with
   sorts bs used at S at `L.rev bs @ S` (`Var 0` is the last binder). The
   replay runs the guard FIRST and checks the local rule of every entry that
   has a scope; entries the root does not use are ignored. The invariant is

     for every entry k and every scope S assigned to k, the judgment of k
     holds at S for EVERY typed environment of S,

   proved entry by entry from the premises' invariant at their assigned
   scopes; a quantifier step reads its body ONLY at the extensions
   `V.extend S (L.rev bs) vs rho`. Nothing is assumed for an environment of
   another scope.

   Resources. Every walk is a loop (self tail call). The guard keeps its own
   bounds. The replay charges one budget of `BG.binder_work_limit n` units
   (the guard's per-entry unit) before it compares terms: the node count of
   each used entry formula (counted by an explicit worklist), the counts of
   its premises' formulas at every use (a premise shared by m users is
   charged m times, so the comparisons stay linear in the budget), and one
   unit per assertion for each `sk` step. A `rewrite` leaf is decided only
   after its formula's node count is charged, so its local check reads a
   tree of at most the remaining budget. The regrouping and the ITE laws
   are linear in that charge: each operand walk pops at most 4096 stack
   entries (else refused) and pushes every argument of an opened
   connective once; a depth walk (at most 2^20 pops per side) admits only
   sides of depth at most 4096; equal operand lists, ITE conditions and
   branches are compared once (at most the smaller side's nodes); the
   order-free inclusion runs only for at most 12 operands per side, so it
   makes at most 2 * 12 * 12 operand comparisons, together at most 12
   times the charged size. Operands are compared by the kernel's
   structural equality (exact declarations, sorts and arguments), never by
   native ids, and never more than 4096 levels deep. The node charge does
   not count the bytes of declaration names; those comparisons are bounded
   by the leaf's own bytes (12 times on the order-free path).
   The Int factor permutation walks each side with at most 4096 pops and
   stops at the 65th factor; it reads a declaration's argument and domain
   lists only after its tags name a canonical product, and then at most 65
   elements of each (a longer candidate is refused). Both sides are
   shallow before any comparison, and the multiset check removes each left
   factor from the right list, so it makes at most 64 * 64 factor
   comparisons, together at most 64 times the charged size of the right
   side. As above, the node charge does not count declaration-name bytes
   or sort lists; those comparisons are bounded by the leaf's own bytes
   (64 times), not by the charge.
   The binder rules (elim-unused, der) admit at most 64 binders and, for der,
   at most 4096 literals; both sides must be shallow, so every recursive
   walk (occurrences, renumbering, substitution) descends at most 4096
   levels; argument lists are walked by tail-recursive loops; the
   occurrence marks cost one walk of the body per binder, and the final
   comparison is the kernel's structural equality of the recomputed and
   the given side.
   The other checks (existing Sorted-route code, not one of the loops above)
   are not themselves linear in the charge: the Int equivalence reads at
   most 256 nodes per side, and each of the (at most two) bounded
   propositional checks normalizes cut trees of at most the charged size
   and enumerates a truth table only up to 12 atoms (4096 rows of the
   simplified formula). This is the bounded form of the check the Sorted
   route already applies, uncharged, to a top-level step of the same size.
   An exhausted budget leaves the node PENDING. Premise ids that are not
   earlier entries (forward, self or negative references) make the
   certificate MALFORMED, which the Sorted route reports as a rejected
   proof entry, not as a pending obligation (for an NNF and a quant-intro
   root alike).

   Real leaves. `replay_with real` takes a Real gate from its caller:
   Z3.Proof.Checker passes `Z3.Arith.Real.Semantics.real_primitive` of its checked schema
   (Real is not a datatype sort there), and `replay` is `replay_with false`.
   Under the gate, a `rewrite` leaf the checks above refuse is replayed when
   `Z3.Arith.Real.Linear.real_equivalent` decides it (at most 256 nodes per
   side): linear Real and Int-with-to_real renormalization, comparison
   orientation and strictness, binary Real product commutation, and Real
   equations (the same, opposite or proportional difference polynomial; an
   equation of constants decided as true or false). Its lemma
   requires `real ==> Z3.Arith.Real.Semantics.real_model` of the same Sorted
   interpretation (which contains the gate), so the flag alone proves
   nothing. The ITE laws do not read the gate.
*)
module Z3.Quantifier.NnfReplay

open Z3.Ast.Syntax
open FStar.List.Tot
module U = Z3.Proof.Syntax
module BG = Z3.Proof.BinderScope
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module Q = Z3.Quantifier.Semantics
module E = Z3.Quantifier.SkolemSoundness
module D = Z3.Definition.Syntax
module R = Z3.Proof.Clause
module B = Z3.Bool.TruthTable
module I = Z3.Proof.Index
module BS = Z3.Proof.BinderScopeSoundness
module L = FStar.List.Tot
module SK = Z3.Quantifier.Skolem
module DS = Z3.Quantifier.DependentSkolem
module AR = Z3.Arith.Soundness
module DT = Z3.Datatype.Soundness
module RL = Z3.Arith.Real.Semantics
module LIN = Z3.Arith.Real.Linear
module SI = Z3.Arith.Integer.Semantics
module SA = Z3.Array.Soundness
module LA = Z3.Arith.Linear.Syntax
module RW = Z3.Arith.Syntax
module LP = FStar.List.Tot.Properties
module BRW = Z3.Bool.Rewrite
module Distinct = Z3.Proof.Distinct
module AS = Z3.Array.Syntax
module CR = Z3.Proof.ConditionalRewrite

(* ---------------------------------------------------------------------- *)
(* 1. The local rules (executable)                                          *)
(* ---------------------------------------------------------------------- *)

(* `l ~ r` and `l = r` both state equal values; the sides have one sort. *)
let edge (j:U.judgment) : option (expr & expr) =
  match j with
  | U.Equal a b | U.Observational a b -> if get_sort a = get_sort b then Some (a, b) else None
  | U.Holds _ -> None

(* `n` is the canonical negation of `c`. *)
let negation_of (c n:expr) : bool =
  match n with
  | App f [x] -> T.classify f = T.Negation && x = c
  | _ -> false

let constant_of (e:expr) (b:bool) : bool =
  match e with
  | App f [] -> T.classify f = T.Constant b
  | _ -> false

(* The producer's skip result for a negatively visited child c:
   r = mk_not(c), so that `r ~ r` is a negative child fact. *)
let skip_negation (c r:expr) : bool =
  negation_of c r || negation_of r c ||
  (constant_of c true && constant_of r false) || (constant_of c false && constant_of r true)

let positive (c r:expr) (j:U.judgment) : bool = edge j = Some (c, r)

let negative (c r:expr) (j:U.judgment) : bool =
  match edge j with
  | Some (l, r') -> r' = r && (negation_of c l || (l = r && skip_negation c r))
  | None -> false

let child (pol:bool) (c r:expr) (j:U.judgment) : bool =
  if pol then positive c r j else negative c r j

let dual_op (op:B.nary_op) : B.nary_op =
  match op with B.And -> B.Or | B.Or -> B.And | B.Xor -> B.Xor

let dual_kind (k:quantifier_kind) : quantifier_kind =
  match k with Forall_k -> Exists_k | Exists_k -> Forall_k | Lambda_k -> Lambda_k

let rec children_ok (pol:bool) (cs ts:list expr) (facts:list U.judgment) : Tot bool (decreases cs) =
  match cs, ts, facts with
  | [], [], [] -> true
  | c :: cs', t :: ts', j :: js -> if child pol c t j then children_ok pol cs' ts' js else false
  | _, _, _ -> false

(* t = (and (or x1 y1) (or x2 y2)) over canonical and/or. *)
let and_of_ors (t:expr) : option (expr & expr & expr & expr) =
  match t with
  | App a [App o1 [x1; y1]; App o2 [x2; y2]] ->
    if T.classify a = T.Nary B.And && T.classify o1 = T.Nary B.Or && T.classify o2 = T.Nary B.Or
    then Some (x1, y1, x2, y2) else None
  | _ -> None

let ite_ok (pol:bool) (c x y t:expr) (facts:list U.judgment) : bool =
  match and_of_ors t, facts with
  | Some (nc', x', c', y'), [jc; jn; jx; jy] ->
    positive c c' jc && negative c nc' jn && child pol x x' jx && child pol y y' jy
  | _, _ -> false

(* `equivalence`: t states a <=> b, else t states a xor b. *)
let iff_ok (equivalence:bool) (a b t:expr) (facts:list U.judgment) : bool =
  match and_of_ors t, facts with
  | Some (x1, y1, x2, y2), [ja; jna; jb; jnb] ->
    positive b y1 jb && negative b y2 jnb &&
    (if equivalence then negative a x1 jna && positive a x2 ja
     else positive a x1 ja && negative a x2 jna)
  | _, _ -> false

let implies_ok (pol:bool) (a b t:expr) (facts:list U.judgment) : bool =
  match t, facts with
  | App g [a'; b'], [ja; jb] ->
    T.classify g = T.Nary (if pol then B.Or else B.And) && child (not pol) a a' ja && child pol b b' jb
  | _, _ -> false

let boolean_ok (pol:bool) (src t:expr) (facts:list U.judgment) : bool =
  match src with
  | App f args ->
    (match T.classify f, args with
     | T.Nary B.Xor, [a; b] -> iff_ok (not pol) a b t facts
     | T.Nary op, _ ->
       op <> B.Xor &&
       (match t with
        | App g ts -> T.classify g = T.Nary (if pol then op else dual_op op) && children_ok pol args ts facts
        | _ -> false)
     | T.Negation, [x] -> (match facts with [j] -> child (not pol) x t j | _ -> false)
     | T.Implication, [a; b] -> implies_ok pol a b t facts
     | T.Choice s, [c; x; y] -> s = bool_sort && ite_ok pol c x y t facts
     | T.Equality s, [a; b] -> s = bool_sort && iff_ok pol a b t facts
     | _, _ -> false)
  | _ -> false

let quantifier_ok (pol:bool) (sorts:list sort) (src t:expr) (facts:list U.judgment) : bool =
  match src, t, facts with
  | Quantifier k bs s a, Quantifier k' bs' s' b, [j] ->
    (k = Forall_k || k = Exists_k) && k' = (if pol then k else dual_kind k) &&
    bs = sorts && bs' = sorts && s = bool_sort && s' = bool_sort && child pol a b j
  | _, _, _ -> false

let nnf_ok (pol:bool) (sorts:option (list sort)) (src t:expr) (facts:list U.judgment) : bool =
  match sorts with
  | Some bs -> quantifier_ok pol bs src t facts
  | None -> boolean_ok pol src t facts

(* Congruence: the premises match the changed arguments in order, and every
   premise is consumed. *)
let rec arguments_ok (xs ys:list expr) (facts:list U.judgment) : Tot bool (decreases xs) =
  match xs, ys with
  | [], [] -> Nil? facts
  | x :: xs', y :: ys' ->
    (match facts with
     | j :: js ->
       if edge j = Some (x, y) then arguments_ok xs' ys' js
       else if x = y then arguments_ok xs' ys' facts else false
     | [] -> if x = y then arguments_ok xs' ys' [] else false)
  | _, _ -> false

(* The binder list of an assertion that is the universal closure
   (forall cb. (= lhs rhs)) of an open equation: on the epsilon route, the
   closure of a dependent Skolem step of the certified dependent context
   (Z3.Proof.Checker.dependent_context, Z3.Quantifier.DependentSkolem.closure). *)
let rec find_closure (lhs rhs:expr) (es:list expr) : Tot (option (list sort)) (decreases es) =
  match es with
  | [] -> None
  | a :: rest ->
    (match a with
     | Quantifier Forall_k cb s body ->
       if s = bool_sort && body = R.mk_eq_expr lhs rhs then Some cb else find_closure lhs rhs rest
     | _ -> find_closure lhs rhs rest)

let rec prepend (xs acc:list expr) : Tot (list expr) (decreases xs) =
  match xs with [] -> acc | x :: rest -> prepend rest (x :: acc)

(* The operands of the nested canonical connective `op` (and, or) at the top
   of an expression, left to right. An application whose operator classifies
   as `op` (T.classify: the name, a Boolean domain and range, the
   interpretation and no parameters) is opened; every other expression (an
   atom, a negation, a quantifier, a look-alike `or` with another
   declaration, the other connective) is an operand, compared later by exact
   identity. A loop over an explicit stack: an opened argument list is pushed
   reversed, so the operands are reached right to left and consed onto `acc`
   in order. At most `fuel` pops; a longer walk is refused (None). *)
let rec operands_within (op:B.nary_op) (fuel:nat) (pending acc:list expr)
  : Tot (option (list expr)) (decreases fuel) =
  match pending with
  | [] -> Some acc
  | e :: rest ->
    if fuel = 0 then None
    else match e with
      | App f args ->
        if T.classify f = T.Nary op then operands_within op (fuel - 1) (prepend args rest) acc
        else operands_within op (fuel - 1) rest (e :: acc)
      | _ -> operands_within op (fuel - 1) rest (e :: acc)

let operands (op:B.nary_op) (e:expr) : option (list expr) = operands_within op 4096 [e] []

let rec at_most (n:nat) (xs:list expr) : Tot bool (decreases xs) =
  match xs with
  | [] -> true
  | _ :: rest -> if n = 0 then false else at_most (n - 1) rest

(* Every element of xs is an element of ys (exact identity). *)
let rec included (xs ys:list expr) : Tot bool (decreases xs) =
  match xs with
  | [] -> true
  | x :: rest -> if L.mem x ys then included rest ys else false

let rec depths_at (d:nat) (xs:list expr) (acc:list (expr & nat)) : Tot (list (expr & nat)) (decreases xs) =
  match xs with [] -> acc | x :: rest -> depths_at d rest ((x, d) :: acc)

(* Every node of the pending expressions lies at most `limit` levels below
   its root, found within at most `fuel` pops (otherwise false); a loop
   over an explicit stack. The regrouping admits only sides of depth at
   most 4096 (and at most 2^20 tree nodes), so the structural comparisons
   of its operands (recursive in the generated C equality, iterative in
   OCaml) never descend more than 4096 levels, also for distinct deep
   operands that pointer equality cannot short-circuit; deeper or larger
   sides are refused. *)
let rec shallow_within (limit fuel:nat) (pending:list (expr & nat)) : Tot bool (decreases fuel) =
  match pending with
  | [] -> true
  | (e, d) :: rest ->
    if fuel = 0 || d > limit then false
    else match e with
      | App _ args -> shallow_within limit (fuel - 1) (depths_at (d + 1) args rest)
      | Quantifier _ _ _ b -> shallow_within limit (fuel - 1) ((b, d + 1) :: rest)
      | Var _ _ -> shallow_within limit (fuel - 1) rest

let shallow (e:expr) : bool = shallow_within 4096 1048576 [(e, 0)]

(* `lhs` and `rhs` are the same nested `op` over the same operands up to
   grouping (associativity): equal operand lists; and, for at most 12
   operands per side (the truth-table bound), up to order and repetition
   (commutativity, idempotence): each operand list included in the other.
   Both sides must be shallow (above). *)
let regrouped_by (op:B.nary_op) (lhs rhs:expr) : bool =
  match operands op lhs, operands op rhs with
  | Some xs, Some ys ->
    shallow lhs && shallow rhs &&
    (xs = ys || (at_most 12 xs && at_most 12 ys && included xs ys && included ys xs))
  | _, _ -> false

let regrouped (lhs rhs:expr) : bool = regrouped_by B.Or lhs rhs || regrouped_by B.And lhs rhs

(* The operands of a canonical `op` application, one level; any other
   expression is its own single operand. *)
let junctands (op:B.nary_op) (e:expr) : list expr =
  match e with
  | App f args -> if T.classify f = T.Nary op then args else [e]
  | _ -> [e]

(* `c` is the canonical `op` (and, or) of c1 and c2: the binary application
   (op c1 c2), or one application over the operands of c1 followed by those
   of c2, each opened one level (bool_rewriter's flattening mk_and). *)
let joined (op:B.nary_op) (c c1 c2:expr) : bool =
  match c with
  | App f args -> T.classify f = T.Nary op && (args = [c1; c2] || args = L.append (junctands op c1) (junctands op c2))
  | _ -> false

(* The ITE laws of bool_rewriter::mk_ite_core on (ite c x y) ~ (ite c' x' y')
   with one canonical ite declaration f: the negated condition with swapped
   branches (either side carries the negation), and the merge of a nested
   (ite c2 ..) of the same f into the then branch (by `or`) or into the else
   branch (by `and`). *)
let ite_swapped (c x y c' x' y':expr) : bool =
  x' = y && y' = x && (negation_of c' c || negation_of c c')

let ite_merged_then (f:func_decl) (c x y c' x' y':expr) : bool =
  match y with
  | App g [c2; x2; y2] -> g = f && x2 = x && x' = x && y' = y2 && joined B.Or c' c c2
  | _ -> false

let ite_merged_else (f:func_decl) (c x y c' x' y':expr) : bool =
  match x with
  | App g [c2; x2; y2] -> g = f && y2 = y && y' = y && x' = x2 && joined B.And c' c c2
  | _ -> false

let ite_merged_else_complement (f:func_decl) (c x y c' x' y':expr) : bool =
  match x with
  | App g [c2; x2; y2] ->
    g = f && x2 = y && x' = y2 && y' = y &&
    joined B.And c' c (R.mk_not_expr c2)
  | _ -> false

(* Merge a nested then-branch and complement the joined condition while
   swapping branches: ite (not a) (ite c2 x y) y =
   ite (or a (not c2)) y x. *)
let ite_merged_else_negated (f:func_decl) (c x y c' x' y':expr) : bool =
  match c, x with
  | App n [a], App g [c2; x2; y2] ->
    T.classify n = T.Negation && g = f && y2 = y && x' = y && y' = x2 &&
    joined B.Or c' a (R.mk_not_expr c2)
  | _, _ -> false

(* Both sides apply the same declaration f with T.classify f = Choice s
   (exactly T.ite_decl s, so every branch and the result have sort s) and
   are shallow (as for the regrouping, which bounds the structural
   comparisons below), and one law relates them. *)
let ite_rewritten (lhs rhs:expr) : bool =
  match lhs, rhs with
  | App f [c; x; y], App g [c'; x'; y'] ->
    if f = g && T.Choice? (T.classify f) && shallow lhs && shallow rhs
    then ite_swapped c x y c' x' y' ||
         ite_merged_then f c x y c' x' y' ||
         ite_merged_else f c x y c' x' y' ||
         ite_merged_else_complement f c x y c' x' y' ||
         ite_merged_else_negated f c x y c' x' y'
    else false
  | _, _ -> false

(* Int product factor permutation. A node is opened only when its
   declaration is a canonical Int multiplication (SI.classify = Calculate
   Mul: exactly `*` over an Int domain with Int range, op_arith_mul, or
   op_mul with two arguments, no parameters); every other expression, a
   numeral, an opaque Int application or a look-alike `*`, is one factor.
   A loop over an explicit stack: at most `fuel` pops and at most `room`
   factors, otherwise None. Admission is bounded before any list is read:
   the declaration's tags (name, range, parameters, interpretation) decide
   whether it can be a product at all; a candidate's argument and domain
   lists are then read only up to `room + 1` elements (a longer one is
   refused), so neither SI.classify nor the push of the arguments ever
   walks more than `room` elements. *)
let product_tags (f:func_decl) : bool =
  f.decl_name = "*" && f.range = LA.int_s && f.int_params = [] &&
  (f.interp = Some Z3.Ast.Tags.op_arith_mul || f.interp = Some Z3.Ast.Tags.op_mul)

let rec length_within (#a:Type) (n:nat) (xs:list a) : Tot bool (decreases xs) =
  match xs with [] -> true | _ :: rest -> if n = 0 then false else length_within (n - 1) rest

let rec factors_within (fuel room:nat) (pending acc:list expr)
  : Tot (option (list expr)) (decreases fuel) =
  match pending with
  | [] -> Some acc
  | e :: rest ->
    if fuel = 0 then None
    else match e with
      | App f args ->
        if product_tags f then
          (if length_within room args && length_within room f.domain then
             (if SI.classify f = SI.Calculate LA.Mul then factors_within (fuel - 1) room (prepend args rest) acc
              else if room = 0 then None
              else factors_within (fuel - 1) (room - 1) rest (e :: acc))
           else None)
        else if room = 0 then None
        else factors_within (fuel - 1) (room - 1) rest (e :: acc)
      | _ -> if room = 0 then None else factors_within (fuel - 1) (room - 1) rest (e :: acc)

let int_factors (e:expr) : option (list expr) = factors_within 4096 64 [e] []

(* Both sides are Int, shallow (bounding the structural comparisons, as for
   the ITE laws), and their factors are the same multiset: each left factor
   is removed from the right list by exact identity (multiplicity counts,
   so x*x and x*y differ, and so do numerals that differ in value or sign).
   `if`, not `&&`: a normalized check of a non-Int leaf reads no factors. *)
let product_permuted (lhs rhs:expr) : bool =
  if get_sort lhs = LA.int_s && get_sort rhs = LA.int_s then
    (match int_factors lhs, int_factors rhs with
     | Some xs, Some ys -> if shallow lhs && shallow rhs then RW.factor_permutation xs ys else false
     | _, _ -> false)
  else false

(* elim-unused (z3 elim_unused_vars; ast_manager::mk_elim_unused_vars
   exports iff(q, e)): q = (Q bs. body) with Q forall or exists and e the
   same quantifier over the binders the body uses, in order, with the body
   renumbered (removed binders gone, free indices lowered), or the bare
   renumbered body when no binder is used. The check recomputes e from q
   and compares by exact identity; nothing is read from the rule name. A
   binder position j of the block that starts at depth d occurs in e: *)
let rec occurs (j d:nat) (e:expr) : Tot bool (decreases e) =
  match e with
  | Var i _ -> i = d + j
  | App _ args -> occurs_args j d args
  | Quantifier _ bs _ b -> occurs j (d + L.length bs) b

and occurs_args (j d:nat) (args:list expr) : Tot bool (decreases args) =
  match args with
  | [] -> false
  | a :: rest -> if occurs j d a then true else occurs_args j d rest

let rec marks_below (k:nat) (body:expr) (acc:list bool) : Tot (list bool) (decreases k) =
  if k = 0 then acc else marks_below (k - 1) body (occurs (k - 1) 0 body :: acc)

(* The used binders of a block of n, innermost (Var 0) first. *)
let binder_marks (n:nat) (body:expr) : list bool = marks_below n body []

let rec count_kept (marks:list bool) : Tot nat (decreases marks) =
  match marks with [] -> 0 | m :: rest -> (if m then 1 else 0) + count_kept rest

let rec kept_items (#a:Type) (marks:list bool) (xs:list a) : Tot (list a) (decreases marks) =
  match marks, xs with
  | m :: rest, x :: tail -> if m then x :: kept_items rest tail else kept_items rest tail
  | _, _ -> []

(* The rank among the kept binders of position j, plus acc. *)
let rec rank_from (marks:list bool) (j acc:nat) : Tot (option nat) (decreases marks) =
  match marks with
  | [] -> None
  | m :: rest ->
    if j = 0 then (if m then Some acc else None)
    else rank_from rest (j - 1) (if m then acc + 1 else acc)

(* The new position of scope position p below a block of n binders of which
   `kept` stay. *)
let moved (marks:list bool) (n kept p:nat) : option nat =
  if p < n then rank_from marks p 0 else Some (p - n + kept)

(* The body renumbered (None if a removed binder occurs); the argument list
   is a loop with an accumulator. *)
let rec thin (marks:list bool) (n kept d:nat) (e:expr) : Tot (option expr) (decreases e) =
  match e with
  | Var i s ->
    if i < d then Some e
    else (match moved marks n kept (i - d) with Some j -> Some (Var (d + j) s) | None -> None)
  | App f args ->
    (match thin_args marks n kept d args [] with Some xs -> Some (App f xs) | None -> None)
  | Quantifier k bs s b ->
    (match thin marks n kept (d + L.length bs) b with Some b' -> Some (Quantifier k bs s b') | None -> None)

and thin_args (marks:list bool) (n kept d:nat) (args:list expr) (acc:list expr)
  : Tot (option (list expr)) (decreases args) =
  match args with
  | [] -> Some (L.rev acc)
  | a :: rest ->
    (match thin marks n kept d a with
     | Some b -> thin_args marks n kept d rest (b :: acc)
     | None -> None)

let eliminated (q:expr) : option expr =
  match q with
  | Quantifier k bs s body ->
    if (k = Forall_k || k = Exists_k) && s = bool_sort then
      let n = L.length bs in
      let marks = binder_marks n body in
      let kept = count_kept marks in
      if kept = n then None
      else (match thin marks n kept 0 body with
            | Some b -> Some (if kept = 0 then b else Quantifier k (L.rev (kept_items marks (L.rev bs))) bool_sort b)
            | None -> None)
    else None
  | _ -> None

(* At most 64 binders (the occurrence walks cost one body walk per binder),
   both sides shallow (bounding every walk and the final comparison). *)
let unused_eliminated (q e:expr) : bool =
  match q with
  | Quantifier _ bs _ _ ->
    if length_within 64 bs && shallow q && shallow e then
      (match eliminated q with Some r -> r = e | None -> false)
    else false
  | _ -> false

(* der (z3 der.cpp reduce1; ast_manager::mk_der exports iff(q, e)) for one
   eliminated variable of a universal over a disjunction. Var j (of the block
   that starts at depth d) is replaced by t lifted over the d binders above
   it; every other variable is kept. *)
let rec subst_var (j:nat) (t:expr) (d:nat) (e:expr) : Tot (option expr) (decreases e) =
  match e with
  | Var i s ->
    if i = d + j then (if get_sort t = s then thin [] 0 d 0 t else None) else Some e
  | App f args ->
    (match subst_args j t d args [] with Some xs -> Some (App f xs) | None -> None)
  | Quantifier k bs s b ->
    (match subst_var j t (d + L.length bs) b with Some b' -> Some (Quantifier k bs s b') | None -> None)

and subst_args (j:nat) (t:expr) (d:nat) (args:list expr) (acc:list expr)
  : Tot (option (list expr)) (decreases args) =
  match args with
  | [] -> Some (L.rev acc)
  | a :: rest ->
    (match subst_var j t d a with
     | Some b -> subst_args j t d rest (b :: acc)
     | None -> None)

(* A binder of the block of n (not a free variable). *)
let bound_var (n:nat) (e:expr) : option nat =
  match e with Var i _ -> if i < n then Some i else None | _ -> None

(* (not (= x t)) or (not (= t x)) with x = Var j a binder of the block (the
   left side preferred when it is one, as der::is_var_diseq) and t free of
   Var j. *)
let diseq_def (n:nat) (lit:expr) : option (nat & expr) =
  match lit with
  | App ng [App eqd [a; b]] ->
    if T.classify ng = T.Negation && T.classify eqd = T.Equality (get_sort a) then
      (match bound_var n a with
       | Some i -> if occurs i 0 b then None else Some (i, b)
       | None ->
         (match bound_var n b with
          | Some k -> if occurs k 0 a then None else Some (k, a)
          | None -> None))
    else None
  | _ -> None

let rec first_def (n:nat) (lits:list expr) (i:nat) : Tot (option (nat & nat & expr)) (decreases lits) =
  match lits with
  | [] -> None
  | l :: rest -> (match diseq_def n l with Some (j, t) -> Some (i, j, t) | None -> first_def n rest (i + 1))

let rec remove_at (i:nat) (xs:list expr) : Tot (list expr) (decreases xs) =
  match xs with [] -> [] | x :: rest -> if i = 0 then rest else x :: remove_at (i - 1) rest

(* ast_util mk_or: false, the single operand, or the canonical `or`. *)
let or_of (args:list expr) : expr =
  match args with
  | [] -> R.false_expr
  | [a] -> a
  | _ -> App (BRW.connective_decl BRW.Disjunction args) args

(* The literal order of z3's flatten_or (ast_util.cpp), which der::reduce1
   applies to the body, on a disjunction none of whose literals it opens:
   the last literal takes the place of the `or`, the others follow in
   order. *)
let rec split_last (x:expr) (rest:list expr) : Tot (expr & list expr) (decreases rest) =
  match rest with
  | [] -> (x, [])
  | y :: tail -> let (l, ys) = split_last y tail in (l, x :: ys)

let flat_order (lits:list expr) : list expr =
  match lits with
  | [] -> []
  | x :: rest -> let (l, ys) = split_last x rest in l :: ys

(* The first defining disequality of lits removed, the rest substituted. *)
let der_order (n:nat) (lits:list expr) (body':expr) : bool =
  match first_def n lits 0 with
  | Some (i, j, t) -> subst_var j t 0 (or_of (remove_at i lits)) = Some body'
  | None -> false

(* der (one eliminated variable, forall over an `or` of at most 4096
   literals, so that the literal removal and the rebuilt `or` read at most
   that many): the literals in z3's flatten_or order or in source order,
   the first defining disequality removed, the rest substituted, the
   binder list kept. *)
let der_body (n:nat) (lits:list expr) (body':expr) : bool =
  der_order n (flat_order lits) body' || der_order n lits body'

let der_step (q e:expr) : bool =
  match q, e with
  | Quantifier Forall_k bs s body, Quantifier Forall_k bs' s' body' ->
    if bs = bs' && s = bool_sort && s' = bool_sort && length_within 64 bs && shallow q && shallow e then
      (match body with
       | App f lits -> T.classify f = T.Nary B.Or && length_within 4096 lits && der_body (L.length bs) lits body'
       | _ -> false)
    else false
  | _, _ -> false

(* pull-quant (pull_quant.cpp pull_quant1_core; ast_manager::mk_pull_quant
   exports iff(e, q)). *)
let binder_quantifier (e:expr) : bool =
  match e with Quantifier k _ _ _ -> k = Forall_k || k = Exists_k | _ -> false

(* The position of the only forall/exists child, if exactly one. *)
let rec single_quantified (cs:list expr) (i:nat) (found:option nat) : Tot (option nat) (decreases cs) =
  match cs with
  | [] -> found
  | c :: rest ->
    if binder_quantifier c then (if Some? found then None else single_quantified rest (i + 1) (Some i))
    else single_quantified rest (i + 1) found

(* The children after pulling the quantified child at position p: its body
   in its place, every other child lifted over the n pulled binders. *)
let rec pulled_children (n p:nat) (b:expr) (cs:list expr) (i:nat) (acc:list expr)
  : Tot (option (list expr)) (decreases cs) =
  match cs with
  | [] -> Some (L.rev acc)
  | c :: rest ->
    if i = p then pulled_children n p b rest (i + 1) (b :: acc)
    else (match thin [] 0 n 0 c with
          | Some c' -> pulled_children n p b rest (i + 1) (c' :: acc)
          | None -> None)

(* The child at position p (a loop; FStar.List.Tot.nth has no native
   counterpart in the OCaml runtime). *)
let rec child_at (cs:list expr) (p:nat) : Tot (option expr) (decreases cs) =
  match cs with [] -> None | c :: rest -> if p = 0 then Some c else child_at rest (p - 1)

(* pull_quant (iff(e, q)) for one quantified child of a canonical and/or:
   (op c1 .. (Q bs. b) .. cn) ~ (Q bs. (op c1' .. b .. cn')), ci' lifted
   over bs (pull_quant::pull_quant1_core with one nested quantifier: its
   body shifts by 0). *)
let pulled (e q:expr) : bool =
  match e, q with
  | App f cs, Quantifier k bs s (App g cs') ->
    if (T.classify f = T.Nary B.Or || T.classify f = T.Nary B.And) && g = f && s = bool_sort &&
       length_within 64 bs && shallow e && shallow q then
      (match single_quantified cs 0 None with
       | Some p ->
         (match child_at cs p with
          | Some (Quantifier k' bs' s' b) ->
            k' = k && bs' = bs && s' = bool_sort && pulled_children (L.length bs) p b cs 0 [] = Some cs'
          | _ -> false)
       | None -> false)
    else false
  | _, _ -> false

(* One quantified child of a canonical and/or pulled out (pulled), or a
   nested forall flattened (Z3.Quantifier.Semantics.flatten); both sides
   shallow before any comparison. *)
let pull_ok (e q:expr) : bool =
  if pulled e q then true else shallow e && shallow q && Q.flatten e q

(* A scoped rewrite leaf `lhs ~ rhs` (quant-intro roots only): the typed Int
   equivalence; an ITE law at any result sort (the term-ITE leaves of
   Pulse.Checker.Base-1 q1, e.g. node 3010 at sort Term); an Int product
   factor permutation (the nonlinear Int leaves, e.g. FStar.Math.Euclid
   p1 * p0 ~ p0 * p1); or, for Boolean
   sides, a regrouping of nested canonical and/or over the same operands
   (the n-ary re-association leaves of
   Pulse.Checker.Base-1, e.g. (or d1 d2 d3 d4) = (or (or d1 d2) (or d3 d4))
   with 80-94 KB operands), or the propositional equivalence of the Boolean
   cuts, first at depth 64 and otherwise at depth 2 (the same check over the
   coarser abstraction whose atoms are the subterms below the top two
   Boolean levels: an iff/negation normalization of wide conjunctions such
   as `(= a (not o)) = (not (= o a))` exceeds the truth-table bound at depth
   64 but has two atoms at depth 2). Every check is syntactic in the atoms
   and operands, so it holds at every typed environment of every scope at
   which both sides are typed (lemma_rewrite_at). *)
let propositional_at (fuel:nat) (lhs rhs:expr) : bool =
  DT.bounded_propositional (B.Eq (T.cut fuel lhs) (T.cut fuel rhs))

(* `if`, not `||`: F*'s normalizer reduces both operands of `||`, so a
   normalized check of a regrouped leaf would also run the propositional
   checks; the executable result is the same. *)
let rewrite_ok (lhs rhs:expr) : bool =
  Distinct.binary_expansion_rewrite lhs rhs ||
  AR.equivalent lhs rhs ||
  (if ite_rewritten lhs rhs then true
   else if product_permuted lhs rhs then true
   else get_sort lhs = bool_sort && get_sort rhs = bool_sort &&
        (if regrouped lhs rhs then true else propositional_at 64 lhs rhs || propositional_at 2 lhs rhs))

type fold_replay_kind =
  | FoldUnchanged
  | FoldArrayIte
  | FoldRewrite

unfold let fold_replay_evidence (e:expr) : option fold_replay_kind =
  let folded = CR.fold e in
  if not (D.scoped [] e && D.scoped [] folded && get_sort e = get_sort folded) then None
  else if e = folded then Some FoldUnchanged
  else match AS.ite_contract e with
       | Some expected -> if expected = folded then Some FoldArrayIte else None
       | None -> if rewrite_ok e folded then Some FoldRewrite else None

let fold_replay_ok (e:expr) : bool = Some? (fold_replay_evidence e)

type choose_replay_certificate =
  | ChooseGuard
  | ChooseApplication : list choose_replay_certificate -> fold_replay_kind -> choose_replay_certificate
  | ChooseUnchanged

let rec choose_replay_evidence (guard:expr) (truth:bool) (e:expr)
  : Tot (option choose_replay_certificate) (decreases e) =
  if e = guard then if get_sort guard = bool_sort then Some ChooseGuard else None
  else match e with
  | App f args ->
    (match choose_args_replay_evidence guard truth args,
           fold_replay_evidence (App f (CR.choose_args guard truth args)) with
     | Some children, Some folded -> Some (ChooseApplication children folded)
     | _, _ -> None)
  | _ -> if D.scoped [] e then Some ChooseUnchanged else None

and choose_args_replay_evidence (guard:expr) (truth:bool) (args:list expr)
  : Tot (option (list choose_replay_certificate)) (decreases args) =
  match args with
  | [] -> Some []
  | a :: rest ->
    (match choose_replay_evidence guard truth a, choose_args_replay_evidence guard truth rest with
     | Some child, Some children -> Some (child :: children)
     | _, _ -> None)

let choose_replay_ok (guard:expr) (truth:bool) (e:expr) : bool =
  Some? (choose_replay_evidence guard truth e)

type conditional_rewrite_certificate =
  | ConditionalDirect
  | ConditionalTrue : expr -> choose_replay_certificate -> choose_replay_certificate ->
      choose_replay_certificate -> choose_replay_certificate ->
      conditional_rewrite_certificate -> conditional_rewrite_certificate
  | ConditionalFalse : expr -> choose_replay_certificate -> choose_replay_certificate ->
      choose_replay_certificate -> choose_replay_certificate ->
      conditional_rewrite_certificate -> conditional_rewrite_certificate

let rec conditional_rewrite_evidence (fuel:nat) (lhs rhs:expr)
  : Tot (option conditional_rewrite_certificate) (decreases fuel) =
  if rewrite_ok lhs rhs then Some ConditionalDirect
  else if fuel = 0 then None
  else if None? (expression_budget 4096 lhs) ||
          None? (expression_budget 4096 rhs) then None
  else if fuel > 0 then
    let guard = match CR.condition lhs with Some c -> Some c | None -> CR.condition rhs in
    match guard with
    | None -> None
    | Some c ->
      let tl = CR.choose c true lhs in
      let tr = CR.choose c true rhs in
      let fl = CR.choose c false lhs in
      let fr = CR.choose c false rhs in
      match D.scoped [] c,
            choose_replay_evidence c true lhs, choose_replay_evidence c true rhs,
            choose_replay_evidence c false lhs, choose_replay_evidence c false rhs with
      | true, Some tlc, Some trc, Some flc, Some frc ->
        if rewrite_ok tl tr then
          (match conditional_rewrite_evidence (fuel - 1) fl fr with
           | Some rest -> Some (ConditionalTrue c tlc trc flc frc rest)
           | None -> None)
        else if rewrite_ok fl fr then
          (match conditional_rewrite_evidence (fuel - 1) tl tr with
           | Some rest -> Some (ConditionalFalse c tlc trc flc frc rest)
           | None -> None)
        else None
      | _, _, _, _, _ -> None
  else None

let conditional_rewrite_check (fuel:nat) (lhs rhs:expr) : bool =
  Some? (conditional_rewrite_evidence fuel lhs rhs)

let conditional_rewrite_ok (lhs rhs:expr) : bool =
  get_sort lhs = get_sort rhs && D.scoped [] lhs && D.scoped [] rhs &&
  Some? (expression_budget 4096 lhs) &&
  Some? (expression_budget 4096 rhs) &&
  conditional_rewrite_check 64 lhs rhs

(* `real`: the caller's schema-derived Real gate (Z3.Proof.Checker passes
   Z3.Arith.Real.Semantics.real_primitive of its checked schema). Under it, a leaf the
   Real normal forms decide (Z3.Arith.Real.Linear.real_equivalent: Real and
   Int-with-to_real linear renormalization, comparison orientation and
   strictness, binary Real product commutation, Real equations by their
   difference polynomials) is replayed too, after every check above. *)
let real_rewrite_ok (real:bool) (lhs rhs:expr) : bool =
  if rewrite_ok lhs rhs then true else real && LIN.real_equivalent lhs rhs

type real_fold_replay_kind =
  | RealFoldUnchanged
  | RealFoldArrayIte
  | RealFoldRewrite
  | RealFoldArithmetic

unfold let real_fold_replay_evidence (real:bool) (e:expr) : option real_fold_replay_kind =
  let folded = CR.fold e in
  if not (D.scoped [] e && D.scoped [] folded && get_sort e = get_sort folded) then None
  else if e = folded then Some RealFoldUnchanged
  else match AS.ite_contract e with
       | Some expected -> if expected = folded then Some RealFoldArrayIte else None
       | None ->
         if rewrite_ok e folded then Some RealFoldRewrite
         else if real && LIN.real_equivalent e folded then Some RealFoldArithmetic
         else None

type real_choose_replay_certificate =
  | RealChooseGuard
  | RealChooseApplication : list real_choose_replay_certificate -> real_fold_replay_kind ->
      real_choose_replay_certificate
  | RealChooseUnchanged

let rec real_choose_replay_evidence (real:bool) (guard:expr) (truth:bool) (e:expr)
  : Tot (option real_choose_replay_certificate) (decreases e) =
  if e = guard then if get_sort guard = bool_sort then Some RealChooseGuard else None
  else match e with
  | App f args ->
    (match real_choose_args_replay_evidence real guard truth args,
           real_fold_replay_evidence real (App f (CR.choose_args guard truth args)) with
     | Some children, Some folded -> Some (RealChooseApplication children folded)
     | _, _ -> None)
  | _ -> if D.scoped [] e then Some RealChooseUnchanged else None

and real_choose_args_replay_evidence (real:bool) (guard:expr) (truth:bool) (args:list expr)
  : Tot (option (list real_choose_replay_certificate)) (decreases args) =
  match args with
  | [] -> Some []
  | a :: rest ->
    (match real_choose_replay_evidence real guard truth a,
           real_choose_args_replay_evidence real guard truth rest with
     | Some child, Some children -> Some (child :: children)
     | _, _ -> None)

type real_conditional_rewrite_certificate =
  | RealConditionalDirect
  | RealConditionalTrue : expr -> real_choose_replay_certificate ->
      real_choose_replay_certificate -> real_choose_replay_certificate ->
      real_choose_replay_certificate -> real_conditional_rewrite_certificate ->
      real_conditional_rewrite_certificate
  | RealConditionalFalse : expr -> real_choose_replay_certificate ->
      real_choose_replay_certificate -> real_choose_replay_certificate ->
      real_choose_replay_certificate -> real_conditional_rewrite_certificate ->
      real_conditional_rewrite_certificate

let rec real_conditional_rewrite_evidence (real:bool) (fuel:nat) (lhs rhs:expr)
  : Tot (option real_conditional_rewrite_certificate) (decreases fuel) =
  if real_rewrite_ok real lhs rhs then Some RealConditionalDirect
  else if fuel = 0 then None
  else if None? (expression_budget 4096 lhs) ||
          None? (expression_budget 4096 rhs) then None
  else if fuel > 0 then
    let guard = match CR.condition lhs with Some c -> Some c | None -> CR.condition rhs in
    match guard with
    | None -> None
    | Some c ->
      let tl = CR.choose c true lhs in
      let tr = CR.choose c true rhs in
      let fl = CR.choose c false lhs in
      let fr = CR.choose c false rhs in
      match D.scoped [] c,
            real_choose_replay_evidence real c true lhs,
            real_choose_replay_evidence real c true rhs,
            real_choose_replay_evidence real c false lhs,
            real_choose_replay_evidence real c false rhs with
      | true, Some tlc, Some trc, Some flc, Some frc ->
        if real_rewrite_ok real tl tr then
          (match real_conditional_rewrite_evidence real (fuel - 1) fl fr with
           | Some rest -> Some (RealConditionalTrue c tlc trc flc frc rest)
           | None -> None)
        else if real_rewrite_ok real fl fr then
          (match real_conditional_rewrite_evidence real (fuel - 1) tl tr with
           | Some rest -> Some (RealConditionalFalse c tlc trc flc frc rest)
           | None -> None)
        else None
      | _, _, _, _, _ -> None
  else None

let real_conditional_rewrite_ok (real:bool) (lhs rhs:expr) : bool =
  real && get_sort lhs = get_sort rhs && D.scoped [] lhs && D.scoped [] rhs &&
  Some? (expression_budget 4096 lhs) &&
  Some? (expression_budget 4096 rhs) &&
  Some? (real_conditional_rewrite_evidence real 64 lhs rhs)

(* `scoped`: the certificate has a quant-intro root, whose body proofs may
   use quant-intro congruences and rewrite leaves; an NNF certificate
   (scoped = false) is replayed by exactly the previous rules. *)
let entry_ok (real:bool) (scoped:bool) (assertions:list expr) (e:U.binder_entry) (j:U.judgment)
             (facts:list U.judgment) : bool =
  match edge j with
  | None -> false
  | Some (lhs, rhs) ->
    let name = e.U.binder_name in
    if name = "nnf-neg" then
      (match lhs with
       | App n [src] -> T.classify n = T.Negation && nnf_ok false e.U.binder_sorts src rhs facts
       | _ -> false)
    else if name = "nnf-pos" then nnf_ok true e.U.binder_sorts lhs rhs facts
    else if name = "quant-intro" then
      scoped &&
      (match e.U.binder_sorts with
       | Some bs -> quantifier_ok true bs lhs rhs facts
       | None -> false)
    else if Some? e.U.binder_sorts then false
    else if name = "refl" then Nil? facts && lhs = rhs
    else if name = "asserted" then
      Nil? facts && D.scoped [] e.U.binder_formula &&
      L.mem e.U.binder_formula assertions &&
      L.mem (R.mk_eq_expr lhs rhs) assertions
    else if name = "mp" then
      L.length facts = 2 && D.scoped [] e.U.binder_formula &&
      L.mem e.U.binder_formula assertions &&
      L.mem (R.mk_eq_expr lhs rhs) assertions
    else if name = "symm" then
      (match facts with
       | [p] ->
         (match edge p with
          | Some (a, b) -> lhs = b && rhs = a
          | None -> false)
       | _ -> false)
    else if name = "trans" then
      (match facts with
       | [p; q] ->
         (match edge p, edge q with
          | Some (a, b), Some (b', c) -> a = lhs && b = b' && c = rhs
          | _, _ -> false)
       | _ -> false)
    else if name = "monotonicity" then
      (match lhs, rhs with
       | App f xs, App g ys -> f = g && arguments_ok xs ys facts
       | _, _ -> false)
    else if name = "rewrite" then scoped && Nil? facts && real_rewrite_ok real lhs rhs
    else if name = "elim-unused" then scoped && Nil? facts && unused_eliminated lhs rhs
    else if name = "der" then scoped && Nil? facts && der_step lhs rhs
    else if name = "pull-quant" then scoped && Nil? facts && pull_ok lhs rhs
    else if name = "sk" then
      Nil? facts && U.Observational? j &&
      (L.mem (R.mk_eq_expr lhs rhs) assertions || Some? (find_closure lhs rhs assertions))
    else false

let rec all_typed (scopes:list (list sort)) (deps:list SK.dependency) : Tot bool (decreases scopes) =
  match scopes with [] -> true | sc :: rest -> DS.deps_typed sc deps && all_typed rest deps

(* An open Skolem step is used only at scopes where its dependencies are
   typed (every dependency index names a position of the scope with its
   sort). The replay's soundness does not need it (both sides of the step
   are typed at the scope and at its closure's scope, and lemma_closure_edge
   reads the closure there by coincidence); it keeps the runtime contract of
   a dependent step explicit. Closed steps pass unchanged. *)
let skolem_scopes_ok (e:U.binder_entry) (j:U.judgment) (scopes:list (list sort)) : bool =
  if e.U.binder_name <> "sk" then true
  else match edge j with
  | None -> true
  | Some (lhs, rhs) ->
    (D.scoped [] lhs && D.scoped [] rhs) ||
    (match SK.definition_of lhs rhs with
     | Some d -> all_typed scopes d.SK.dependencies
     | None -> false)

(* ---------------------------------------------------------------------- *)
(* 2. The certificate walk (executable, loops)                              *)
(* ---------------------------------------------------------------------- *)

(* The work left after one unit per node of the pending expressions (tree
   count), or None when the work does not suffice. *)
let rec nodes_within (work:nat) (pending:list expr) : Tot (option nat) (decreases work) =
  match pending with
  | [] -> Some work
  | e :: rest ->
    if work = 0 then None
    else match e with
      | App _ args -> nodes_within (work - 1) (prepend args rest)
      | Quantifier _ _ _ b -> nodes_within (work - 1) (b :: rest)
      | Var _ _ -> nodes_within (work - 1) rest

let rec premise_charge (sizes:I.index_tree nat) (ps:list int) (work:nat)
  : Tot (option nat) (decreases ps) =
  match ps with
  | [] -> Some work
  | p :: rest ->
    (match I.index_find sizes p with
     | Some n -> if n + 1 <= work then premise_charge sizes rest (work - (n + 1)) else None
     | None -> None)

let rec premises_earlier (ps:list int) (k:nat) : Tot bool (decreases ps) =
  match ps with
  | [] -> true
  | p :: rest -> if 0 <= p && p < k then premises_earlier rest k else false

let rec well_indexed (entries:list U.binder_entry) (k:nat) : Tot bool (decreases entries) =
  match entries with
  | [] -> true
  | e :: rest -> if premises_earlier e.U.binder_premises k then well_indexed rest (k + 1) else false

(* The judgment of every entry, by entry index. *)
let rec judgments_of (entries:list U.binder_entry) (cache:I.index_tree U.judgment) (k:nat)
  : Tot (option (I.index_tree U.judgment)) (decreases entries) =
  match entries with
  | [] -> Some cache
  | e :: rest ->
    (match U.classify_fact e.U.binder_formula with
     | Some j -> judgments_of rest (I.index_put cache k j) (k + 1)
     | None -> None)

(* The local rule of every entry the guard assigned a scope, within the work;
   entries without a scope are not used by the root and are skipped. *)
let rec steps_ok (real:bool) (scoped:bool) (assertions:list expr) (count:nat) (t:BG.scope_demands)
                 (cache:I.index_tree U.judgment)
                 (sizes:I.index_tree nat) (k:nat) (entries:list U.binder_entry) (work:nat)
  : Tot bool (decreases entries) =
  match entries with
  | [] -> true
  | e :: rest ->
    if Nil? (BG.scope_demanded t k) then steps_ok real scoped assertions count t cache sizes (k + 1) rest work
    else match nodes_within work [e.U.binder_formula] with
    | None -> false
    | Some w1 ->
      let size : nat = if w1 <= work then work - w1 else 0 in
      (match premise_charge sizes e.U.binder_premises w1 with
       | None -> false
       | Some w2 ->
         let w3 = if e.U.binder_name = "sk" then (if count <= w2 then Some (w2 - count) else None) else Some w2 in
         (match w3, I.index_find cache k, I.opt_map_tail (I.index_find cache) e.U.binder_premises with
          | Some w, Some j, Some facts ->
            if entry_ok real scoped assertions e j facts && skolem_scopes_ok e j (BG.scope_demanded t k)
            then steps_ok real scoped assertions count t cache (I.index_put sizes k size) (k + 1) rest w
            else false
          | _, _, _ -> false))

let rec entry_at (entries:list U.binder_entry) (n:nat) : Tot (option U.binder_entry) (decreases entries) =
  match entries with
  | [] -> None
  | e :: rest -> if n = 0 then Some e else entry_at rest (n - 1)

(* The certificates this replay consumes: an nnf-neg or nnf-pos root (NNF),
   or a quant-intro root (scoped rewrites). *)
let nnf_root (c:U.binder_certificate) : bool =
  0 <= c.U.binder_root &&
  (match entry_at c.U.binder_entries c.U.binder_root with
   | Some e -> e.U.binder_name = "nnf-neg" || e.U.binder_name = "nnf-pos"
   | None -> false)

let quant_intro_root (c:U.binder_certificate) : bool =
  0 <= c.U.binder_root &&
  (match entry_at c.U.binder_entries c.U.binder_root with
   | Some e -> e.U.binder_name = "quant-intro"
   | None -> false)

let consumed_root (c:U.binder_certificate) : bool = nnf_root c || quant_intro_root c

type verdict =
  | Replayed     (* every used entry replayed: the node is checked *)
  | Unreplayed   (* not a consumed certificate, outside the calculus, or over budget: PENDING *)
  | Malformed    (* a premise id is not an earlier entry: a rejected proof entry *)

(* Scope evidence, not truth: steps_ok still checks every local semantic rule. *)
type congruence_scope_fact =
  item:(U.judgment & list (list sort)){
    forall sc. L.mem sc (snd item) ==> BS.binder_judgment_scoped sc (fst item)}

let rec congruence_args_scoped (known:I.index_tree congruence_scope_fact)
                              (sc:list sort) (len:nat{len = L.length sc})
                              (xs ys:list expr) (ps:list int) (work:nat)
  : Tot (r:option nat{Some? r ==> D.scoped_args sc xs /\ D.scoped_args sc ys})
        (decreases xs) =
  match xs, ys with
  | [], [] -> if Nil? ps then Some work else None
  | x :: rest, y :: rest' ->
    (match BG.scope_charge work 1 with
     | None -> None
     | Some w ->
       let matched =
         match ps with
         | p :: tail ->
           (match I.index_find known p with
            | Some item ->
              if edge (fst item) = Some (x, y) then
                (match BG.scope_mem_within w sc (snd item) with
                 | Some (true, w') ->
                   BS.lemma_mem_within w sc (snd item);
                   Some (tail, w')
                 | _ -> None)
              else None
            | None -> None)
         | [] -> None in
       match matched with
       | Some (tail, w') -> congruence_args_scoped known sc len rest rest' tail w'
       | None ->
         if x <> y then None
         else match BG.scoped_within w sc len x with
         | Some (true, w') ->
           BS.lemma_scoped_within w sc len x;
           congruence_args_scoped known sc len rest rest' ps w'
         | _ -> None)
  | _, _ -> None

let congruence_scope_at (known:I.index_tree congruence_scope_fact) (e:U.binder_entry)
                        (j:U.judgment) (sc:list sort) (work:nat)
  : r:option nat{Some? r ==> BS.binder_judgment_scoped sc j} =
  if e.U.binder_name <> "monotonicity" || Some? e.U.binder_sorts then None
  else match edge j with
  | Some (App f xs, App g ys) ->
    (match nodes_within work [e.U.binder_formula] with
     | None -> None
     | Some w ->
       if f <> g then None
       else match BG.scope_length_within w sc with
       | None -> None
       | Some (len, w1) ->
         BS.lemma_length_within w sc;
         (match BG.sorts_match_within w1 xs f.domain with
          | Some (true, w2) ->
            BS.lemma_sorts_match_within w1 xs f.domain;
            (match BG.sorts_match_within w2 ys g.domain with
             | Some (true, w3) ->
               BS.lemma_sorts_match_within w2 ys g.domain;
               congruence_args_scoped known sc len xs ys e.U.binder_premises w3
             | _ -> None)
          | _ -> None))
  | _ -> None

let rec congruence_scope_entry (known:I.index_tree congruence_scope_fact) (t:BG.scope_demands)
                              (k:int) (e:U.binder_entry) (j:U.judgment)
                              (scopes:list (list sort)) (work:nat)
  : Tot (r:option nat{Some? r ==> BS.entry_scoped t k e j scopes}) (decreases scopes) =
  match scopes with
  | [] -> Some work
  | sc :: rest ->
    let checked : r:option nat{Some? r ==> BS.binder_judgment_scoped sc j} =
      match congruence_scope_at known e j sc work with
      | Some w -> Some w
      | None ->
        (match BG.scope_length_within work sc with
         | Some (len, w) ->
           (match BG.judgment_scoped_within w sc len j with
            | Some (true, w') ->
              BS.lemma_length_within work sc;
              BS.lemma_judgment_scoped_within w sc len j;
              Some w'
            | _ -> None)
         | None -> None) in
    match checked with
    | None -> None
    | Some w ->
      (match BG.scope_length_within w sc with
       | Some (len, w1) ->
         (match BG.binder_premise_scope_within w1 e sc len with
          | Some (sc', _, w2) ->
            (match BG.scope_premises_demanded t k e.U.binder_premises sc' w2 with
             | Some w3 ->
               BS.lemma_length_within w sc;
               BS.lemma_premise_scope_within w1 e sc len;
               BS.lemma_premises_within t k e.U.binder_premises sc' w2;
               congruence_scope_entry known t k e j rest w3
             | None -> None)
          | None -> None)
       | None -> None)

val lemma_congruence_scope_fact (t:BG.scope_demands) (k:int) (e:U.binder_entry)
                                   (j:U.judgment) (scopes:list (list sort))
  : Lemma (requires BS.entry_scoped t k e j scopes)
          (ensures forall sc. L.mem sc scopes ==> BS.binder_judgment_scoped sc j)


let rec congruence_scope_entries (known:I.index_tree congruence_scope_fact) (t:BG.scope_demands)
                                (cache:I.index_tree U.judgment) (k:nat)
                                (entries:list U.binder_entry) (work:nat)
  : Tot (r:option nat{Some? r ==> BS.entries_scoped t cache k entries}) (decreases entries) =
  match entries with
  | [] -> Some work
  | e :: rest ->
    match BG.scope_charge work 1, I.index_find cache k with
    | Some w, Some j ->
      (match congruence_scope_entry known t k e j (BG.scope_demanded t k) w with
       | Some w' ->
         lemma_congruence_scope_fact t k e j (BG.scope_demanded t k);
         let item : congruence_scope_fact = j, BG.scope_demanded t k in
         congruence_scope_entries (I.index_put known k item) t cache (k + 1) rest w'
       | None -> None)
    | _, _ -> None

let scope_entries_checked (congruence:bool) (t:BG.scope_demands) (cache:I.index_tree U.judgment)
                          (entries:list U.binder_entry) (work:nat)
  : r:option nat{Some? r ==> BS.entries_scoped t cache 0 entries} =
  match BG.scope_entries_checked t cache 0 entries work with
  | Some w -> BS.lemma_entries_checked t cache 0 entries work; Some w
  | None -> if congruence then congruence_scope_entries I.Empty t cache 0 entries work else None

let replay_with (real:bool) (assertions:list expr) (c:U.binder_certificate) (concl:U.judgment) : verdict =
  if not (consumed_root c) then Unreplayed
  else if not (well_indexed c.U.binder_entries 0) then Malformed
  else
    let n = BG.count_cells 0 c.U.binder_entries in
    let root = c.U.binder_root in
    match judgments_of c.U.binder_entries I.Empty 0 with
    | None -> Unreplayed
    | Some cache ->
      if not (0 <= root && root < n && I.index_find cache root = Some concl) then Unreplayed
      else match BG.binder_scopes (BG.binder_demand_limit n) (BG.binder_work_limit n) c with
      | None -> Unreplayed
      | Some (t, w) ->
        if L.mem [] (BG.scope_demanded t root) &&
           Some? (scope_entries_checked (quant_intro_root c) t cache c.U.binder_entries w) &&
           steps_ok real (quant_intro_root c) assertions (BG.count_cells 0 assertions) t cache I.Empty 0
             c.U.binder_entries (BG.binder_work_limit n)
        then Replayed else Unreplayed

(* The replay without the Real gate (every previous caller). *)
let replay (assertions:list expr) (c:U.binder_certificate) (concl:U.judgment) : verdict =
  replay_with false assertions c concl

(* The scope guard alone, on the classified certificate (used by the root
   coverage gate). *)
let certificate_scoped (c:U.binder_certificate) : bool =
  let n = BG.count_cells 0 c.U.binder_entries in
  let root = c.U.binder_root in
  match judgments_of c.U.binder_entries I.Empty 0 with
  | Some cache ->
    0 <= root && root < n &&
    (match BG.binder_scopes (BG.binder_demand_limit n) (BG.binder_work_limit n) c with
     | Some (t, w) ->
       L.mem [] (BG.scope_demanded t root) &&
       Some? (scope_entries_checked (quant_intro_root c) t cache c.U.binder_entries w)
     | None -> false)
  | None -> false

(* ---------------------------------------------------------------------- *)
(* 3. Semantics of one judgment at one typed environment                    *)
(* ---------------------------------------------------------------------- *)

let same_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
            (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
            (scope:list sort) (rho:V.environment base (S.signature s) scope) (a b:expr) : GTot bool =
  D.scoped scope a && D.scoped scope b &&
  T.equal_tree eq.T.reflection (T.evaluate_at s bc eq other scope rho a) (T.evaluate_at s bc eq other scope rho b)

let holds_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
             (scope:list sort) (rho:V.environment base (S.signature s) scope) (j:U.judgment) : GTot bool =
  match j with
  | U.Holds e -> T.truth_at s bc eq other scope rho e
  | U.Equal a b | U.Observational a b -> same_at s bc eq other scope rho a b

let rec all_hold (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (scope:list sort) (rho:V.environment base (S.signature s) scope)
                 (facts:list U.judgment) : GTot bool (decreases facts) =
  match facts with
  | [] -> true
  | j :: rest -> holds_at s bc eq other scope rho j && all_hold s bc eq other scope rho rest

(* A judgment VALID at a scope: true at every typed environment of it. *)
let valid (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
          (scope:list sort) (j:U.judgment) : prop =
  forall (rho:V.environment base (S.signature s) scope). holds_at s bc eq other scope rho j

let rec all_valid (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (scope:list sort) (facts:list U.judgment) : Tot prop (decreases facts) =
  match facts with
  | [] -> True
  | j :: rest -> valid s bc eq other scope j /\ all_valid s bc eq other scope rest

val lemma_all_hold (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (facts:list U.judgment)
  : Lemma (requires all_valid s bc eq other scope facts)
          (ensures all_hold s bc eq other scope rho facts)


val lemma_same_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (scope:list sort) (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b)
          (ensures same_at s bc eq other scope rho a b <==>
                   T.evaluate_at s bc eq other scope rho a == T.evaluate_at s bc eq other scope rho b)

val lemma_edge (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (scope:list sort) (rho:V.environment base (S.signature s) scope) (j:U.judgment) (a b:expr)
  : Lemma (requires edge j == Some (a, b) /\ holds_at s bc eq other scope rho j)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == get_sort b /\
                   T.evaluate_at s bc eq other scope rho a == T.evaluate_at s bc eq other scope rho b /\
                   T.truth_at s bc eq other scope rho a == T.truth_at s bc eq other scope rho b)

val lemma_same_truth (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires D.scoped scope a /\ D.scoped scope b /\ get_sort a == bool_sort /\ get_sort b == bool_sort /\
                    T.truth_at s bc eq other scope rho a == T.truth_at s bc eq other scope rho b)
          (ensures same_at s bc eq other scope rho a b)

val lemma_truth_not (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope) (f:func_decl) (x:expr)
  : Lemma (requires D.scoped scope (App f [x]) /\ T.classify f == T.Negation)
          (ensures D.scoped scope x /\ get_sort x == bool_sort /\ get_sort (App f [x]) == bool_sort /\
                   T.truth_at s bc eq other scope rho (App f [x]) == not (T.truth_at s bc eq other scope rho x))

val lemma_negation_of (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (scope:list sort) (rho:V.environment base (S.signature s) scope) (c n:expr)
  : Lemma (requires D.scoped scope n /\ negation_of c n)
          (ensures T.truth_at s bc eq other scope rho n == not (T.truth_at s bc eq other scope rho c))

val lemma_truth_constant (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (scope:list sort) (rho:V.environment base (S.signature s) scope) (e:expr) (b:bool)
  : Lemma (requires D.scoped scope e /\ constant_of e b)
          (ensures get_sort e == bool_sort /\ T.truth_at s bc eq other scope rho e == b)

val lemma_truth_nary (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (f:func_decl) (args:list expr) (op:B.nary_op)
  : Lemma (requires D.scoped scope (App f args) /\ T.classify f == T.Nary op)
          (ensures get_sort (App f args) == bool_sort /\
                   T.truth_at s bc eq other scope rho (App f args) ==
                   B.geval_args (T.truth_at s bc eq other scope rho) op (L.map B.Atom args))

val lemma_pair (rho:expr -> GTot bool) (op:B.nary_op) (x y:expr)
  : Lemma (B.geval_args rho op (L.map B.Atom [x; y]) == B.combine op (rho x) (B.combine op (rho y) (B.neutral op)))

val lemma_truth_or2 (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (f:func_decl) (x y:expr) (op:B.nary_op)
  : Lemma (requires D.scoped scope (App f [x; y]) /\ T.classify f == T.Nary op)
          (ensures get_sort (App f [x; y]) == bool_sort /\
                   T.truth_at s bc eq other scope rho (App f [x; y]) ==
                   B.combine op (T.truth_at s bc eq other scope rho x)
                     (B.combine op (T.truth_at s bc eq other scope rho y) (B.neutral op)))

val lemma_truth_implies (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (f:func_decl) (a b:expr)
  : Lemma (requires D.scoped scope (App f [a; b]) /\ T.classify f == T.Implication)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == bool_sort /\ get_sort b == bool_sort /\
                   get_sort (App f [a; b]) == bool_sort /\
                   T.truth_at s bc eq other scope rho (App f [a; b]) ==
                   (not (T.truth_at s bc eq other scope rho a) || T.truth_at s bc eq other scope rho b))

val lemma_truth_ite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (f:func_decl) (c x y:expr)
  : Lemma (requires D.scoped scope (App f [c; x; y]) /\ T.classify f == T.Choice bool_sort)
          (ensures D.scoped scope c /\ D.scoped scope x /\ D.scoped scope y /\
                   get_sort c == bool_sort /\ get_sort x == bool_sort /\ get_sort y == bool_sort /\
                   get_sort (App f [c; x; y]) == bool_sort /\
                   T.truth_at s bc eq other scope rho (App f [c; x; y]) ==
                   (if T.truth_at s bc eq other scope rho c
                    then T.truth_at s bc eq other scope rho x else T.truth_at s bc eq other scope rho y))

val lemma_truth_iff (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (f:func_decl) (a b:expr)
  : Lemma (requires D.scoped scope (App f [a; b]) /\ T.classify f == T.Equality bool_sort)
          (ensures D.scoped scope a /\ D.scoped scope b /\ get_sort a == bool_sort /\ get_sort b == bool_sort /\
                   get_sort (App f [a; b]) == bool_sort /\
                   T.truth_at s bc eq other scope rho (App f [a; b]) ==
                   (T.truth_at s bc eq other scope rho a = T.truth_at s bc eq other scope rho b))

val lemma_exists_truth (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (bound:list sort) (body:expr)
  : Lemma (requires E.exists_model s bc other /\
                    D.scoped (L.rev bound @ scope) body /\ get_sort body == bool_sort)
          (ensures
            T.truth_at s bc eq other scope rho (Quantifier Exists_k bound bool_sort body) <==>
            (exists (vs:V.arguments base (S.signature s) (L.rev bound)).
               T.truth_at s bc eq other (L.rev bound @ scope)
                 (V.extend (S.signature s) scope (L.rev bound) vs rho) body))

val lemma_positive (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (c r:expr) (j:U.judgment)
  : Lemma (requires positive c r j /\ holds_at s bc eq other scope rho j)
          (ensures D.scoped scope c /\ D.scoped scope r /\ get_sort c == get_sort r /\
                   T.evaluate_at s bc eq other scope rho c == T.evaluate_at s bc eq other scope rho r /\
                   T.truth_at s bc eq other scope rho r == T.truth_at s bc eq other scope rho c)

val lemma_negative (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (c r:expr) (j:U.judgment)
  : Lemma (requires negative c r j /\ holds_at s bc eq other scope rho j /\
                    D.scoped scope c /\ get_sort c == bool_sort)
          (ensures D.scoped scope r /\ get_sort r == bool_sort /\
                   T.truth_at s bc eq other scope rho r == not (T.truth_at s bc eq other scope rho c))

val lemma_child (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (scope:list sort) (rho:V.environment base (S.signature s) scope)
                (pol:bool) (c r:expr) (j:U.judgment)
  : Lemma (requires child pol c r j /\ holds_at s bc eq other scope rho j /\
                    D.scoped scope c /\ get_sort c == bool_sort)
          (ensures D.scoped scope r /\ get_sort r == bool_sort /\
                   T.truth_at s bc eq other scope rho r ==
                   (if pol then T.truth_at s bc eq other scope rho c else not (T.truth_at s bc eq other scope rho c)))

let rec pointwise (pol:bool) (rho:expr -> GTot bool) (cs ts:list expr) : GTot bool (decreases cs) =
  match cs, ts with
  | [], [] -> true
  | c :: cs', t :: ts' -> rho t = (if pol then rho c else not (rho c)) && pointwise pol rho cs' ts'
  | _, _ -> false

val lemma_children (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (pol:bool) (cs ts:list expr) (dom:list sort) (facts:list U.judgment)
  : Lemma (requires children_ok pol cs ts facts /\ all_hold s bc eq other scope rho facts /\
                    D.scoped_args scope cs /\ sorts_match cs dom /\ T.boolean_sorts dom)
          (ensures pointwise pol (T.truth_at s bc eq other scope rho) cs ts)


val lemma_dual_args (pol:bool) (rho:expr -> GTot bool) (op:B.nary_op) (cs ts:list expr)
  : Lemma (requires op <> B.Xor /\ pointwise pol rho cs ts)
          (ensures B.geval_args rho (if pol then op else dual_op op) (L.map B.Atom ts) ==
                   (if pol then B.geval_args rho op (L.map B.Atom cs)
                    else not (B.geval_args rho op (L.map B.Atom cs))))


val lemma_nary_ok (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                  (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                  (scope:list sort) (rho:V.environment base (S.signature s) scope)
                  (pol:bool) (f g:func_decl) (op:B.nary_op) (args ts:list expr) (facts:list U.judgment)
  : Lemma (requires T.classify f == T.Nary op /\ op <> B.Xor /\
                    T.classify g == T.Nary (if pol then op else dual_op op) /\
                    children_ok pol args ts facts /\ all_hold s bc eq other scope rho facts /\
                    D.scoped scope (App f args) /\ D.scoped scope (App g ts))
          (ensures get_sort (App f args) == bool_sort /\ get_sort (App g ts) == bool_sort /\
                   T.truth_at s bc eq other scope rho (App g ts) ==
                   (if pol then T.truth_at s bc eq other scope rho (App f args)
                    else not (T.truth_at s bc eq other scope rho (App f args))))

val lemma_and_of_ors (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (t x1 y1 x2 y2:expr)
  : Lemma (requires D.scoped scope t /\ and_of_ors t == Some (x1, y1, x2, y2))
          (ensures get_sort t == bool_sort /\
                   T.truth_at s bc eq other scope rho t ==
                   ((T.truth_at s bc eq other scope rho x1 || T.truth_at s bc eq other scope rho y1) &&
                    (T.truth_at s bc eq other scope rho x2 || T.truth_at s bc eq other scope rho y2)))

val lemma_all_hold_four (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (j1 j2 j3 j4:U.judgment)
  : Lemma (requires all_hold s bc eq other scope rho [j1; j2; j3; j4])
          (ensures holds_at s bc eq other scope rho j1 /\ holds_at s bc eq other scope rho j2 /\
                   holds_at s bc eq other scope rho j3 /\ holds_at s bc eq other scope rho j4)

val lemma_ite_ok (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (scope:list sort) (rho:V.environment base (S.signature s) scope)
                 (pol:bool) (f:func_decl) (c x y t:expr) (facts:list U.judgment)
  : Lemma (requires T.classify f == T.Choice bool_sort /\ ite_ok pol c x y t facts /\
                    all_hold s bc eq other scope rho facts /\
                    D.scoped scope (App f [c; x; y]) /\ D.scoped scope t)
          (ensures get_sort t == bool_sort /\
                   T.truth_at s bc eq other scope rho t ==
                   (if pol then T.truth_at s bc eq other scope rho (App f [c; x; y])
                    else not (T.truth_at s bc eq other scope rho (App f [c; x; y]))))

val lemma_iff_ok (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (scope:list sort) (rho:V.environment base (S.signature s) scope)
                 (equivalence:bool) (a b t:expr) (facts:list U.judgment)
  : Lemma (requires iff_ok equivalence a b t facts /\ all_hold s bc eq other scope rho facts /\
                    D.scoped scope a /\ D.scoped scope b /\ get_sort a == bool_sort /\ get_sort b == bool_sort /\
                    D.scoped scope t)
          (ensures get_sort t == bool_sort /\
                   T.truth_at s bc eq other scope rho t ==
                   (if equivalence then T.truth_at s bc eq other scope rho a = T.truth_at s bc eq other scope rho b
                    else T.truth_at s bc eq other scope rho a <> T.truth_at s bc eq other scope rho b))

val lemma_implies_ok (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (pol:bool) (f:func_decl) (a b t:expr) (facts:list U.judgment)
  : Lemma (requires T.classify f == T.Implication /\ implies_ok pol a b t facts /\
                    all_hold s bc eq other scope rho facts /\
                    D.scoped scope (App f [a; b]) /\ D.scoped scope t)
          (ensures get_sort t == bool_sort /\
                   T.truth_at s bc eq other scope rho t ==
                   (if pol then T.truth_at s bc eq other scope rho (App f [a; b])
                    else not (T.truth_at s bc eq other scope rho (App f [a; b]))))

val lemma_boolean_ok (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope)
                     (pol:bool) (src t:expr) (facts:list U.judgment)
  : Lemma (requires boolean_ok pol src t facts /\ all_hold s bc eq other scope rho facts /\
                    D.scoped scope src /\ D.scoped scope t)
          (ensures get_sort src == bool_sort /\ get_sort t == bool_sort /\
                   T.truth_at s bc eq other scope rho t ==
                   (if pol then T.truth_at s bc eq other scope rho src else not (T.truth_at s bc eq other scope rho src)))

val lemma_quantifier_ok (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope)
                        (pol:bool) (bs:list sort) (src t:expr) (facts:list U.judgment)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    quantifier_ok pol bs src t facts /\
                    all_valid s bc eq other (L.rev bs @ scope) facts /\
                    D.scoped scope src /\ D.scoped scope t)
          (ensures get_sort src == bool_sort /\ get_sort t == bool_sort /\
                   (if pol then same_at s bc eq other scope rho src t
                    else T.truth_at s bc eq other scope rho t == not (T.truth_at s bc eq other scope rho src)))

val lemma_arguments_ok (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope)
                           (xs ys:list expr) (dom:list sort) (facts:list U.judgment)
  : Lemma (requires arguments_ok xs ys facts /\ all_hold s bc eq other scope rho facts /\
                    D.scoped_args scope xs /\ D.scoped_args scope ys /\ sorts_match xs dom /\ sorts_match ys dom)
          (ensures V.evaluate_args (S.signature s) (T.interpretation s bc eq other) scope rho xs dom ==
                   V.evaluate_args (S.signature s) (T.interpretation s bc eq other) scope rho ys dom)


val lemma_member_truth (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (es:list expr) (e:expr)
  : Lemma (requires T.truths s bc eq other es /\ L.mem e es)
          (ensures T.truth s bc eq other e)


val lemma_assertion_edge (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (assertions:list expr) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (a b:expr)
  : Lemma (requires T.truths s bc eq other assertions /\ L.mem (R.mk_eq_expr a b) assertions /\
                    D.scoped scope a /\ D.scoped scope b)
          (ensures same_at s bc eq other scope rho a b)

val lemma_find_closure (lhs rhs:expr) (es:list expr) (cb:list sort)
  : Lemma (requires find_closure lhs rhs es == Some cb)
          (ensures L.mem (Quantifier Forall_k cb bool_sort (R.mk_eq_expr lhs rhs)) es)


let inhabitant_decl (t:sort) : func_decl =
  { decl_name = "inhabitant"; domain = []; range = t; interp = None; int_params = [] }

let rec transport (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                  (scope:list sort) (rho:V.environment base sigma scope) (offset:nat) (ss:list sort)
  : GTot (V.arguments base sigma ss) (decreases ss) =
  match ss with
  | [] -> []
  | t :: rest ->
    let v : V.value base sigma t =
      if offset < L.length scope && L.index scope offset = t then rho offset
      else i.V.application (inhabitant_decl t) [] in
    v :: transport sigma i scope rho (offset + 1) rest

val lemma_transport (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                        (scope:list sort) (rho:V.environment base sigma scope) (offset:nat) (ss:list sort)
                        (n:nat{n < L.length ss})
  : Lemma (requires offset + n < L.length scope /\ L.index scope (offset + n) == L.index ss n)
          (ensures (E.tuple_at sigma ss (transport sigma i scope rho offset ss) n <: V.tree base) ==
                   (rho (offset + n) <: V.tree base))


val lemma_closure_edge (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (assertions:list expr) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (a b:expr) (cb:list sort)
  : Lemma (requires Q.forall_model s bc other /\ T.truths s bc eq other assertions /\
                    L.mem (Quantifier Forall_k cb bool_sort (R.mk_eq_expr a b)) assertions /\
                    D.scoped scope a /\ D.scoped scope b /\ get_sort a == get_sort b)
          (ensures same_at s bc eq other scope rho a b)

val lemma_propositional_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope) (fuel:nat) (lhs rhs:expr)
  : Lemma (requires propositional_at fuel lhs rhs /\ D.scoped scope lhs /\ D.scoped scope rhs /\
                    get_sort lhs == bool_sort /\ get_sort rhs == bool_sort)
          (ensures same_at s bc eq other scope rho lhs rhs)

let rec fold_truth (t:expr -> GTot bool) (op:B.nary_op) (xs:list expr) : GTot bool (decreases xs) =
  match xs with
  | [] -> B.neutral op
  | x :: rest -> B.combine op (t x) (fold_truth t op rest)

val lemma_fold_atoms (t:expr -> GTot bool) (op:B.nary_op) (xs:list expr)
  : Lemma (ensures B.geval_args t op (L.map B.Atom xs) == fold_truth t op xs)

val lemma_fold_prepend (t:expr -> GTot bool) (op:B.nary_op) (xs acc:list expr)
  : Lemma (ensures fold_truth t op (prepend xs acc) == B.combine op (fold_truth t op xs) (fold_truth t op acc))


val lemma_prepend_scoped (scope:list sort) (xs acc:list expr)
  : Lemma (requires D.scoped_args scope xs /\ D.scoped_args scope acc)
          (ensures D.scoped_args scope (prepend xs acc))

val lemma_operands_within (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (op:B.nary_op) (fuel:nat) (pending acc out:list expr)
  : Lemma (requires operands_within op fuel pending acc == Some out /\ D.scoped_args scope pending)
          (ensures fold_truth (T.truth_at s bc eq other scope rho) op out ==
                   B.combine op (fold_truth (T.truth_at s bc eq other scope rho) op pending)
                                (fold_truth (T.truth_at s bc eq other scope rho) op acc))


val lemma_operands (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
                   (op:B.nary_op) (e:expr) (out:list expr)
  : Lemma (requires operands op e == Some out /\ D.scoped scope e)
          (ensures fold_truth (T.truth_at s bc eq other scope rho) op out == T.truth_at s bc eq other scope rho e)

val lemma_member_or (t:expr -> GTot bool) (x:expr) (ys:list expr)
  : Lemma (requires L.mem x ys /\ t x) (ensures fold_truth t B.Or ys)

val lemma_member_and (t:expr -> GTot bool) (x:expr) (ys:list expr)
  : Lemma (requires L.mem x ys /\ fold_truth t B.And ys) (ensures t x)

val lemma_included (t:expr -> GTot bool) (xs ys:list expr)
  : Lemma (requires included xs ys)
          (ensures (fold_truth t B.Or xs ==> fold_truth t B.Or ys) /\
                   (fold_truth t B.And ys ==> fold_truth t B.And xs))


val lemma_regrouped_by (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (op:B.nary_op) (lhs rhs:expr)
  : Lemma (requires regrouped_by op lhs rhs /\ (op == B.Or \/ op == B.And) /\
                    D.scoped scope lhs /\ D.scoped scope rhs)
          (ensures T.truth_at s bc eq other scope rho lhs == T.truth_at s bc eq other scope rho rhs)

val lemma_regrouped_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope) (lhs rhs:expr)
  : Lemma (requires regrouped lhs rhs /\ D.scoped scope lhs /\ D.scoped scope rhs /\
                    get_sort lhs == bool_sort /\ get_sort rhs == bool_sort)
          (ensures same_at s bc eq other scope rho lhs rhs)

let choose (#base:sort -> Type0) (b:bool) (v w:V.tree base) : V.tree base = if b then v else w

val lemma_value_ite (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (f:func_decl) (c x y:expr)
  : Lemma (requires D.scoped scope (App f [c; x; y]) /\ T.Choice? (T.classify f))
          (ensures D.scoped scope c /\ D.scoped scope x /\ D.scoped scope y /\
                   get_sort c == bool_sort /\ get_sort x == f.range /\ get_sort y == f.range /\
                   T.evaluate_at s bc eq other scope rho (App f [c; x; y]) ==
                   choose (T.truth_at s bc eq other scope rho c)
                     (T.evaluate_at s bc eq other scope rho x) (T.evaluate_at s bc eq other scope rho y))

val lemma_fold_append (t:expr -> GTot bool) (op:B.nary_op) (xs ys:list expr)
  : Lemma (ensures fold_truth t op (L.append xs ys) == B.combine op (fold_truth t op xs) (fold_truth t op ys))


val lemma_junctands (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope)
                    (op:B.nary_op) (e:expr)
  : Lemma (requires D.scoped scope e /\ get_sort e == bool_sort)
          (ensures fold_truth (T.truth_at s bc eq other scope rho) op (junctands op e) ==
                   T.truth_at s bc eq other scope rho e)

val lemma_joined (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (scope:list sort) (rho:V.environment base (S.signature s) scope)
                 (op:B.nary_op) (c c1 c2:expr)
  : Lemma (requires joined op c c1 c2 /\ D.scoped scope c /\ D.scoped scope c1 /\ D.scoped scope c2 /\
                    get_sort c1 == bool_sort /\ get_sort c2 == bool_sort)
          (ensures T.truth_at s bc eq other scope rho c ==
                   B.combine op (T.truth_at s bc eq other scope rho c1) (T.truth_at s bc eq other scope rho c2))

val lemma_ite_swapped_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (scope:list sort) (rho:V.environment base (S.signature s) scope)
                         (f:func_decl) (c x y c' x' y':expr)
  : Lemma (requires T.Choice? (T.classify f) /\ D.scoped scope (App f [c; x; y]) /\
                    D.scoped scope (App f [c'; x'; y']) /\ ite_swapped c x y c' x' y')
          (ensures same_at s bc eq other scope rho (App f [c; x; y]) (App f [c'; x'; y']))

val lemma_ite_merged_then_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (scope:list sort) (rho:V.environment base (S.signature s) scope)
                             (f:func_decl) (c x y c' x' y':expr)
  : Lemma (requires T.Choice? (T.classify f) /\ D.scoped scope (App f [c; x; y]) /\
                    D.scoped scope (App f [c'; x'; y']) /\ ite_merged_then f c x y c' x' y')
          (ensures same_at s bc eq other scope rho (App f [c; x; y]) (App f [c'; x'; y']))

val lemma_ite_merged_else_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (scope:list sort) (rho:V.environment base (S.signature s) scope)
                             (f:func_decl) (c x y c' x' y':expr)
  : Lemma (requires T.Choice? (T.classify f) /\ D.scoped scope (App f [c; x; y]) /\
                    D.scoped scope (App f [c'; x'; y']) /\ ite_merged_else f c x y c' x' y')
          (ensures same_at s bc eq other scope rho (App f [c; x; y]) (App f [c'; x'; y']))

val lemma_ite_merged_else_complement_at (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (f:func_decl) (c x y c' x' y':expr)
  : Lemma (requires T.Choice? (T.classify f) /\ D.scoped scope (App f [c; x; y]) /\
                    D.scoped scope (App f [c'; x'; y']) /\
                    ite_merged_else_complement f c x y c' x' y')
          (ensures same_at s bc eq other scope rho (App f [c; x; y]) (App f [c'; x'; y']))

val lemma_ite_merged_else_negated_at (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (other:V.interpretation base (S.signature s))
  (scope:list sort) (rho:V.environment base (S.signature s) scope)
  (f:func_decl) (c x y c' x' y':expr)
  : Lemma (requires T.Choice? (T.classify f) /\ D.scoped scope (App f [c; x; y]) /\
                    D.scoped scope (App f [c'; x'; y']) /\
                    ite_merged_else_negated f c x y c' x' y')
          (ensures same_at s bc eq other scope rho (App f [c; x; y]) (App f [c'; x'; y']))

val lemma_ite_rewritten_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                           (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                           (scope:list sort) (rho:V.environment base (S.signature s) scope) (lhs rhs:expr)
  : Lemma (requires ite_rewritten lhs rhs /\ D.scoped scope lhs /\ D.scoped scope rhs)
          (ensures same_at s bc eq other scope rho lhs rhs)

let rec gproduct (v:expr -> GTot int) (xs:list expr) : GTot int (decreases xs) =
  match xs with [] -> 1 | x :: rest -> v x * gproduct v rest

val lemma_mul_swap (a b c:int) : Lemma (a * (b * c) == b * (a * c))

val lemma_mul_rotate (a b c:int) : Lemma (a * (b * c) == (b * a) * c)

val lemma_remove_product (v:expr -> GTot int) (x:expr) (xs ys:list expr)
  : Lemma (requires RW.remove_factor x xs == Some ys)
          (ensures gproduct v xs == v x * gproduct v ys)


val lemma_permuted_product (v:expr -> GTot int) (xs ys:list expr)
  : Lemma (requires RW.factor_permutation xs ys)
          (ensures gproduct v xs == gproduct v ys)


val lemma_prepend_product (v:expr -> GTot int) (scope:list sort) (xs acc:list expr)
  : Lemma (ensures gproduct v (prepend xs acc) == gproduct v xs * gproduct v acc /\
                   ((D.scoped_args scope xs /\ D.scoped_args scope acc) ==> D.scoped_args scope (prepend xs acc)) /\
                   ((LA.same_sort LA.int_s xs /\ LA.same_sort LA.int_s acc) ==> LA.same_sort LA.int_s (prepend xs acc)))


val lemma_numbers_product (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope)
                              (args:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args scope args /\ sorts_match args ss /\ SI.integer_sorts ss)
          (ensures SI.product (SI.numbers s eq.T.integers ss (T.evaluate_arguments_at s bc eq other scope rho args ss)) ==
                   gproduct (AR.integer s bc eq other scope rho) args)


val lemma_product_node (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (scope:list sort) (rho:V.environment base (S.signature s) scope)
                       (f:func_decl) (args:list expr)
  : Lemma (requires D.scoped scope (App f args) /\ SI.classify f == SI.Calculate LA.Mul)
          (ensures D.scoped_args scope args /\ LA.same_sort LA.int_s args /\
                   AR.integer s bc eq other scope rho (App f args) ==
                   gproduct (AR.integer s bc eq other scope rho) args)

val lemma_factors_within (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (scope:list sort) (rho:V.environment base (S.signature s) scope)
                             (fuel room:nat) (pending acc fs:list expr)
  : Lemma (requires D.scoped_args scope pending /\ LA.same_sort LA.int_s pending /\
                    factors_within fuel room pending acc == Some fs)
          (ensures gproduct (AR.integer s bc eq other scope rho) fs ==
                   gproduct (AR.integer s bc eq other scope rho) pending *
                   gproduct (AR.integer s bc eq other scope rho) acc)


val lemma_single_product (v:expr -> GTot int) (e:expr)
  : Lemma (gproduct v [e] * gproduct v [] == v e)

val lemma_product_permuted_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (scope:list sort) (rho:V.environment base (S.signature s) scope) (lhs rhs:expr)
  : Lemma (requires product_permuted lhs rhs /\ D.scoped scope lhs /\ D.scoped scope rhs)
          (ensures same_at s bc eq other scope rho lhs rhs)

val lemma_marks_below (k:nat) (body:expr) (acc:list bool)
  : Lemma (ensures L.length (marks_below k body acc) == k + L.length acc)

val lemma_kept_length (#a:Type) (marks:list bool) (xs:list a)
  : Lemma (requires L.length marks == L.length xs)
          (ensures L.length (kept_items marks xs) == count_kept marks)

val lemma_count_kept (marks:list bool)
  : Lemma (ensures count_kept marks <= L.length marks)

val lemma_none_kept (marks:list bool) (j acc:nat)
  : Lemma (requires count_kept marks == 0) (ensures rank_from marks j acc == None)

val lemma_none_kept_items (#a:Type) (marks:list bool) (xs:list a)
  : Lemma (requires count_kept marks == 0) (ensures kept_items marks xs == [])

val lemma_rank_bound (marks:list bool) (j acc q:nat)
  : Lemma (requires rank_from marks j acc == Some q)
          (ensures acc <= q /\ q - acc < count_kept marks /\ j < L.length marks)

let rec project (#base:sort -> Type0) (sigma:V.signature) (marks:list bool) (ss:list sort)
                (vs:V.arguments base sigma ss)
  : Tot (V.arguments base sigma (kept_items marks ss)) (decreases marks) =
  match marks, ss, vs with
  | m :: rest, _ :: srest, v :: vrest ->
    if m then v :: project sigma rest srest vrest else project sigma rest srest vrest
  | _, _, _ -> []

let rec merge (#base:sort -> Type0) (sigma:V.signature) (fill:(t:sort -> GTot (V.value base sigma t)))
              (marks:list bool) (ss:list sort) (ws:V.arguments base sigma (kept_items marks ss))
  : GTot (V.arguments base sigma ss) (decreases ss) =
  match ss with
  | [] -> []
  | t :: srest ->
    (match marks with
     | [] -> fill t :: merge sigma fill [] srest []
     | m :: mrest ->
       if m then (match ws with
                  | w :: wrest -> w :: merge sigma fill mrest srest wrest
                  | [] -> FStar.Pervasives.false_elim ())
       else fill t :: merge sigma fill mrest srest ws)

val lemma_project_at (#base:sort -> Type0) (sigma:V.signature) (marks:list bool) (ss:list sort)
                         (vs:V.arguments base sigma ss) (p acc q:nat)
  : Lemma (requires L.length marks == L.length ss /\ rank_from marks p acc == Some q)
          (ensures p < L.length ss /\ acc <= q /\ q - acc < L.length (kept_items marks ss) /\
                   (E.tuple_at sigma (kept_items marks ss) (project sigma marks ss vs) (q - acc) <: V.tree base) ==
                   (E.tuple_at sigma ss vs p <: V.tree base))


val lemma_merge_at (#base:sort -> Type0) (sigma:V.signature) (fill:(t:sort -> GTot (V.value base sigma t)))
                       (marks:list bool) (ss:list sort) (ws:V.arguments base sigma (kept_items marks ss)) (p acc q:nat)
  : Lemma (requires L.length marks == L.length ss /\ rank_from marks p acc == Some q)
          (ensures p < L.length ss /\ acc <= q /\ q - acc < L.length (kept_items marks ss) /\
                   (E.tuple_at sigma ss (merge sigma fill marks ss ws) p <: V.tree base) ==
                   (E.tuple_at sigma (kept_items marks ss) ws (q - acc) <: V.tree base))


let related_at (#base:sort -> Type0) (sigma:V.signature) (marks:list bool) (n kept d:nat)
               (a b:list sort) (rho:V.environment base sigma a) (eta:V.environment base sigma b)
               (p:nat{p < L.length a}) : prop =
  (p < d ==> p < L.length b /\ (rho p <: V.tree base) == (eta p <: V.tree base)) /\
  (p >= d ==> (match moved marks n kept (p - d) with
               | Some q -> d + q < L.length b /\ (rho p <: V.tree base) == (eta (d + q) <: V.tree base)
               | None -> True))

let related (#base:sort -> Type0) (sigma:V.signature) (marks:list bool) (n kept d:nat)
            (a b:list sort) (rho:V.environment base sigma a) (eta:V.environment base sigma b) : prop =
  forall (p:nat{p < L.length a}). related_at sigma marks n kept d a b rho eta p

val lemma_related_extend (#base:sort -> Type0) (sigma:V.signature) (marks:list bool) (n kept d:nat)
                         (a b bound:list sort) (vs:V.arguments base sigma bound)
                         (rho:V.environment base sigma a) (eta:V.environment base sigma b)
  : Lemma (requires related sigma marks n kept d a b rho eta)
          (ensures related sigma marks n kept (d + L.length bound) (bound @ a) (bound @ b)
                     (V.extend sigma a bound vs rho) (V.extend sigma b bound vs eta))

val lemma_thin_sort (marks:list bool) (n kept d:nat) (e e':expr)
  : Lemma (requires thin marks n kept d e == Some e') (ensures get_sort e' == get_sort e)

let rec thin_list (marks:list bool) (n kept d:nat) (args:list expr) : Tot (option (list expr)) (decreases args) =
  match args with
  | [] -> Some []
  | a :: rest ->
    (match thin marks n kept d a, thin_list marks n kept d rest with
     | Some b, Some bs -> Some (b :: bs)
     | _, _ -> None)

val lemma_thin_args (marks:list bool) (n kept d:nat) (args acc:list expr)
  : Lemma (ensures thin_args marks n kept d args acc ==
                   (match thin_list marks n kept d args with Some ys -> Some (L.rev acc @ ys) | None -> None))


val lemma_thin_eval (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                        (marks:list bool) (n kept d:nat) (a b:list sort)
                        (rho:V.environment base sigma a) (eta:V.environment base sigma b) (e e':expr)
  : Lemma (requires D.scoped a e /\ D.scoped b e' /\ thin marks n kept d e == Some e' /\
                    related sigma marks n kept d a b rho eta)
          (ensures (V.evaluate sigma i a rho e <: V.tree base) == (V.evaluate sigma i b eta e' <: V.tree base))


val lemma_thin_list_eval (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                         (marks:list bool) (n kept d:nat) (a b:list sort)
                         (rho:V.environment base sigma a) (eta:V.environment base sigma b)
                         (args ys:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args a args /\ D.scoped_args b ys /\ sorts_match args ss /\ sorts_match ys ss /\
                    thin_list marks n kept d args == Some ys /\ related sigma marks n kept d a b rho eta)
          (ensures V.evaluate_args sigma i a rho args ss == V.evaluate_args sigma i b eta ys ss)


val lemma_marks (n:nat) (body:expr) : Lemma (L.length (binder_marks n body) == n)

let inhabitant_of (#base:sort -> Type0) (s:S.checked_schema) (other:V.interpretation base (S.signature s))
         (t:sort) : GTot (V.value base (S.signature s) t) =
  other.V.application (inhabitant_decl t) []

(* Two binder tuples that agree on every kept position give the body and
   its thinned copy one value. *)
val lemma_bodies (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                 (marks:list bool) (n kept:nat) (scope ss ss':list sort) (rho:V.environment base sigma scope)
                 (body body':expr) (vs:V.arguments base sigma ss) (ws:V.arguments base sigma ss')
  : Lemma (requires L.length marks == n /\ L.length ss == n /\ L.length ss' == kept /\
                    thin marks n kept 0 body == Some body' /\
                    D.scoped (ss @ scope) body /\ D.scoped (ss' @ scope) body' /\
                    (forall (p q:nat). rank_from marks p 0 == Some q ==>
                       p < n /\ q < kept /\
                       (E.tuple_at sigma ss vs p <: V.tree base) == (E.tuple_at sigma ss' ws q <: V.tree base)))
          (ensures (V.evaluate sigma i (ss @ scope) (V.extend sigma scope ss vs rho) body <: V.tree base) ==
                   (V.evaluate sigma i (ss' @ scope) (V.extend sigma scope ss' ws rho) body' <: V.tree base))

val lemma_projected (#base:sort -> Type0) (sigma:V.signature) (marks:list bool) (ss:list sort)
                    (vs:V.arguments base sigma ss)
  : Lemma (requires L.length marks == L.length ss)
          (ensures forall (p q:nat). rank_from marks p 0 == Some q ==>
                    p < L.length ss /\ q < L.length (kept_items marks ss) /\
                     (E.tuple_at sigma ss vs p <: V.tree base) ==
                     (E.tuple_at sigma (kept_items marks ss) (project sigma marks ss vs) q <: V.tree base))

val lemma_merged (#base:sort -> Type0) (sigma:V.signature) (fill:(t:sort -> GTot (V.value base sigma t)))
                 (marks:list bool) (ss:list sort) (ws:V.arguments base sigma (kept_items marks ss))
  : Lemma (requires L.length marks == L.length ss)
          (ensures forall (p q:nat). rank_from marks p 0 == Some q ==>
                    p < L.length ss /\ q < L.length (kept_items marks ss) /\
                     (E.tuple_at sigma ss (merge sigma fill marks ss ws) p <: V.tree base) ==
                     (E.tuple_at sigma (kept_items marks ss) ws q <: V.tree base))

val lemma_eliminated_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (scope:list sort) (rho:V.environment base (S.signature s) scope) (q e:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    eliminated q == Some e /\ D.scoped scope q /\ D.scoped scope e)
          (ensures same_at s bc eq other scope rho q e)

val lemma_unused_eliminated_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                               (scope:list sort) (rho:V.environment base (S.signature s) scope) (q e:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    unused_eliminated q e /\ D.scoped scope q /\ D.scoped scope e)
          (ensures same_at s bc eq other scope rho q e)

val lemma_lift_eval (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                    (d:nat) (s0 a:list sort) (eta0:V.environment base sigma s0) (eta:V.environment base sigma a)
                    (t t':expr)
  : Lemma (requires D.scoped s0 t /\ D.scoped a t' /\ thin [] 0 d 0 t == Some t' /\
                    (forall (p:nat{p < L.length s0}). p + d < L.length a /\
                       (eta0 p <: V.tree base) == (eta (p + d) <: V.tree base)))
          (ensures (V.evaluate sigma i s0 eta0 t <: V.tree base) == (V.evaluate sigma i a eta t' <: V.tree base))

let subst_rel_at (#base:sort -> Type0) (sigma:V.signature) (j d:nat) (s0 a:list sort)
                 (eta0:V.environment base sigma s0) (tv:V.tree base)
                 (rho eta:V.environment base sigma a) (p:nat{p < L.length a}) : prop =
  (p <> d + j ==> (rho p <: V.tree base) == (eta p <: V.tree base)) /\
  (p == d + j ==> (rho p <: V.tree base) == tv) /\
  (p >= d ==> p - d < L.length s0 /\ (eta p <: V.tree base) == (eta0 (p - d) <: V.tree base))

let subst_rel (#base:sort -> Type0) (sigma:V.signature) (j d:nat) (s0 a:list sort)
              (eta0:V.environment base sigma s0) (tv:V.tree base)
              (rho eta:V.environment base sigma a) : prop =
  L.length a == d + L.length s0 /\
  (forall (p:nat{p < L.length a}). subst_rel_at sigma j d s0 a eta0 tv rho eta p)

val lemma_subst_rel_zero (#base:sort -> Type0) (sigma:V.signature) (j:nat)
                        (s0:list sort) (eta0:V.environment base sigma s0)
                        (tv:V.tree base) (rho eta:V.environment base sigma s0)
                        (at:(p:nat{p < L.length s0} ->
                          Lemma (subst_rel_at sigma j 0 s0 s0 eta0 tv rho eta p)))
  : Lemma (subst_rel sigma j 0 s0 s0 eta0 tv rho eta)

val lemma_subst_extend (#base:sort -> Type0) (sigma:V.signature) (j d:nat) (s0 a bound:list sort)
                       (eta0:V.environment base sigma s0) (tv:V.tree base)
                       (vs:V.arguments base sigma bound) (rho eta:V.environment base sigma a)
  : Lemma (requires subst_rel sigma j d s0 a eta0 tv rho eta)
          (ensures subst_rel sigma j (d + L.length bound) s0 (bound @ a) eta0 tv
                     (V.extend sigma a bound vs rho) (V.extend sigma a bound vs eta))

let rec subst_list (j:nat) (t:expr) (d:nat) (args:list expr) : Tot (option (list expr)) (decreases args) =
  match args with
  | [] -> Some []
  | a :: rest ->
    (match subst_var j t d a, subst_list j t d rest with
     | Some b, Some bs -> Some (b :: bs)
     | _, _ -> None)

val lemma_subst_args (j:nat) (t:expr) (d:nat) (args acc:list expr)
  : Lemma (ensures subst_args j t d args acc ==
                   (match subst_list j t d args with Some ys -> Some (L.rev acc @ ys) | None -> None))


val lemma_subst_eval (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                         (j:nat) (t:expr) (d:nat) (s0 a:list sort) (eta0:V.environment base sigma s0)
                         (rho eta:V.environment base sigma a) (e e':expr)
  : Lemma (requires D.scoped s0 t /\ D.scoped a e /\ D.scoped a e' /\ subst_var j t d e == Some e' /\
                    subst_rel sigma j d s0 a eta0 (V.evaluate sigma i s0 eta0 t) rho eta)
          (ensures (V.evaluate sigma i a rho e <: V.tree base) == (V.evaluate sigma i a eta e' <: V.tree base))


val lemma_subst_list_eval (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                          (j:nat) (t:expr) (d:nat) (s0 a:list sort) (eta0:V.environment base sigma s0)
                          (rho eta:V.environment base sigma a) (args ys:list expr) (ss:list sort)
  : Lemma (requires D.scoped s0 t /\ D.scoped_args a args /\ D.scoped_args a ys /\
                    sorts_match args ss /\ sorts_match ys ss /\ subst_list j t d args == Some ys /\
                    subst_rel sigma j d s0 a eta0 (V.evaluate sigma i s0 eta0 t) rho eta)
          (ensures V.evaluate_args sigma i a rho args ss == V.evaluate_args sigma i a eta ys ss)


let agree_at (#base:sort -> Type0) (sigma:V.signature) (j d:nat) (a:list sort)
             (rho rho':V.environment base sigma a) (p:nat{p < L.length a}) : prop =
  p <> d + j ==> (rho p <: V.tree base) == (rho' p <: V.tree base)

val lemma_agree_subst_rel_at (#base:sort -> Type0) (sigma:V.signature) (j:nat) (s0:list sort)
                             (rho rho':V.environment base sigma s0) (tv:V.tree base)
                             (p:nat{p < L.length s0})
  : Lemma (requires agree_at sigma j 0 s0 rho' rho p /\
                    (p == j ==> (rho' p <: V.tree base) == tv))
          (ensures subst_rel_at sigma j 0 s0 s0 rho tv rho' rho p)

let agree (#base:sort -> Type0) (sigma:V.signature) (j d:nat) (a:list sort)
          (rho rho':V.environment base sigma a) : prop =
  forall (p:nat{p < L.length a}). agree_at sigma j d a rho rho' p

(* A term that does not mention Var j has one value at two environments
   that differ only there. *)
val lemma_avoid (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                    (j d:nat) (a:list sort) (rho rho':V.environment base sigma a) (e:expr)
  : Lemma (requires D.scoped a e /\ not (occurs j d e) /\ agree sigma j d a rho rho')
          (ensures (V.evaluate sigma i a rho e <: V.tree base) == (V.evaluate sigma i a rho' e <: V.tree base))


val lemma_avoid_args (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                     (j d:nat) (a:list sort) (rho rho':V.environment base sigma a) (args:list expr) (ss:list sort)
  : Lemma (requires D.scoped_args a args /\ sorts_match args ss /\ not (occurs_args j d args) /\
                    agree sigma j d a rho rho')
          (ensures V.evaluate_args sigma i a rho args ss == V.evaluate_args sigma i a rho' args ss)


let rec replace (#base:sort -> Type0) (sigma:V.signature) (ss:list sort) (vs:V.arguments base sigma ss)
                (j:nat{j < L.length ss}) (v:V.value base sigma (L.index ss j))
  : Tot (V.arguments base sigma ss) (decreases ss) =
  match ss, vs with
  | _ :: srest, w :: wrest -> if j = 0 then v :: wrest else w :: replace sigma srest wrest (j - 1) v
  | _, _ -> FStar.Pervasives.false_elim ()

val lemma_replace_at (#base:sort -> Type0) (sigma:V.signature) (ss:list sort) (vs:V.arguments base sigma ss)
                         (j:nat{j < L.length ss}) (v:V.value base sigma (L.index ss j)) (p:nat{p < L.length ss})
  : Lemma (ensures (E.tuple_at sigma ss (replace sigma ss vs j v) p <: V.tree base) ==
                   (if p = j then (v <: V.tree base) else (E.tuple_at sigma ss vs p <: V.tree base)))


val lemma_replace_same (#base:sort -> Type0) (sigma:V.signature) (ss:list sort) (vs:V.arguments base sigma ss)
                           (j:nat{j < L.length ss}) (v:V.value base sigma (L.index ss j))
  : Lemma (requires (v <: V.tree base) == (E.tuple_at sigma ss vs j <: V.tree base))
          (ensures replace sigma ss vs j v == vs)


val lemma_fold_remove (t:expr -> GTot bool) (xs:list expr) (k:nat{k < L.length xs})
  : Lemma (ensures fold_truth t B.Or xs == (t (L.index xs k) || fold_truth t B.Or (remove_at k xs)))


val lemma_split_last (t:expr -> GTot bool) (x:expr) (rest:list expr)
  : Lemma (ensures fold_truth t B.Or (fst (split_last x rest) :: snd (split_last x rest)) ==
                   fold_truth t B.Or (x :: rest))


val lemma_flat_order (t:expr -> GTot bool) (lits:list expr)
  : Lemma (ensures fold_truth t B.Or (flat_order lits) == fold_truth t B.Or lits)

val lemma_split_last_scoped (scope:list sort) (x:expr) (rest:list expr)
  : Lemma (requires D.scoped_args scope (x :: rest) /\ T.boolean_sorts (L.map get_sort (x :: rest)))
          (ensures D.scoped_args scope (fst (split_last x rest) :: snd (split_last x rest)) /\
                   T.boolean_sorts (L.map get_sort (fst (split_last x rest) :: snd (split_last x rest))))


val lemma_flat_order_scoped (scope:list sort) (lits:list expr)
  : Lemma (requires D.scoped_args scope lits /\ T.boolean_sorts (L.map get_sort lits))
          (ensures D.scoped_args scope (flat_order lits) /\ T.boolean_sorts (L.map get_sort (flat_order lits)))

val lemma_remove_scoped (scope:list sort) (xs:list expr) (k:nat)
  : Lemma (requires D.scoped_args scope xs /\ T.boolean_sorts (L.map get_sort xs))
          (ensures D.scoped_args scope (remove_at k xs) /\ T.boolean_sorts (L.map get_sort (remove_at k xs)))


val lemma_boolean_domain (xs:list expr)
  : Lemma (requires T.boolean_sorts (L.map get_sort xs))
          (ensures sorts_match xs (BRW.boolean_domain xs) /\ T.boolean_sorts (BRW.boolean_domain xs))


val lemma_sorts_bool (xs:list expr) (ss:list sort)
  : Lemma (requires sorts_match xs ss /\ T.boolean_sorts ss) (ensures T.boolean_sorts (L.map get_sort xs))


val lemma_or_of (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (scope:list sort) (rho:V.environment base (S.signature s) scope) (xs:list expr)
  : Lemma (requires D.scoped_args scope xs /\ T.boolean_sorts (L.map get_sort xs))
          (ensures D.scoped scope (or_of xs) /\ get_sort (or_of xs) == bool_sort /\
                   T.truth_at s bc eq other scope rho (or_of xs) ==
                   fold_truth (T.truth_at s bc eq other scope rho) B.Or xs)

val lemma_first_def (n:nat) (lits:list expr) (i k j:nat) (t:expr)
  : Lemma (requires first_def n lits i == Some (k, j, t))
          (ensures i <= k /\ k - i < L.length lits /\ diseq_def n (L.index lits (k - i)) == Some (j, t))


val lemma_diseq (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (scope:list sort) (rho:V.environment base (S.signature s) scope) (n:nat) (lit t:expr) (j:nat)
  : Lemma (requires D.scoped scope lit /\ diseq_def n lit == Some (j, t))
          (ensures j < n /\ not (occurs j 0 t) /\ D.scoped scope t /\ j < L.length scope /\
                   get_sort t == L.index scope j /\ get_sort lit == bool_sort /\
                   (T.truth_at s bc eq other scope rho lit <==>
                    ~((rho j <: V.tree base) == (T.evaluate_at s bc eq other scope rho t <: V.tree base))))

val lemma_index_scoped (scope:list sort) (xs:list expr) (k:nat{k < L.length xs})
  : Lemma (requires D.scoped_args scope xs) (ensures D.scoped scope (L.index xs k))

val lemma_order_fold (t:expr -> GTot bool) (lits ord:list expr)
  : Lemma (requires ord == flat_order lits \/ ord == lits)
          (ensures fold_truth t B.Or ord == fold_truth t B.Or lits)

val lemma_der_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (scope:list sort) (rho:V.environment base (S.signature s) scope) (q e:expr)
  : Lemma (requires Q.forall_model s bc other /\ der_step q e /\ D.scoped scope q /\ D.scoped scope e)
          (ensures same_at s bc eq other scope rho q e)

let rec pulled_list (n p:nat) (b:expr) (cs:list expr) (i:nat) : Tot (option (list expr)) (decreases cs) =
  match cs with
  | [] -> Some []
  | c :: rest ->
    if i = p then (match pulled_list n p b rest (i + 1) with Some ys -> Some (b :: ys) | None -> None)
    else (match thin [] 0 n 0 c, pulled_list n p b rest (i + 1) with
          | Some c', Some ys -> Some (c' :: ys)
          | _, _ -> None)

val lemma_pulled_children (n p:nat) (b:expr) (cs:list expr) (i:nat) (acc:list expr)
  : Lemma (ensures pulled_children n p b cs i acc ==
                   (match pulled_list n p b cs i with Some ys -> Some (L.rev acc @ ys) | None -> None))


val lemma_fold_remove_op (t:expr -> GTot bool) (op:B.nary_op{op = B.And \/ op = B.Or}) (xs:list expr)
                          (k:nat{k < L.length xs})
  : Lemma (ensures fold_truth t op xs == B.combine op (t (L.index xs k)) (fold_truth t op (remove_at k xs)))


val lemma_lifted (#base:sort -> Type0) (sigma:V.signature) (i:V.interpretation base sigma)
                 (scope ss:list sort) (rho:V.environment base sigma scope) (vs:V.arguments base sigma ss)
                 (c c':expr)
  : Lemma (requires D.scoped scope c /\ D.scoped (ss @ scope) c' /\ thin [] 0 (L.length ss) 0 c == Some c')
          (ensures (V.evaluate sigma i scope rho c <: V.tree base) ==
                   (V.evaluate sigma i (ss @ scope) (V.extend sigma scope ss vs rho) c' <: V.tree base))

val lemma_fold_pulled (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (scope ss:list sort) (rho:V.environment base (S.signature s) scope)
                          (vs:V.arguments base (S.signature s) ss)
                          (op:B.nary_op{op = B.And \/ op = B.Or}) (p:nat) (b:expr) (cs cs':list expr) (i:nat)
  : Lemma (requires i <= p /\ p - i < L.length cs /\
                    D.scoped_args scope (remove_at (p - i) cs) /\ D.scoped_args (ss @ scope) cs' /\
                    pulled_list (L.length ss) p b cs i == Some cs')
          (ensures fold_truth (T.truth_at s bc eq other (ss @ scope) (V.extend (S.signature s) scope ss vs rho)) op cs' ==
                   B.combine op (T.truth_at s bc eq other (ss @ scope) (V.extend (S.signature s) scope ss vs rho) b)
                     (fold_truth (T.truth_at s bc eq other scope rho) op (remove_at (p - i) cs)))


val lemma_fold_lifted (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (scope ss:list sort) (rho:V.environment base (S.signature s) scope)
                      (vs:V.arguments base (S.signature s) ss)
                      (op:B.nary_op{op = B.And \/ op = B.Or}) (p:nat) (b:expr) (cs cs':list expr) (i:nat)
  : Lemma (requires D.scoped_args scope cs /\ D.scoped_args (ss @ scope) cs' /\
                    pulled_list (L.length ss) p b cs i == Some cs' /\ p < i)
          (ensures fold_truth (T.truth_at s bc eq other (ss @ scope) (V.extend (S.signature s) scope ss vs rho)) op cs' ==
                   fold_truth (T.truth_at s bc eq other scope rho) op cs)


val lemma_remove_scoped_args (scope:list sort) (xs:list expr) (k:nat)
  : Lemma (requires D.scoped_args scope xs) (ensures D.scoped_args scope (remove_at k xs))

val lemma_child_at (xs:list expr) (p:nat) (x:expr)
  : Lemma (requires child_at xs p == Some x) (ensures p < L.length xs /\ L.index xs p == x)

val lemma_pulled_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (scope:list sort) (rho:V.environment base (S.signature s) scope) (e q:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    pulled e q /\ D.scoped scope e /\ D.scoped scope q)
          (ensures same_at s bc eq other scope rho e q)

val lemma_flatten_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope) (a b:expr)
  : Lemma (requires Q.forall_model s bc other /\ D.scoped scope a /\ D.scoped scope b /\ Q.flatten a b)
          (ensures same_at s bc eq other scope rho a b)

val lemma_pull_ok_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope) (e q:expr)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    pull_ok e q /\ D.scoped scope e /\ D.scoped scope q)
          (ensures same_at s bc eq other scope rho e q)

val lemma_rewrite_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                     (scope:list sort) (rho:V.environment base (S.signature s) scope) (lhs rhs:expr)
  : Lemma (requires rewrite_ok lhs rhs /\ D.scoped scope lhs /\ D.scoped scope rhs)
          (ensures same_at s bc eq other scope rho lhs rhs)

val lemma_fold_replay_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s)) (e:expr)
  : Lemma (requires Some? (fold_replay_evidence e))
          (ensures T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) e ==
                   T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) (CR.fold e))

val lemma_boolean_literal_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                             (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                             (b:bool)
  : Lemma (T.truth_at s bc eq other [] (T.empty_environment (S.signature s))
             (if b then R.true_expr else R.false_expr) == b)

val lemma_choose_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (guard:expr) (truth:bool) (e:expr) (cert:choose_replay_certificate)
  : Lemma (requires D.scoped [] guard /\ get_sort guard = bool_sort /\
                    D.scoped [] e /\
                    T.truth_at s bc eq other [] (T.empty_environment (S.signature s)) guard == truth /\
                    choose_replay_evidence guard truth e == Some cert)
          (ensures T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) e ==
                   T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s))
                     (CR.choose guard truth e))


val lemma_choose_args_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                         (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                         (guard:expr) (truth:bool) (args:list expr) (ss:list sort)
                         (certs:list choose_replay_certificate)
  : Lemma (requires D.scoped_args [] args /\ sorts_match args ss /\
                    D.scoped [] guard /\ get_sort guard = bool_sort /\
                    T.truth_at s bc eq other [] (T.empty_environment (S.signature s)) guard == truth /\
                    choose_args_replay_evidence guard truth args == Some certs)
          (ensures D.scoped_args [] (CR.choose_args guard truth args) /\
                   sorts_match (CR.choose_args guard truth args) ss /\
                   T.evaluate_arguments_at s bc eq other [] (T.empty_environment (S.signature s))
                     (CR.choose_args guard truth args) ss ==
                   T.evaluate_arguments_at s bc eq other [] (T.empty_environment (S.signature s)) args ss)


val lemma_rewrite_equality_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                              (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                              (lhs rhs:expr)
  : Lemma (requires rewrite_ok lhs rhs /\ D.scoped [] lhs /\ D.scoped [] rhs)
          (ensures T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) lhs ==
                   T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) rhs)

val lemma_conditional_rewrite_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                                     (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                                     (fuel:nat) (lhs rhs:expr) (cert:conditional_rewrite_certificate)
  : Lemma (requires D.scoped [] lhs /\ D.scoped [] rhs /\
                    conditional_rewrite_evidence fuel lhs rhs == Some cert)
          (ensures T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) lhs ==
                   T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) rhs)


val lemma_real_rewrite_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (real:bool) (scope:list sort) (rho:V.environment base (S.signature s) scope)
                          (lhs rhs:expr)
  : Lemma (requires real_rewrite_ok real lhs rhs /\ (real ==> RL.real_model s bc eq other) /\
                    D.scoped scope lhs /\ D.scoped scope rhs)
          (ensures same_at s bc eq other scope rho lhs rhs)

val lemma_real_rewrite_equality_at (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (real:bool) (lhs rhs:expr)
  : Lemma (requires real_rewrite_ok real lhs rhs /\ (real ==> RL.real_model s bc eq other) /\
                    D.scoped [] lhs /\ D.scoped [] rhs)
          (ensures T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) lhs ==
                   T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) rhs)

val lemma_real_fold_replay_at (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (real:bool) (e:expr)
  (kind:real_fold_replay_kind)
  : Lemma (requires real_fold_replay_evidence real e == Some kind /\
                    (real ==> RL.real_model s bc eq other))
          (ensures T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) e ==
                   T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) (CR.fold e))

val lemma_real_choose_at (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (real:bool)
  (guard:expr) (truth:bool) (e:expr) (cert:real_choose_replay_certificate)
  : Lemma (requires D.scoped [] guard /\ get_sort guard = bool_sort /\ D.scoped [] e /\
                    T.truth_at s bc eq other [] (T.empty_environment (S.signature s)) guard == truth /\
                    real_choose_replay_evidence real guard truth e == Some cert /\
                    (real ==> RL.real_model s bc eq other))
          (ensures D.scoped [] (CR.choose guard truth e) /\
                   T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) e ==
                   T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s))
                     (CR.choose guard truth e))


val lemma_real_choose_args_at (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (real:bool)
  (guard:expr) (truth:bool) (args:list expr) (ss:list sort)
  (certs:list real_choose_replay_certificate)
  : Lemma (requires D.scoped_args [] args /\ sorts_match args ss /\
                    D.scoped [] guard /\ get_sort guard = bool_sort /\
                    T.truth_at s bc eq other [] (T.empty_environment (S.signature s)) guard == truth /\
                    real_choose_args_replay_evidence real guard truth args == Some certs /\
                    (real ==> RL.real_model s bc eq other))
          (ensures D.scoped_args [] (CR.choose_args guard truth args) /\
                   sorts_match (CR.choose_args guard truth args) ss /\
                   T.evaluate_arguments_at s bc eq other [] (T.empty_environment (S.signature s))
                     (CR.choose_args guard truth args) ss ==
                   T.evaluate_arguments_at s bc eq other [] (T.empty_environment (S.signature s)) args ss)


val lemma_real_conditional_rewrite_at (#base:sort -> Type0) (s:S.checked_schema)
  (bc:S.boolean_carrier base) (eq:T.scalar_model base)
  (other:V.interpretation base (S.signature s)) (real:bool) (fuel:nat)
  (lhs rhs:expr) (cert:real_conditional_rewrite_certificate)
  : Lemma (requires D.scoped [] lhs /\ D.scoped [] rhs /\
                    real_conditional_rewrite_evidence real fuel lhs rhs == Some cert /\
                    (real ==> RL.real_model s bc eq other))
          (ensures T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) lhs ==
                   T.evaluate_at s bc eq other [] (T.empty_environment (S.signature s)) rhs)


val lemma_entry_at (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                   (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                   (real:bool) (scoped:bool) (assertions:list expr) (e:U.binder_entry) (j:U.judgment)
                   (facts:list U.judgment)
                   (scope:list sort) (rho:V.environment base (S.signature s) scope)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (real ==> RL.real_model s bc eq other) /\
                    T.truths s bc eq other assertions /\
                    entry_ok real scoped assertions e j facts /\ BS.binder_judgment_scoped scope j /\
                    all_valid s bc eq other (BS.premise_scope_of e scope) facts)
          (ensures holds_at s bc eq other scope rho j)

val lemma_entry_valid (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (real:bool) (scoped:bool) (assertions:list expr) (e:U.binder_entry) (j:U.judgment)
                      (facts:list U.judgment)
                      (scope:list sort)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (real ==> RL.real_model s bc eq other) /\
                    T.truths s bc eq other assertions /\
                    entry_ok real scoped assertions e j facts /\ BS.binder_judgment_scoped scope j /\
                    all_valid s bc eq other (BS.premise_scope_of e scope) facts)
          (ensures valid s bc eq other scope j)

[@@"opaque_to_smt"]
let entry_valid (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                (t:BG.scope_demands) (cache:I.index_tree U.judgment) (key:nat) : prop =
  forall (sc:list sort). L.memP sc (BG.scope_demanded t key) ==>
    Some? (I.index_find cache key) /\ valid s bc eq other sc (Some?.v (I.index_find cache key))

val lemma_entry_valid_def (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                          (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                          (t:BG.scope_demands) (cache:I.index_tree U.judgment) (key:nat)
  : Lemma (entry_valid s bc eq other t cache key <==>
           (forall (sc:list sort). L.memP sc (BG.scope_demanded t key) ==>
              Some? (I.index_find cache key) /\ valid s bc eq other sc (Some?.v (I.index_find cache key))))

let prefix_valid (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (t:BG.scope_demands) (cache:I.index_tree U.judgment) (next:nat) : prop =
  forall (key:nat). key < next ==> entry_valid s bc eq other t cache key

(* The premises of an entry, read at the scope its user demanded. *)
val lemma_premises (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                       (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                       (t:BG.scope_demands) (cache:I.index_tree U.judgment) (k:nat)
                       (ps:list int) (facts:list U.judgment) (sc:list sort)
  : Lemma (requires I.opt_map (I.index_find cache) ps == Some facts /\
                    BS.premises_demanded t k ps sc /\ prefix_valid s bc eq other t cache k)
          (ensures all_valid s bc eq other sc facts)


val lemma_prefix_extend (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                        (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                        (t:BG.scope_demands) (cache:I.index_tree U.judgment) (k:nat)
  : Lemma (requires prefix_valid s bc eq other t cache k /\ entry_valid s bc eq other t cache k)
          (ensures prefix_valid s bc eq other t cache (k + 1))

val lemma_step (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
               (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
               (real:bool) (scoped:bool) (assertions:list expr) (t:BG.scope_demands)
               (cache:I.index_tree U.judgment)
               (k:nat) (e:U.binder_entry) (j:U.judgment) (facts:list U.judgment)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (real ==> RL.real_model s bc eq other) /\
                    T.truths s bc eq other assertions /\
                    I.index_find cache k == Some j /\
                    I.opt_map (I.index_find cache) e.U.binder_premises == Some facts /\
                    entry_ok real scoped assertions e j facts /\
                    BS.entry_scoped t k e j (BG.scope_demanded t k) /\
                    prefix_valid s bc eq other t cache k)
          (ensures entry_valid s bc eq other t cache k)

val lemma_unused (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (t:BG.scope_demands) (cache:I.index_tree U.judgment) (k:nat)
  : Lemma (requires Nil? (BG.scope_demanded t k))
          (ensures entry_valid s bc eq other t cache k)

val lemma_steps (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                    (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                    (real:bool) (scoped:bool) (assertions:list expr) (count:nat) (t:BG.scope_demands)
                    (cache:I.index_tree U.judgment)
                    (sizes:I.index_tree nat) (k:nat) (entries:list U.binder_entry) (work:nat)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (real ==> RL.real_model s bc eq other) /\
                    T.truths s bc eq other assertions /\
                    steps_ok real scoped assertions count t cache sizes k entries work /\
                    BS.entries_scoped t cache k entries /\
                    prefix_valid s bc eq other t cache k)
          (ensures prefix_valid s bc eq other t cache (k + L.length entries))


val lemma_replay_with (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                      (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                      (real:bool) (assertions:list expr) (c:U.binder_certificate) (concl:U.judgment)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    (real ==> RL.real_model s bc eq other) /\
                    T.truths s bc eq other assertions /\ replay_with real assertions c concl == Replayed)
          (ensures BS.binder_judgment_scoped [] concl /\
                   holds_at s bc eq other [] (T.empty_environment (S.signature s)) concl)

val lemma_replay (#base:sort -> Type0) (s:S.checked_schema) (bc:S.boolean_carrier base)
                 (eq:T.scalar_model base) (other:V.interpretation base (S.signature s))
                 (assertions:list expr) (c:U.binder_certificate) (concl:U.judgment)
  : Lemma (requires Q.forall_model s bc other /\ E.exists_model s bc other /\
                    T.truths s bc eq other assertions /\ replay assertions c concl == Replayed)
          (ensures BS.binder_judgment_scoped [] concl /\
                   holds_at s bc eq other [] (T.empty_environment (S.signature s)) concl)
