module Z3.Proof.BinderScope

open Z3.Ast.Syntax
open Z3.Proof.Syntax
open Z3.Proof.Index
module L = FStar.List.Tot

(* --- Scopes of binder entries ----------------------------------------------- *)

(* A certificate's entries are judgments at different binder depths: the
   premise of a quantifier-introduction entry is the body judgment, open under
   the entry's binders. `check_binder_entries` does not check scopes, so an
   entry whose variables disagree with the binders that bind them (for example
   `Var 0` annotated Bool under an Int binder) was accepted, and the Boolean
   wrapper of `binder_quantifier_step` could then certify a false equation
   between quantifiers. `binder_scoped` assigns every entry the scopes at which
   the root uses it and requires the entry's judgment to be scoped
   (`Z3.Definition.Syntax.scoped`) at each of them:

   * the root is an entry index and is used at the closed top-level scope `[]`;
   * an entry used at `scope` with binder sorts `bs` uses its premises at
     `L.rev bs @ scope` (`Var 0` is the last binder), any other entry at
     `scope` itself; every premise must be an earlier entry;
   * one entry may be used at several scopes (a closed subproof inside and
     outside a binder, or a shared body proof under different binders); it is
     checked at each. Entries the root does not use get no scope and no check.

   The scopes are collected backwards (premises precede their users). The
   forward check confirms, for every scope of every entry, that the entry's
   judgment is scoped there and that each premise is an earlier entry that was
   assigned the scope its user needs; it does not rely on the backward pass.
   `Z3.Proof.BinderScopeSoundness` proves what an accepted certificate then satisfies.

   Resources. Shared entries under differently nested binders can need
   exponentially many scopes, and `Z3.Definition.Syntax.scoped` walks expressions
   and sorts as trees (shared subterms and shared sorts are walked again).
   The guard is therefore bounded, and exceeding a bound rejects the
   certificate (the node keeps a pending obligation):

   * a DEMANDED (stored) scope has at most `binder_scope_limit` sorts,
     checked before it is built; an entry is assigned at most
     `binder_entry_scope_limit` scopes; at most `binder_demand_limit n`
     scopes are assigned for `n` entries;
   * both passes share one work budget, `binder_work_limit n` units, and
     every step is charged before it is taken: one unit per entry, per index
     lookup or update, per list cell counted or compared, per expression node
     walked, per sort node compared (both sorts are walked together, so a
     comparison costs at most the smaller unfolded sort), the lengths of both
     names (`name_length`, which equals `FStar.String.strlen`) before two
     base-sort names are compared, and one unit per variable index step;
     `2 m + 1` units to build the scope under `m` binders, also inside
     expressions, where scopes are not capped by `binder_scope_limit` but
     every cell built or indexed is charged; and `len + 2` units per assigned
     scope of length `len`.

   Stack. The guard's walks are loops (self tail calls, which the Cherry
   backend compiles to `goto`): the scope under `bs` is built by
   `scope_under`, which equals `L.rev bs @ scope`; the expression walk
   (`scoped_frames_within`) and the sort comparison (`sort_tasks_within`)
   keep their pending work on explicit worklists, with at most two new cells
   per step; every step on a sort task or an expression node, but a failing
   last one, is charged at least a unit, and popping a finished expression
   frame is free (one pop per frame, and frames are pushed only by the
   walk's start and by charged steps); the list and name counts are loops.
   They compute exactly the results and the work left of the recursive
   functions of 0ebb92579 (`Z3.Proof.BinderScopeSoundness.lemma_scope_under`,
   `lemma_scoped_same`, `lemma_sort_same`, `lemma_premise_scope_same`),
   whose recursion was as deep as the expression, the sort or the binder
   list on the Cherry backend. This is not a stack bound for the whole
   checker.
   `check_binder_entries`, which runs before the guard, is also a loop on
   the Cherry backend: its option binds are inlined
   (`Z3.Proof.Index.bind_opt`), so its recursive call is a self tail call.

   The units are an abstract count, not a time bound: a lookup in
   `Z3.Proof.Index.index_tree` costs up to `log2 n + 1` steps, and an integer
   (bignum) comparison or update is one primitive operation. The two names'
   lengths are computed before they are charged: both runtimes decode one
   character per UTF-8 lead byte (`runtime/ocaml/fStar_String.ml` decodes
   like the Cherry runtime; the OCaml build calls it in place of F*'s
   Batteries-based `list_of_string`), in as many steps as the count and
   about twice as many transient list cells (the decoded list and its
   reversal), and the count is at least a quarter of the name's bytes also
   for malformed UTF-8;
   the count is a tail-recursive loop, so it needs no stack proportional to
   the name. The uncharged work is therefore that of the two names of the
   one comparison whose charge exceeds the remaining budget (neither name
   need exceed it alone): at most the budget plus both names' bytes, up to
   constant factors. Comparing two names costs at most four units per
   charged character. Linear passes over the entry list itself (its length
   and reversal), and `check_binder_entries`, which runs before the guard,
   are not charged; the budget bounds the guard's own work. The guard only
   rejects certificates; it accepts nothing new. *)
