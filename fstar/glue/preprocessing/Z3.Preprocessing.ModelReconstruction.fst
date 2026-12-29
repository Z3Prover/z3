module Z3.Preprocessing.ModelReconstruction

(*
   F* formalization of the core soundness property of
   `src/ast/simplifiers/model_reconstruction_trail.cpp`, the
   cross-cutting mechanism every `ast/simplifiers` preprocessor relies
   on to reconstruct a model of the *original* (pre-simplification)
   formula set from a model of the *simplified* one.

   Correspondence with the `.cpp`:

     `model_reconstruction_trail` ~ a stack of `trail` entries, each
     produced when a simplifier eliminates a symbol (or sub-formula)
     from the problem: `replace_vars_trail`/`updt_trail` register a
     substitution for an eliminated symbol `f` by its definition
     (`add(f, def, dep)`, see `add_vars`/`append`), `hide_trail`
     registers that `f` should not be reported in the final model, and
     the "loose" variants (`is_loose_subst`/`is_loose_constraint`)
     re-insert a removed formula instead of extending the model when
     its free variables are still relevant.

     `replay` ~ walks the trail newest-to-oldest, and for every `def`
     entry extends the *model being built* by assigning the eliminated
     symbol's interpretation from its definition, evaluated in the
     model built so far -- i.e. exactly the `update_interp`/
     `macro_interp` construction below, iterated.

   Scope decision for this first pass: `model_reconstruction_trail.cpp`
   supports eliminating function symbols of arbitrary arity
   (`is_def()`, via `macro_replacer`, substituting `f(x1..xn)` by a
   body with xi's as formal parameters) as well as plain ground
   substitutions (`is_subst()`, via `expr_replacer`, substituting one
   *closed* sub-term by another -- the case already modeled by
   `Z3.Preprocessing.Simplifier.subst`/`lemma_subst_cong`). This first pass
   formalizes the arity-0 case precisely (`f` an eliminated constant,
   `def` a closed definition) -- the case `propagate_values.cpp`,
   `solve_eqs.cpp`, `solve_context_eqs.cpp` and `extract_eqs.cpp`
   actually produce (a shared constant/atom found equal to a closed
   value) -- and states it as the new, model-reconstruction-specific
   fact this file adds beyond `lemma_subst_cong`: rather than fixing an
   interpretation and relating two *terms* under it (what
   `lemma_subst_cong` does), model reconstruction fixes a *term
   rewrite* (the elimination that already happened) and relates two
   *interpretations* -- the one found for the simplified problem, and
   its canonical extension for the original one -- showing the
   extension is forced to agree with syntactic substitution. General
   positive-arity macro definitions (`is_def()` with arity > 0,
   requiring De Bruijn index shifting of `def` under nested binders
   when inlined) and the "loose" re-insertion branches (a scheduling
   decision about *which* removed formulas must be re-examined, not a
   soundness-relevant rewrite) are deferred, see
   `MODEL_RECONSTRUCTION_REPORT.md`.
*)

open Z3.Ast.Syntax
open Z3.Preprocessing.Simplifier

(* ----------------------------------------------------------------- *)
(* Interpretation extension                                            *)
(* ----------------------------------------------------------------- *)

/// `update_interp i f g` is the interpretation agreeing with `i` on
/// every symbol except the uninterpreted `f`, whose interpretation is
/// replaced by `g` -- the semantic counterpart of
/// `generic_model_converter::add(f, def)` installing a new entry for
/// `f` in the model being reconstructed (`model_reconstruction_trail.cpp`'s
/// `get_model_converter`/`append`, and ultimately
/// `generic_model_converter::convert`'s per-symbol model update).
let lemma_update_interp_same (#value:Type) (i:interpretation value)
    (f:func_decl{is_uninterp_decl f}) (g:list value -> GTot value) (rho:env value)
  : Lemma (eval (update_interp i f g) (App f []) rho == g [])
  = ()

/// Any symbol other than `f` keeps its old interpretation under
/// `update_interp i f g` -- the "update does not disturb other
/// entries" fact, needed below to push the update through the
/// structural cases of `eval` that do not touch `f`.
let lemma_update_interp_other (#value:Type) (i:interpretation value)
    (f:func_decl{is_uninterp_decl f}) (g:list value -> GTot value)
    (f':func_decl{is_uninterp_decl f'}) (args:list value)
  : Lemma (requires f' <> f)
          (ensures (update_interp i f g).uninterp_app f' args == i.uninterp_app f' args)
  = ()

(* ----------------------------------------------------------------- *)
(* The model-reconstruction theorem (arity-0 case)                     *)
(* ----------------------------------------------------------------- *)

/// A term matching an arity-0 domain against `sorts_match` must
/// itself have no arguments -- unfolds `sorts_match`'s definition on
/// a concrete `args` shape (an explicit case split, since F*'s SMT
/// encoding does not unfold a recursive boolean function's equations
/// on its own). Used below to turn `wf (App f args)` together with
/// `f.domain = []` into `args == []`.
let lemma_sorts_match_nil (args:list expr)
  : Lemma (requires sorts_match args [] == true) (ensures args == [])
  = match args with
    | [] -> ()
    | _ :: _ -> ()

/// `macro_interp i0 def rho` is the interpretation `f` is given by a
/// `def` entry: `f`'s (unique, arity-0) value is `def` evaluated under
/// the model built so far (`i0`). Since `def` is required closed
/// (`closed def`), the particular environment `eval` is run under is
/// irrelevant (`lemma_closed_eval_env_irrelevant`), so `rho` is an
/// arbitrary ambient environment supplied by the caller purely to
/// have *some* `env value` to evaluate under -- `value` is otherwise
/// left fully abstract, so no environment can be conjured up without
/// one. This mirrors that `model_converter` entries are closed,
/// ground replacement terms (`def` comes from `ast_manager`'s
/// top-level `expr*`, with no free/dangling de Bruijn indices), so in
/// practice the choice of `rho` never matters (see
/// `lemma_macro_interp_env_irrelevant` below).
let lemma_macro_interp_env_irrelevant (#value:Type) (i0:interpretation value)
    (def:expr) (rho1 rho2:env value)
  : Lemma (requires quant_extensional i0 /\ closed def)
          (ensures macro_interp i0 def rho1 [] == macro_interp i0 def rho2 [])
  = lemma_closed_eval_env_irrelevant i0 def 0 rho1 rho2

/// The model-reconstruction theorem for an eliminated constant: let
/// `f` be an uninterpreted constant (`is_uninterp_decl f`, `f.domain
/// = []`) and `def` a *closed* definition for it. Build `i1` from
/// `i0` by `macro_interp` (`f`'s slot now holds `def`'s value under
/// `i0`, exactly `generic_model_converter::convert`'s per-entry model
/// update). Then, for *any* host expression `e`, evaluating `e` under
/// the extended model `i1` agrees with evaluating `e` with every
/// occurrence of `f` syntactically replaced by `def` (`subst e (App f
/// []) def`), evaluated under the un-extended `i0`.
///
/// This is the soundness argument the `.cpp`'s trail replay silently
/// relies on: the simplifier eliminated `f` from the problem by
/// rewriting every formula `e` mentioning it to `subst e (App f [])
/// def` (that rewritten formula is what later simplification passes,
/// and finally the solver, actually see); `i0` is a model *of the
/// rewritten problem*. This theorem shows the canonical extension
/// `i1` of `i0` -- the one the trail's replay step constructs -- is a
/// model of `e` itself, i.e. of the *original*, pre-elimination
/// formula, for every `e` whose rewritten form `i0` already
/// satisfies. Composing this lemma along the whole trail (oldest
/// elimination applied first, extending the model one symbol at a
/// time, exactly as `replay` iterates) reconstructs a model of the
/// fully original, pre-simplification problem from a model of the
/// final simplified one.
(* `rho0` and `rho` are deliberately two separate environment
   parameters: `rho0` is only ever used to seed `macro_interp` (i.e.
   to evaluate the *closed* `def`), so its choice is semantically
   irrelevant and it is held fixed throughout the recursion below
   (`i1` is built from `rho0` once, and is the same syntactic
   interpretation at every recursive call); `rho` is the environment
   `e` itself is evaluated under, which does change -- shifted by
   `vs` -- when recursing under a `Quantifier`. Conflating the two
   (reusing `rho`'s shifted copy to also rebuild `i1`) would make
   `i1` a *different* interpretation at each recursion depth, which
   `eval`'s plain (non-extensional) function type cannot be shown
   equal to the outer `i1` without an extra functional-extensionality
   argument; keeping `rho0` fixed sidesteps that entirely. *)
let rec lemma_eval_args_length (#value:Type) (i:interpretation value) (subs:list expr) (rho:env value)
  : Lemma (ensures List.Tot.length (eval_args i subs rho) == List.Tot.length subs)
  = match subs with
    | [] -> ()
    | _ :: subs' -> lemma_eval_args_length i subs' rho

/// A list `eval`'d element-by-element agrees with evaluating the
/// corresponding source expression at the same index -- a routine
/// `List.Tot.index`/`eval_args` commutation fact, needed to relate
/// `inst`'s `Var idx` case (which looks up `subs` syntactically) to
/// `shift`'s `vs` lookup (which looks up the already-`eval`'d values).
let rec lemma_eval_args_index (#value:Type) (i:interpretation value) (subs:list expr) (idx:nat{idx < List.Tot.length subs}) (rho:env value)
  : Lemma (ensures List.Tot.length (eval_args i subs rho) == List.Tot.length subs /\
                    List.Tot.index (eval_args i subs rho) idx == eval i (List.Tot.index subs idx) rho)
  = lemma_eval_args_length i subs rho;
    match subs with
    | a :: subs' -> if idx = 0 then () else lemma_eval_args_index i subs' (idx - 1) rho

/// The substitution-evaluation commutation theorem for `inst`: under
/// `no_quantifier def` and `closed_at (List.length subs) def` (`def`'s
/// only free references are its `n` formal parameters) and
/// `closed_at_args 0 subs` (every substituted-in expression is
/// closed/ground), evaluating `inst subs def` agrees with evaluating
/// `def` directly in an environment where the formal parameters are
/// bound to `subs`'s (already-`eval`'d) values -- exactly `shift
/// (eval_args i subs rho) rho`, reusing `Z3.Ast.Syntax.shift` precisely
/// because `inst`, under `no_quantifier def`, never needs to track any
/// depth beyond 0.
let rec lemma_closed_at_args_index (d:nat) (args:list expr) (idx:nat{idx < List.Tot.length args})
  : Lemma (requires closed_at_args d args)
          (ensures closed_at d (List.Tot.index args idx))
  = match args with
    | a :: args' -> if idx = 0 then () else lemma_closed_at_args_index d args' (idx - 1)

/// Syntactic counterpart of `lemma_inst_eval`: substituting closed
/// expressions into a quantifier-free, arity-matched `def` yields a
/// closed result -- needed to re-apply `lemma_inst_eval` at nested
/// (already macro-expanded) occurrences of `f` below.
let rec lemma_inst_closed (subs:list expr) (def:expr)
  : Lemma (requires no_quantifier def /\
                     closed_at (List.Tot.length subs) def /\ closed_at_args 0 subs)
          (ensures closed_at 0 (inst subs def))
  = match def with
    | Var idx _ -> if idx < List.Tot.length subs then lemma_closed_at_args_index 0 subs idx
    | App f' args -> lemma_inst_closed_defargs subs args
    | Quantifier _ _ _ _ -> ()

and lemma_inst_closed_defargs (subs:list expr) (args:list expr)
  : Lemma (requires no_quantifier_args args /\
                     closed_at_args (List.Tot.length subs) args /\ closed_at_args 0 subs)
          (ensures closed_at_args 0 (inst_list subs args))
  = match args with
    | [] -> ()
    | a :: args' -> lemma_inst_closed subs a; lemma_inst_closed_defargs subs args'

/// Every occurrence of `f` within `e` (at any nesting depth, including
/// under `e`'s own quantifiers) is applied to closed/ground arguments
/// -- the precise well-formedness condition under which this section's
/// theorem applies (see the scope discussion above).
let rec lemma_closed_at_monotone (d1:nat) (d2:nat{d2 >= d1}) (e:expr)
  : Lemma (requires closed_at d1 e) (ensures closed_at d2 e) (decreases e)
  = match e with
    | Var _ _ -> ()
    | App _ args -> lemma_closed_at_monotone_args d1 d2 args
    | Quantifier _ bound_sorts _ body ->
      lemma_closed_at_monotone (d1 + List.Tot.length bound_sorts) (d2 + List.Tot.length bound_sorts) body
and lemma_closed_at_monotone_args (d1:nat) (d2:nat{d2 >= d1}) (args:list expr)
  : Lemma (requires closed_at_args d1 args) (ensures closed_at_args d2 args) (decreases args)
  = match args with
    | [] -> ()
    | a :: args' -> lemma_closed_at_monotone d1 d2 a; lemma_closed_at_monotone_args d1 d2 args'

/// `sorts_match` forces matching lengths -- needed to transport
/// `wf`'s `sorts_match args f.domain` into `List.Tot.length args =
/// List.Tot.length f.domain`.
let rec lemma_sorts_match_length (args:list expr) (dom:list sort)
  : Lemma (requires sorts_match args dom) (ensures List.Tot.length args == List.Tot.length dom)
  = match args, dom with
    | [], [] -> ()
    | a :: args', d :: dom' -> lemma_sorts_match_length args' dom'
    | _, _ -> ()

/// `expand_macro_args` does not change a list's length -- needed
/// alongside `lemma_sorts_match_length` to meet `lemma_inst_closed`'s
/// arity-matching hypothesis after expansion.
let rec lemma_expand_macro_args_length (f:func_decl) (def:expr) (args:list expr)
  : Lemma (ensures List.Tot.length (expand_macro_args f def args) == List.Tot.length args)
  = match args with
    | [] -> ()
    | a :: args' -> lemma_expand_macro_args_length f def args'

/// `expand_macro` preserves "closed at any depth `d`": expanding `f`'s
/// occurrences (each applied to absolutely closed, `closed_at 0`,
/// arguments, by `only_closed_f_args`, regardless of `e`'s own ambient
/// depth `d`) inside a `closed_at d` host `e` produces another
/// `closed_at d` expression -- needed so that a nested occurrence of
/// `f` (inside another occurrence's arguments, or beneath `e`'s own
/// quantifiers) still meets `lemma_inst_eval`'s `closed_at_args 0
/// subs` hypothesis after its own arguments have been expanded.
let rec lemma_expand_macro_closed (f:func_decl{is_uninterp_decl f}) (def:expr) (d:nat) (e:expr)
  : Lemma (requires no_quantifier def /\ closed_at (List.Tot.length f.domain) def /\
                     closed_at d e /\ only_closed_f_args f e /\ wf e)
          (ensures closed_at d (expand_macro f def e)) (decreases e)
  = match e with
    | Var _ _ -> ()
    | App f' args ->
      lemma_expand_macro_closed_args f def d args;
      if f' = f then begin
        (* `only_closed_f_args`'s own `App` case (this occurrence of
           `f`) gives `closed_at_args 0 args` *absolutely*, regardless
           of the ambient depth `d`; re-derive `expand_macro_args`'s
           closedness at depth `0` specifically from that (distinct
           from the depth-`d` fact already established above) to meet
           `lemma_inst_closed`'s requirement. *)
        lemma_expand_macro_closed_args f def 0 args;
        lemma_sorts_match_length args f'.domain;
        lemma_expand_macro_args_length f def args;
        lemma_inst_closed (expand_macro_args f def args) def;
        lemma_closed_at_monotone 0 d (inst (expand_macro_args f def args) def)
      end
    | Quantifier qk bound_sorts _ body ->
      lemma_expand_macro_closed f def (d + List.Tot.length bound_sorts) body

and lemma_expand_macro_closed_args (f:func_decl{is_uninterp_decl f}) (def:expr) (d:nat) (args:list expr)
  : Lemma (requires no_quantifier def /\ closed_at (List.Tot.length f.domain) def /\
                     closed_at_args d args /\ only_closed_f_args_args f args /\ wf_args args)
          (ensures closed_at_args d (expand_macro_args f def args)) (decreases args)
  = match args with
    | [] -> ()
    | a :: args' ->
      lemma_expand_macro_closed f def d a;
      lemma_expand_macro_closed_args f def d args'

/// The arity-`n` generalization of `macro_interp`: `f`'s interpretation
/// now genuinely depends on its argument list `vs` (unlike the
/// arity-0 `macro_interp`, which ignores its `list value` argument
/// entirely since it is always `[]`) -- `def` is evaluated with its
/// `n` formal parameters (`Var 0 .. Var (n-1)`) bound to `vs` via
/// `shift`, matching `inst`'s own convention for how `def`'s formal
/// parameters are indexed.
