module Z3.Proof.DistinctRoot

open Z3.Ast.Syntax
module V = Z3.Datatype.Value
module S = Z3.Datatype.Signature
module T = Z3.Semantics.Core
module A = Z3.Proof.Distinct
module TR = Z3.Semantics.Model
module SR = Z3.Semantics.Agreement
module D = Z3.Ast.Scope
module K = Z3.Proof.DistinctSoundness

let rec distinct_from (#base:Z3.Ast.Syntax.sort -> Type0) (eq:T.scalar_equality base)
                      (v:V.tree base) (vs:list (V.tree base)) : GTot bool (decreases vs) =
  match vs with
  | [] -> true
  | w :: rest -> not (T.equal_tree eq v w) && distinct_from eq v rest

let rec distinct_values (#base:Z3.Ast.Syntax.sort -> Type0) (eq:T.scalar_equality base)
                        (vs:list (V.tree base)) : GTot bool (decreases vs) =
  match vs with
  | [] -> true
  | v :: rest -> distinct_from eq v rest && distinct_values eq rest

let standard_symbols (u:TR.uninterpreted) (sch:S.checked_schema)
                     (uf:TR.symbols u sch) : GTot (TR.symbols u sch) =
  { TR.apply = (fun f xs ->
      if A.distinct_declaration f then
        TR.boolean sch (distinct_values (SR.root_equality u) xs)
      else uf.TR.apply f xs);
    TR.lambda = uf.TR.lambda }

let lemma_root_inhabited (u:TR.uninterpreted) (sch:S.checked_schema)
                        (uf:TR.symbols u sch)
  : Lemma (TR.root_model u sch (TR.standard u sch (standard_symbols u sch uf))) =
  TR.lemma_standard_root u sch (standard_symbols u sch uf)

let lemma_preserves_other (u:TR.uninterpreted) (sch:S.checked_schema)
                          (uf:TR.symbols u sch) (f:func_decl{not (A.distinct_declaration f)})
                          (xs:TR.targuments u sch f.domain)
  : Lemma ((standard_symbols u sch uf).TR.apply f xs == uf.TR.apply f xs) = ()

let lemma_distinct_model (u:TR.uninterpreted) (sch:S.checked_schema)
                         (uf:TR.symbols u sch)
  : Lemma (K.model sch (TR.booleans u) (SR.root_scalars u)
             (TR.standard u sch (standard_symbols u sch uf))) =
  K.lemma_model sch (TR.booleans u) (SR.root_scalars u) (TR.standard u sch (standard_symbols u sch uf))
