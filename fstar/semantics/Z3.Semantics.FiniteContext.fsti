module Z3.Semantics.FiniteContext

open Z3.Ast.Syntax
module C = Z3.Semantics.Core
module D = Z3.Ast.Scope
module S = Z3.Datatype.Signature
module V = Z3.Datatype.Value
module L = FStar.List.Tot
module R = Z3.Proof.Clause
module A = Z3.Proof.Distinct

let model_value_tag : int = 930

let model_value_declaration (f:func_decl) : bool =
  f.decl_name = "model.value" && f.domain = [] &&
  f.interp = Some model_value_tag &&
  (match f.range with BaseSort _ -> true | _ -> false) &&
  (match f.int_params with [i] -> 0 <= i && i <= 4294967295 | _ -> false)

type context = list func_decl

let valid (ctx:context) : bool =
  L.length ctx <= 16 && L.for_all model_value_declaration ctx

let register (ctx:context) (f:func_decl) : option context =
  if not (valid ctx) then None
  else if f.interp <> Some model_value_tag then Some ctx
  else if not (model_value_declaration f) then None
  else if L.mem f ctx then Some ctx
  else if L.length ctx < 16 then Some (f :: ctx)
  else None

let rec collect (e:expr) (state:option context)
  : Tot (option context) (decreases e) =
  match state with
  | None -> None
  | Some ctx ->
    match e with
    | Var _ _ -> if valid ctx then Some ctx else None
    | Quantifier _ _ _ body -> collect body state
    | App f args ->
      if f.interp = Some model_value_tag && args <> [] then None
      else collect_args args (register ctx f)

and collect_args (es:list expr) (state:option context)
  : Tot (option context) (decreases es) =
  match es with
  | [] -> state
  | e :: rest -> collect_args rest (collect e state)

let pair (ctx:context) (f g:func_decl) : bool =
  valid ctx && model_value_declaration f && model_value_declaration g &&
  L.mem f ctx && L.mem g ctx && f.range = g.range && f <> g

let result (ctx:context) (e:expr) : option bool =
  match e with
  | App op [App f []; App g []] ->
    if pair ctx f g then
      if op = R.eq_decl f.range then Some false
      else if A.distinct_app op [App f []; App g []] then Some true
      else None
    else None
  | _ -> None

let check_forward (ctx:context) (a b:expr) : bool =
  match result ctx a with
  | Some v -> b = (if v then R.true_expr else R.false_expr)
  | None -> false

let check (ctx:context) (a b:expr) : bool =
  check_forward ctx a b || check_forward ctx b a

let point_value (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (equality:C.scalar_model base)
    (other:V.interpretation base (S.signature s)) (f:func_decl)
  : GTot (option (V.tree base)) =
  if model_value_declaration f && D.scoped [] (App f [])
  then Some (C.evaluate s bc equality other (App f []))
  else None

(* Only points appearing in this finite context constrain the interpretation.
   In particular, no injection from all natural numbers into a carrier is required. *)
let admissible (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (equality:C.scalar_model base)
    (other:V.interpretation base (S.signature s)) (ctx:context) : prop =
  forall (f g:func_decl).
    L.mem f ctx /\ L.mem g ctx /\ f.range = g.range /\ f <> g ==>
    ~(point_value s bc equality other f == point_value s bc equality other g)

val lemma_empty (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (equality:C.scalar_model base)
    (other:V.interpretation base (S.signature s))
  : Lemma (valid [] /\ admissible s bc equality other [])

val lemma_pair (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (equality:C.scalar_model base)
    (other:V.interpretation base (S.signature s))
    (ctx:context) (f g:func_decl)
  : Lemma (requires pair ctx f g /\ admissible s bc equality other ctx)
          (ensures D.scoped [] (App f []) /\ D.scoped [] (App g []) /\
            ~(C.evaluate s bc equality other (App f []) ==
              C.evaluate s bc equality other (App g [])))

val lemma_result (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (equality:C.scalar_model base)
    (other:V.interpretation base (S.signature s))
    (ctx:context) (e:expr) (v:bool)
  : Lemma (requires result ctx e = Some v /\ admissible s bc equality other ctx)
          (ensures D.scoped [] e /\ get_sort e == bool_sort /\
            C.truth s bc equality other e == v)

val lemma_check_admissible (#base:sort -> Type0) (s:S.checked_schema)
    (bc:S.boolean_carrier base) (equality:C.scalar_model base)
    (other:V.interpretation base (S.signature s))
    (ctx:context) (a b:expr)
  : Lemma (requires check ctx a b /\ admissible s bc equality other ctx)
          (ensures D.scoped [] a /\ D.scoped [] b /\
            get_sort a == bool_sort /\ get_sort b == bool_sort /\
            C.evaluate s bc equality other a == C.evaluate s bc equality other b /\
            C.truth s bc equality other a == C.truth s bc equality other b)
