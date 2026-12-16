module Z3.Char.IntervalDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module N = Z3.Char.NativeDispatch
module D = Z3.Ast.Scope

let bound = Var 0 N.char_sort
let interval_body (e:expr) : option (N.character_value & N.character_value) =
  match e with
  | App f [App g [lo; x]; App h [y; hi]] ->
    if N.opcode f [App g [lo; x]; App h [y; hi]] <> 13 ||
       N.opcode g [lo; x] <> 980 || N.opcode h [y; hi] <> 980 ||
       x <> bound || y <> bound then None
    else (match N.code lo, N.code hi with
      | Some l, Some u -> Some (l, u)
      | _, _ -> None)
  | _ -> None
let classify (e:expr) : option bool =
  if e=N.truth true then Some true
  else if e=N.truth false then Some false
  else match e with
  | Quantifier Exists_k [s] range body ->
    if s<>N.char_sort || range<>bool_sort then None
    else (match interval_body body with Some (lo,hi) -> Some (lo<=hi) | _ -> None)
  | _ -> None
let check (a b:expr) =
  get_sort a=bool_sort && get_sort b=bool_sort &&
  Some? (arguments_budget 128 [a;b]) && D.scoped [] a && D.scoped [] b &&
  Some? (classify a) && classify a=classify b

noeq type interpretation = {
  character: N.character_value -> expr -> GTot N.character_value;
  boolean: N.character_value -> expr -> GTot bool;
}
let element (m:interpretation) (c:N.character_value) (e:expr) : GTot N.character_value =
  if e=bound then c
  else match N.code e with Some n -> n | _ -> m.character c e
let rec body_truth (m:interpretation) (c:N.character_value) (e:expr)
  : GTot bool (decreases e) =
  if e=N.truth true then true
  else if e=N.truth false then false
  else match e with
  | App f [x;y] ->
    let op=N.opcode f [x;y] in
    if op=980 then element m c x <= element m c y
    else if op=13 then body_truth m c x && body_truth m c y
    else m.boolean c e
  | _ -> m.boolean c e
let truth (m:interpretation) (e:expr) : GTot bool =
  match e with
  | Quantifier Exists_k [s] range body ->
    if s=N.char_sort && range=bool_sort then
      FStar.IndefiniteDescription.strong_excluded_middle
        (exists (c:N.character_value). body_truth m c body)
    else body_truth m 0 e
  | _ -> body_truth m 0 e

val lemma_classify (m:interpretation) (e:expr) (b:bool)
  : Lemma (requires classify e=Some b) (ensures truth m e==b)
val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures truth m a==truth m b)
