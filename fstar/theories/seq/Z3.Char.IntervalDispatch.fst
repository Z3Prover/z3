module Z3.Char.IntervalDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module N = Z3.Char.NativeDispatch

private let lemma_interval_body (m:interpretation) (c:N.character_value)
    (e:expr) (lo hi:N.character_value)
  : Lemma (requires interval_body e=Some (lo,hi))
    (ensures body_truth m c e==(lo<=c && c<=hi)) =
  match e with
  | App f [App g [l;x];App h [y;u]] -> ()
  | _ -> ()

private let lemma_interval_exists (m:interpretation) (e:expr)
    (lo hi:N.character_value)
  : Lemma (requires interval_body e=Some (lo,hi))
    (ensures (exists (c:N.character_value). body_truth m c e) <==> lo<=hi) =
  if lo<=hi then (
    lemma_interval_body m lo e lo hi;
    assert (body_truth m lo e);
    assert (exists (c:N.character_value). body_truth m c e))
  else
    let impossible (c:N.character_value)
      : Lemma (not (body_truth m c e)) =
      lemma_interval_body m c e lo hi
    in FStar.Classical.forall_intro impossible

let lemma_classify (m:interpretation) (e:expr) (b:bool) =
  if e<>N.truth true && e<>N.truth false then
    match e with
    | Quantifier Exists_k [s] range body ->
      (match interval_body body with
       | Some (lo,hi) -> lemma_interval_exists m body lo hi
       | _ -> ())
    | _ -> ()

let lemma_check (m:interpretation) (a b:expr) =
  match classify a with
  | Some value -> lemma_classify m a value; lemma_classify m b value
  | _ -> ()
