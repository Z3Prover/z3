module Z3.Regex.CharacterClassDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module P = Z3.Regex.CharacterPredicates
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value
module C = FStar.Classical

let rec lemma_parse (language:expr -> GTot (R.lang character))
    (fuel:nat) (e:expr) (a:class_value)
  : Lemma (requires model language /\ parse fuel e == Some a)
    (ensures forall w. R.mem w (language e) <==> accepts a w == true)
    (decreases fuel) =
  match range e with
  | Some (lo, hi) ->
    assert (language e == R.re_range (fun (c:character) -> lo <= c && c <= hi));
    assert (a == { other=false; singles=P.Between lo hi });
    let pointwise (w:list character)
      : Lemma (R.mem w (language e) <==> accepts a w == true) =
      match w with [c] -> () | _ -> () in
    C.forall_intro pointwise
  | None ->
    if H.view e = H.AllChar then (
      let pointwise (w:list character)
        : Lemma (R.mem w (language e) <==> accepts a w == true) =
        match w with [c] -> () | _ -> () in
      C.forall_intro pointwise)
    else match S.view e with
    | S.Empty | S.Full ->
      let pointwise (w:list character)
        : Lemma (R.mem w (language e) <==> accepts a w == true) =
        match w with [c] -> () | _ -> () in
      C.forall_intro pointwise
    | S.Complement x ->
      (match parse (fuel - 1) x with
       | Some b ->
         lemma_parse language (fuel - 1) x b;
         let pointwise (w:list character)
           : Lemma (R.mem w (language e) <==> accepts a w == true) =
           match w with [c] -> () | _ -> () in
         C.forall_intro pointwise
       | _ -> ())
    | S.Union x y | S.Inter x y | S.Diff x y | S.Xor x y ->
      (match parse (fuel - 1) x, parse (fuel - 1) y with
       | Some b, Some c ->
         lemma_parse language (fuel - 1) x b;
         lemma_parse language (fuel - 1) y c;
         let pointwise (w:list character)
           : Lemma (R.mem w (language e) <==> accepts a w == true) =
           match w with [c] -> () | _ -> () in
         C.forall_intro pointwise
       | _, _ -> ())
    | _ -> ()

let lemma_check_language (language:expr -> GTot (R.lang character)) (x y:expr) =
  match parse 16 x, parse 16 y with
  | Some a, Some b ->
    lemma_parse language 16 x a;
    lemma_parse language 16 y b;
    P.lemma_equivalent a.singles b.singles;
    let pointwise (w:list character)
      : Lemma (R.mem w (language x) <==> R.mem w (language y)) =
      match w with [c] -> () | _ -> () in
    C.forall_intro pointwise
  | _, _ -> ()

#push-options "--fuel 1 --ifuel 0"
let lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang character))) (x y:expr) =
  lemma_check_language (S.typed_language sigma i rho project) x y
#pop-options
