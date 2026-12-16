module Z3.Regex.CharacterClassDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module P = Z3.Regex.CharacterPredicates
module R = Z3.Regex.Semantics
module D = Z3.Ast.Scope
module V = Z3.Datatype.Value

type character = n:int{0 <= n /\ n <= 196607}
let endpoint (e:expr) : option character =
  match e with
  | App f [] ->
    (match f.int_params with
     | [n] ->
       if 0 <= n && n <= 196607 &&
          f = { (S.decl 422 "String" [] H.string_sort) with int_params=[n] }
       then Some n else None
     | _ -> None)
  | _ -> None
let range (e:expr) : option (character & character) =
  match e with
  | App _ [x; y] ->
    if H.view e = H.CharacterClass then
      (match endpoint x, endpoint y with Some a, Some b -> Some (a, b) | _ -> None)
    else None
  | _ -> None
type class_value = { other:bool; singles:P.predicate }
let union (a b:class_value) =
  { other=a.other || b.other; singles=P.Union a.singles b.singles }
let inter (a b:class_value) =
  { other=a.other && b.other; singles=P.Inter a.singles b.singles }
let complement (a:class_value) =
  { other=not a.other; singles=P.Complement a.singles }
let rec parse (fuel:nat) (e:expr) : Tot (option class_value) (decreases fuel) =
  if fuel = 0 || get_sort e <> H.string_regex_sort then None else
  match range e with
  | Some (a, b) -> Some { other=false; singles=P.Between a b }
  | None ->
    if H.view e = H.AllChar then Some { other=false; singles=P.Always }
    else match S.view e with
    | S.Empty -> Some { other=false; singles=P.Never }
    | S.Full -> Some { other=true; singles=P.Always }
    | S.Complement x ->
      (match parse (fuel - 1) x with Some a -> Some (complement a) | _ -> None)
    | S.Union x y | S.Inter x y | S.Diff x y | S.Xor x y ->
      (match parse (fuel - 1) x, parse (fuel - 1) y with
       | Some a, Some b ->
         Some (match S.view e with
           | S.Union _ _ -> union a b
           | S.Inter _ _ -> inter a b
           | S.Diff _ _ -> inter a (complement b)
           | _ -> union (inter a (complement b)) (inter (complement a) b))
       | _, _ -> None)
    | _ -> None
let check (x y:expr) =
  Some? (expression_budget 512 x) && Some? (expression_budget 512 y) &&
  D.scoped [] x && D.scoped [] y && get_sort x = get_sort y &&
  S.regex_sort (get_sort x) &&
  (match parse 16 x, parse 16 y with
   | Some a, Some b -> a.other = b.other && P.equivalent a.singles b.singles
   | _, _ -> false)
let accepts (a:class_value) (w:list character) : bool =
  match w with [c] -> P.evaluate a.singles c | _ -> a.other
let model (language:expr -> GTot (R.lang character)) : GTot prop =
  S.model language /\
  (forall (e:expr) (a b:character). range e == Some (a, b) ==>
    language e == R.re_range (fun (c:character) -> a <= c && c <= b)) /\
  (forall e. H.view e == H.AllChar ==> language e == R.re_allchar)

val lemma_parse (language:expr -> GTot (R.lang character))
    (fuel:nat) (e:expr) (a:class_value)
  : Lemma (requires model language /\ parse fuel e == Some a)
    (ensures forall w. R.mem w (language e) <==> accepts a w == true)
val lemma_check_language (language:expr -> GTot (R.lang character)) (x y:expr)
  : Lemma (requires model language /\ check x y)
    (ensures R.equiv (language x) (language y))
val lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang character))) (x y:expr)
  : Lemma (requires check x y /\ model (S.typed_language sigma i rho project) /\
      (forall (s:sort) (u v:V.value base sigma s).
        S.regex_sort s /\ R.equiv (project s u) (project s v) ==> u == v))
    (ensures V.evaluate sigma i [] rho x == V.evaluate sigma i [] rho y)
