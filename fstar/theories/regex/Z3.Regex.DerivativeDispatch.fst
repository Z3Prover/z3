module Z3.Regex.DerivativeDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module M = Z3.Regex.MembershipDispatch
module G = Z3.Regex.GroundDispatch
module Q = Z3.Seq.GroundDispatch
module R = Z3.Regex.Semantics
module V = Z3.Datatype.Value

let lemma_directed (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr) =
  match view x with
  | Some (c, r) ->
    (match G.character c, M.singleton r with
     | Some n, Some s ->
       (match G.ground s with
        | Some xs ->
          G.lemma_ground word language element integer boolean predicate s xs;
          assert (c == Q.character n /\ Q.valid_character n);
          assert (element c == n);
          assert (forall w. R.mem w (language x) <==> n::w == xs);
          (match compute x with
           | Some (Some rest) ->
             (match M.singleton y with
              | Some t ->
                G.lemma_ground word language element integer boolean predicate t rest;
                assert (forall w. R.mem w (language y) <==> w == rest)
              | _ -> ())
           | Some None -> assert (forall w. ~(R.mem w (language y)))
           | _ -> ())
        | _ -> ())
     | _, _ -> ())
  | _ -> ()

let lemma_check_language (word:expr -> GTot (list int)) (language:expr -> GTot (R.lang int))
    (element:expr -> GTot int) (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr) =
  if directed x y then lemma_directed word language element integer boolean predicate x y
  else lemma_directed word language element integer boolean predicate y x

let lemma_check (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang int)))
    (word:expr -> GTot (list int)) (element:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (predicate:expr -> int -> bool) (x y:expr) =
  lemma_check_language word (S.typed_language sigma i rho project)
    element integer boolean predicate x y
