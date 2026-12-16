module Z3.Regex.ReplacePreimageDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module N = Z3.Regex.ReplacePreimageLaws
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module K = Z3.Regex.LoopDispatch
module M = Z3.Regex.MembershipDispatch
module G = Z3.Regex.GroundDispatch
module A = Z3.Seq.ReplaceAllDispatch
module C = Z3.Seq.ScalarDispatch
module R = Z3.Regex.Semantics
module W = Z3.Regex.Rewrites
module Classical = FStar.Classical

let lemma_models word language element integer boolean predicate e
  : Lemma (requires model word language element integer boolean predicate)
    (ensures language e==S.meaning (S.view e) language /\
      language e==H.meaning language boolean predicate e /\
      language e==K.meaning language e /\
      (boolean e==true <==> M.meaning word language boolean e)) = ()

let lemma_repetition (x y:R.lang int)
  : Lemma (requires R.equiv x y)
    (ensures R.equiv (R.re_star x) (R.re_star y) /\
      (forall lo hi. R.equiv (R.re_loop x lo hi) (R.re_loop y lo hi))) =
  let power (n:nat) : Lemma (R.equiv (R.re_pow x n) (R.re_pow y n)) =
    let proof (w:list int)
      : Lemma (R.mem w (R.re_pow x n) <==> R.mem w (R.re_pow y n)) =
      Classical.move_requires (W.lemma_pow_mono x y n) w;
      Classical.move_requires (W.lemma_pow_mono y x n) w
    in Classical.forall_intro proof
  in Classical.forall_intro power

let lemma_range_shape (fuel:nat) (r:expr) (out:N.regex) (a b:expr)
  : Lemma (requires decode fuel r==Some out /\
      (match S.view r with S.Empty | S.Epsilon | S.Union _ _ | S.Concat _ _ | S.Star _ -> false | _ -> true) /\
      M.singleton r==None /\ H.view r<>H.AllChar /\ G.range_view r==Some (a,b))
    (ensures decode_range a b==Some out) = ()

let lemma_range_language (l:R.lang int) (lo hi:int) (out:N.regex)
  : Lemma (requires range lo hi==Some out /\
      R.equiv l (R.re_range (G.range_test [lo] [hi])))
    (ensures R.equiv l (N.language out)) =
  let proof (w:list int)
    : Lemma (R.mem w l <==> R.mem w (N.language out)) =
    match w with [c] -> if lo<=hi then N.lemma_interval lo (hi-lo+1) c | _ -> ()
  in Classical.forall_intro proof

let lemma_range word language element integer boolean predicate r out a b
  : Lemma (requires model word language element integer boolean predicate /\
      G.range_view r==Some (a,b) /\ decode_range a b==Some out)
    (ensures R.equiv (language r) (N.language out)) =
  match G.ground a,G.ground b with
  | Some [lo],Some [hi] ->
    G.lemma_ground word language element integer boolean predicate a [lo];
    G.lemma_ground word language element integer boolean predicate b [hi];
    assert (R.equiv (language r) (R.re_range (G.range_test [lo] [hi])));
    lemma_range_language (language r) lo hi out
  | _,_ -> ()

let rec lemma_decode word language element integer boolean predicate fuel r out
  : Lemma (requires model word language element integer boolean predicate /\
                    decode fuel r==Some out)
          (ensures R.equiv (language r) (N.language out))
    (decreases fuel) =
  lemma_models word language element integer boolean predicate r;
  match S.view r with
  | S.Union x y | S.Concat x y ->
    (match decode (fuel-1) x,decode (fuel-1) y with
     | Some a,Some b ->
       lemma_decode word language element integer boolean predicate (fuel-1) x a;
       lemma_decode word language element integer boolean predicate (fuel-1) y b;
       if S.view r=S.Union x y then N.lemma_join a b
       else W.lemma_concat_congr (language x) (language y) (N.language a) (N.language b)
     | _,_ -> ())
  | S.Star x ->
    (match decode (fuel-1) x with
     | Some a ->
       lemma_decode word language element integer boolean predicate (fuel-1) x a;
       lemma_repetition (language x) (N.language a)
     | _ -> ())
  | S.Empty | S.Epsilon -> ()
  | _ ->
    (match M.singleton r with
     | Some x ->
       (match G.ground x with
        | Some xs ->
          G.lemma_ground word language element integer boolean predicate x xs;
          N.lemma_literal xs
        | _ -> ())
     | _ ->
       if H.view r=H.AllChar then () else
       match G.range_view r with
       | Some (a,b) ->
         lemma_range_shape fuel r out a b;
         lemma_range word language element integer boolean predicate r out a b
       | _ ->
         match K.view r with
         | K.Bounded x lo hi ->
           (match decode (fuel-1) x with
            | Some a ->
              lemma_decode word language element integer boolean predicate (fuel-1) x a;
              lemma_repetition (language x) (N.language a)
            | _ -> ())
         | _ -> ())

let lemma_subject word language element integer boolean predicate x r
  : Lemma (requires model word language element integer boolean predicate /\
                    get_sort x==Z3.Seq.GroundDispatch.string_sort)
    (ensures (let s,t=subject x r in
      R.mem (word x) (N.language r) <==> R.mem (word s) (N.language t))) =
  match A.view x with
  | Some (s,p,q) ->
    (match G.ground p,G.ground q with
     | Some [a],Some [b] ->
       if a<>b then (
         G.lemma_ground word language element integer boolean predicate p [a];
         G.lemma_ground word language element integer boolean predicate q [b];
         N.lemma_replace a b (word s);
         N.lemma_inverse a b r)
     | _,_ -> ())
  | _ -> ()

let lemma_membership word language element integer boolean predicate e s r
  : Lemma (requires model word language element integer boolean predicate /\
                    membership e==Some (s,r))
    (ensures boolean e==true <==> R.mem (word s) (N.language r)) =
  lemma_models word language element integer boolean predicate e;
  match M.view e with
  | M.Member x a ->
    (match decode 16 a with
     | Some b ->
       lemma_decode word language element integer boolean predicate 16 a b;
       lemma_subject word language element integer boolean predicate x b
     | _ -> ())
  | M.Equal x y ->
    (match G.ground y with
     | Some ys ->
       G.lemma_ground word language element integer boolean predicate y ys;
       N.lemma_literal ys;
       lemma_subject word language element integer boolean predicate x (N.literal ys)
     | _ -> ())
  | _ -> ()

let lemma_check_values word language element integer boolean predicate x y =
  if get_sort x=bool_sort then (
    lemma_models word language element integer boolean predicate x;
    lemma_models word language element integer boolean predicate y;
    match membership x,membership y with
    | Some (a,r),Some (b,s) ->
      lemma_membership word language element integer boolean predicate x a r;
      lemma_membership word language element integer boolean predicate y b s;
      N.lemma_equivalent r s
    | Some (a,r),None ->
      lemma_membership word language element integer boolean predicate x a r;
      N.lemma_equivalent r N.Zero
    | None,Some (b,s) ->
      lemma_membership word language element integer boolean predicate y b s;
      N.lemma_equivalent s N.Zero
    | _,_ -> ())
  else
    match decode 16 x,decode 16 y with
    | Some a,Some b ->
      lemma_decode word language element integer boolean predicate 16 x a;
      lemma_decode word language element integer boolean predicate 16 y b;
      N.lemma_equivalent a b
    | _,_ -> ()

let lemma_check (#base:sort -> Type0) sigma i rho project boolean_project
    word element integer boolean predicate x y =
  lemma_check_values word (S.typed_language sigma i rho project)
    element integer boolean predicate x y
