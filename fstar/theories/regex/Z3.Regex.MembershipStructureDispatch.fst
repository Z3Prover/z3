module Z3.Regex.MembershipStructureDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Regex.RewriteDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module R = Z3.Regex.Semantics
module W = Z3.Seq.Semantics
module P = Z3.Seq.Rewrites
module V = Z3.Datatype.Value

let lemma_models (#a:eqtype) word element integer language boolean (e:expr)
  : Lemma (requires model #a word element integer language boolean)
    (ensures language e == S.meaning (S.view e) language /\
      (boolean e == true <==> M.meaning word language boolean e) /\
      integer e == C.integer_meaning word integer e /\
      boolean e == C.boolean_meaning word boolean e /\
      boolean e == boolean_meaning integer boolean e) = ()

let lemma_empty_length (#a:eqtype) (w:list a)
  : Lemma (W.len w == 0 <==> w == []) =
  match w with [] -> () | _ :: _ -> ()

let lemma_concat_empty (#a:eqtype) (x y:list a)
  : Lemma (requires W.concat x y == []) (ensures x == [] /\ y == []) =
  match x with [] -> () | _ :: _ -> ()

let lemma_nullable_concat (#t:eqtype) (a b:R.lang t)
  : Lemma (R.mem [] (R.re_concat a b) <==> R.mem [] a /\ R.mem [] b) =
  if R.mem [] (R.re_concat a b) then
    R.elim_concat a b [] (R.mem [] a /\ R.mem [] b)
      (fun x y -> lemma_concat_empty x y);
  if R.mem [] a /\ R.mem [] b then R.intro_concat a b [] [] []

let lemma_prefix_language (#a:eqtype) (p w:list a)
  : Lemma (R.mem w (R.re_concat (R.re_to_re p) R.re_full) <==> W.semantic_prefix p w) =
  W.lemma_semantic_prefix p w;
  if R.mem w (R.re_concat (R.re_to_re p) R.re_full) then
    R.elim_concat (R.re_to_re p) R.re_full w (W.is_prefix p w == true)
      (fun x y -> P.lemma_prefix_concat_intro x y);
  if W.is_prefix p w then (
    P.lemma_prefix_extract_reconstruct p w;
    R.intro_concat (R.re_to_re p) R.re_full w p (W.drop w (W.len p)))

let lemma_suffix_language (#a:eqtype) (p w:list a)
  : Lemma (R.mem w (R.re_concat R.re_full (R.re_to_re p)) <==> W.semantic_suffix p w) =
  W.lemma_semantic_suffix p w;
  if R.mem w (R.re_concat R.re_full (R.re_to_re p)) then
    R.elim_concat R.re_full (R.re_to_re p) w (W.is_suffix p w == true)
      (fun x y -> P.lemma_suffix_concat_intro x y);
  if W.is_suffix p w then (
    let tail = W.drop (W.reverse w) (W.len (W.reverse p)) in
    P.lemma_prefix_extract_reconstruct (W.reverse p) (W.reverse w);
    P.lemma_reverse_reverse w;
    P.lemma_reverse_reverse p;
    P.lemma_reverse_concat (W.reverse p) tail;
    R.intro_concat R.re_full (R.re_to_re p) w (W.reverse tail) p)

let rec lemma_known (#a:eqtype) word element integer language boolean (fuel:nat) (x r:expr)
  : Lemma (requires model #a word element integer language boolean /\ Q.sequence_sort (get_sort x))
    (ensures (match known fuel x r with
      | Some b -> (R.mem (word x) (language r) <==> b)
      | None -> True))
    (decreases fuel) =
  if fuel > 0 then (
    lemma_models word element integer language boolean r;
    match M.singleton r with
    | Some _ -> ()
    | None ->
      (match S.view r with
       | S.Star body ->
         FStar.Classical.exists_intro (fun n -> R.mem [] (R.re_pow (language body) n)) 0
       | S.Union a b | S.Inter a b ->
         lemma_known word element integer language boolean (fuel - 1) x a;
         lemma_known word element integer language boolean (fuel - 1) x b
       | S.Complement a -> lemma_known word element integer language boolean (fuel - 1) x a
       | S.Concat a b ->
         let z = Q.empty_expr (get_sort x) in
         assert (Q.view z == Q.Empty);
         assert (word z == []);
         lemma_known word element integer language boolean (fuel - 1) z a;
         lemma_known word element integer language boolean (fuel - 1) x b;
         lemma_known word element integer language boolean (fuel - 1) x a;
         lemma_known word element integer language boolean (fuel - 1) z b;
         if known (fuel - 1) z a = Some true && known (fuel - 1) x b = Some true
         then R.intro_concat (language a) (language b) (word x) [] (word x)
         else if known (fuel - 1) x a = Some true && known (fuel - 1) z b = Some true
         then (
           R.lemma_concat_empty_r (word x);
           R.intro_concat (language a) (language b) (word x) (word x) [])
       | _ -> ()))

let lemma_simple_member (#a:eqtype) word element integer language boolean (x r:expr)
  : Lemma (requires model #a word element integer language boolean /\
      Q.sequence_sort (get_sort x) /\ get_sort r == SortApp ReSymbol [get_sort x])
    (ensures boolean (simple_member x r) == true <==> R.mem (word x) (language r)) =
  lemma_models word element integer language boolean (simple_member x r)

let lemma_rewrite (#a:eqtype) word element integer language boolean e out =
  lemma_models word element integer language boolean e;
  lemma_models word element integer language boolean out;
  match M.view e with
  | M.Member x r ->
    lemma_models word element integer language boolean r;
    lemma_known word element integer language boolean 4 x r;
    if known 4 x r = None then
      (match choice_view r with
       | Some (p, a, b) ->
         lemma_models word element integer language boolean (choice p
           (match M.singleton a with Some y -> y | _ -> x)
           (match M.singleton b with Some y -> y | _ -> x))
       | None ->
         (match S.view r with
          | S.Concat a b ->
            if Q.view x = Q.Empty then (
              lemma_nullable_concat (language a) (language b);
              lemma_simple_member word element integer language boolean x a;
              lemma_simple_member word element integer language boolean x b)
            else (match M.singleton a, M.singleton b with
              | Some y, _ -> lemma_prefix_language (word y) (word x)
              | _, Some y -> lemma_suffix_language (word y) (word x)
              | _, _ -> ())
          | S.Option a | S.Union a _ ->
            lemma_models word element integer language boolean (empty_test x);
            lemma_models word element integer language boolean (C.length x);
            lemma_models word element integer language boolean (C.numeral 0);
            lemma_models word element integer language boolean (C.truth true);
            (match S.view r with
             | S.Option t -> lemma_models word element integer language boolean (M.member x t)
             | S.Union a b ->
               lemma_models word element integer language boolean (M.member x a);
               lemma_models word element integer language boolean (M.member x b)
             | _ -> ());
            lemma_empty_length (word x)
          | _ -> ()))
  | _ -> ()

let lemma_strip (#a:eqtype) word element integer language boolean (e:expr)
  : Lemma (requires model #a word element integer language boolean)
    (ensures boolean (M.strip e) == boolean e) =
  lemma_models word element integer language boolean e

let lemma_check_values (#a:eqtype) word element integer language boolean x y =
  lemma_strip word element integer language boolean x;
  lemma_strip word element integer language boolean y;
  if rewrite x = Some (M.strip y) then
    lemma_rewrite word element integer language boolean x (M.strip y)
  else lemma_rewrite word element integer language boolean y (M.strip x)

let lemma_check (#a:eqtype) (#base:sort -> Type0) sigma i rho project
    word element integer language boolean x y =
  lemma_check_values word element integer language boolean x y
