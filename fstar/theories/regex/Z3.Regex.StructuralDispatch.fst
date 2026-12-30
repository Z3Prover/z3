module Z3.Regex.StructuralDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open Z3.Ast.Tags
module S = Z3.Regex.RewriteDispatch
module H = Z3.Regex.ReverseDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module R = Z3.Regex.Semantics
module V = Z3.Datatype.Value
module W = Z3.Regex.Rewrites

let lemma_unary (#a:eqtype) (tag:int) (v:expr -> GTot (R.lang a)) (x:expr)
  : Lemma (requires tag = op_re_concat \/ tag = op_re_union \/ tag = op_re_inter \/
                   tag = op_re_diff \/ tag = op_re_xor)
          (ensures R.equiv (primitive tag v [x]) (v x)) =
  if tag = op_re_concat then R.lemma_concat_unit_r (v x)
  else if tag = op_re_union then W.lemma_union_empty_r (v x)
  else if tag = op_re_inter then W.lemma_inter_full_r (v x)
  else if tag = op_re_diff then ()
  else W.lemma_xor_empty_r (v x)

let lemma_nullable_full (#a:eqtype) (l:R.lang a)
  : Lemma (requires R.mem [] l)
          (ensures R.equiv (R.re_concat R.re_full l) R.re_full /\
                   R.equiv (R.re_concat l R.re_full) R.re_full) =
  let proof (w:list a) : Lemma
      (R.mem w (R.re_concat R.re_full l) /\ R.mem w (R.re_concat l R.re_full)) =
    R.lemma_concat_empty_r w;
    R.lemma_concat_empty_l w;
    R.intro_concat R.re_full l w w [];
    R.intro_concat l R.re_full w [] w
  in FStar.Classical.forall_intro proof

let lemma_epsilon (#a:eqtype) (l:R.lang a)
  : Lemma (requires R.mem [] l)
          (ensures R.equiv (R.re_inter (R.re_to_re []) l) (R.re_to_re [])) = ()

let lemma_option_nil (#a:eqtype) (l:R.lang a)
  : Lemma (R.mem [] (R.re_opt l)) = ()

let lemma_nonnullable (#a:eqtype) (l:R.lang a)
  : Lemma (requires ~(R.mem [] l))
          (ensures R.equiv (R.re_inter (R.re_to_re []) l) R.re_empty) = ()

let lemma_allchar_concat (#a:eqtype) (l:R.lang a)
  : Lemma (~(R.mem [] (R.re_concat R.re_allchar l))) =
  let refute (_:unit) : Lemma (requires R.mem [] (R.re_concat R.re_allchar l)) (ensures False) =
    R.elim_concat R.re_allchar l [] False (fun first last ->
      match first with [] -> () | _::_ -> ())
  in FStar.Classical.move_requires refute ()

let lemma_models (#a:eqtype) (word:expr -> GTot (list a))
    (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e:expr)
  : Lemma (requires model word v boolean predicate)
    (ensures v e == S.meaning (S.view e) v /\
      v e == H.meaning v boolean predicate e /\
      (Q.view e == Q.Empty ==> word e == []) /\
      (forall x. M.singleton e == Some x ==> v e == R.re_to_re (word x)) /\
      (boolean e == true <==> M.meaning word v boolean e)) = ()

let lemma_nullable (#a:eqtype) (word:expr -> GTot (list a))
    (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e:expr)
  : Lemma (requires model word v boolean predicate /\ nullable e)
          (ensures R.mem [] (v e)) =
  lemma_models word v boolean predicate e;
  match S.view e with
  | S.Star x -> R.lemma_star_nil (v x)
  | S.Option x -> lemma_option_nil (v x)
  | _ -> ()

let lemma_view_sort (e:expr)
  : Lemma (match S.view e with S.Opaque _ -> True | _ -> S.regex_sort (get_sort e)) =
  match e with App _ _ -> () | _ -> ()

let lemma_singleton_shape (e w:expr)
  : Lemma (requires M.singleton e == Some w)
          (ensures Q.sequence_sort (get_sort w) /\
                   get_sort e == SortApp ReSymbol [get_sort w]) =
  match e with App _ _ -> () | _ -> ()

let lemma_equal_empty_shape (w:expr)
  : Lemma (requires Q.sequence_sort (get_sort w))
          (ensures (let empty = Q.empty_expr (get_sort w) in
            Q.view empty == Q.Empty /\ get_sort empty == get_sort w /\
            M.view (C.equal empty w) == M.Equal empty w /\
            get_sort (C.equal empty w) == bool_sort)) = ()

let lemma_choose_shape (c x y:expr)
  : Lemma (requires get_sort c == bool_sort /\ S.regex_sort (get_sort x) /\
                   get_sort x == get_sort y)
          (ensures H.view (H.choose c x y) == H.Conditional c x y) = ()

let lemma_empty_shape (s:sort)
  : Lemma (requires S.regex_sort s)
          (ensures S.view (S.empty_expr s) == S.Empty /\
                   get_sort (S.empty_expr s) == s) = ()

let lemma_inter_singleton (#a:eqtype) (w:list a)
  : Lemma (R.equiv (R.re_inter (R.re_to_re []) (R.re_to_re w))
      (if w = [] then R.re_to_re [] else R.re_empty)) = ()

let lemma_epsilon_singleton (#a:eqtype) (word:expr -> GTot (list a))
    (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (epsilon other w:expr)
  : Lemma (requires model word v boolean predicate /\ S.view epsilon == S.Epsilon /\
                   M.singleton other == Some w)
          (ensures R.equiv (R.re_inter (v epsilon) (v other))
            (v (H.choose (C.equal (Q.empty_expr (get_sort w)) w)
                 epsilon (S.empty_expr (get_sort epsilon))))) =
  lemma_view_sort epsilon;
  lemma_singleton_shape other w;
  lemma_equal_empty_shape w;
  lemma_empty_shape (get_sort epsilon);
  let empty = Q.empty_expr (get_sort w) in
  let condition = C.equal empty w in
  let none = S.empty_expr (get_sort epsilon) in
  lemma_choose_shape condition epsilon none;
  lemma_models word v boolean predicate epsilon;
  lemma_models word v boolean predicate other;
  lemma_models word v boolean predicate empty;
  lemma_models word v boolean predicate condition;
  lemma_models word v boolean predicate none;
  lemma_models word v boolean predicate (H.choose condition epsilon none);
  lemma_inter_singleton (word w)

let lemma_epsilon_inter (#a:eqtype) (word:expr -> GTot (list a))
    (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (epsilon other out:expr)
  : Lemma (requires model word v boolean predicate /\ S.view epsilon == S.Epsilon /\
                   get_sort epsilon == get_sort other /\ epsilon_inter epsilon other == Some out)
          (ensures R.equiv (R.re_inter (v epsilon) (v other)) (v out)) =
  lemma_models word v boolean predicate epsilon;
  lemma_models word v boolean predicate other;
  lemma_models word v boolean predicate out;
  if nullable other then (
    lemma_nullable word v boolean predicate other;
    lemma_epsilon (v other))
  else match S.view other with
  | S.Concat x y ->
    lemma_models word v boolean predicate x;
    lemma_allchar_concat (v y);
    lemma_nonnullable (v other)
  | _ ->
    (match M.singleton other with
     | Some w ->
       lemma_epsilon_singleton word v boolean predicate epsilon other w
     | _ -> ())

let lemma_rewrite (#a:eqtype) (word:expr -> GTot (list a))
    (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (e out:expr) =
  lemma_models word v boolean predicate e;
  lemma_models word v boolean predicate out;
  match nary_view e with
  | Some (tag, [x]) -> lemma_unary tag v x
  | _ ->
    (match S.view e with
     | S.Concat x y ->
       lemma_models word v boolean predicate x;
       lemma_models word v boolean predicate y;
       if S.view x = S.Full && nullable y then (
         lemma_nullable word v boolean predicate y;
         lemma_nullable_full (v y))
       else if S.view y = S.Full && nullable x then (
         lemma_nullable word v boolean predicate x;
         lemma_nullable_full (v x))
       else (match H.view x, H.view y with
         | H.Conditional c a b, _ ->
           lemma_models word v boolean predicate (H.binary op_re_concat "re.++" a y);
           lemma_models word v boolean predicate (H.binary op_re_concat "re.++" b y)
         | _, H.Conditional c a b ->
           lemma_models word v boolean predicate (H.binary op_re_concat "re.++" x a);
           lemma_models word v boolean predicate (H.binary op_re_concat "re.++" x b)
         | _, _ -> ())
     | S.Inter x y ->
       if S.view x = S.Epsilon then
         lemma_epsilon_inter word v boolean predicate x y out
       else (
         R.lemma_inter_comm (v x) (v y);
         lemma_epsilon_inter word v boolean predicate y x out)
     | S.Complement x ->
       lemma_models word v boolean predicate x;
       if S.view x = S.Epsilon then (
         lemma_models word v boolean predicate (H.allchar_expr (get_sort e));
         W.lemma_compl_epsilon_is_plus_allchar #a)
       else (match H.view x with
         | H.Conditional c a b ->
           lemma_models word v boolean predicate (S.complement_expr (get_sort e) a);
           lemma_models word v boolean predicate (S.complement_expr (get_sort e) b)
         | _ -> ())
     | _ -> ())

let lemma_check_language (#a:eqtype) (word:expr -> GTot (list a))
    (v:expr -> GTot (R.lang a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (x y:expr) =
  if rewrite x = Some y then lemma_rewrite word v boolean predicate x y
  else lemma_rewrite word v boolean predicate y x

let lemma_check (#a:eqtype) (#base:sort -> Type0) (sigma:V.signature)
    (i:V.interpretation base sigma) (rho:V.environment base sigma [])
    (project:(s:sort -> V.value base sigma s -> GTot (R.lang a)))
    (word:expr -> GTot (list a)) (boolean:expr -> GTot bool)
    (predicate:expr -> a -> bool) (x y:expr) =
  lemma_check_language word (S.typed_language sigma i rho project) boolean predicate x y
