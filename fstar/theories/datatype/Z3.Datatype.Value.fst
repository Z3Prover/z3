module Z3.Datatype.Value

open Z3.Ast.Syntax
open FStar.List.Tot
module D = Z3.Ast.Scope
module L = FStar.List.Tot
module P = FStar.List.Tot.Properties

let rec lemma_sort_eq (a b:sort)
  : Lemma (ensures sort_eq a b <==> a == b) (decreases a) =
  match a, b with
  | ArraySort xs x, ArraySort ys y -> lemma_sort_list_eq xs ys; lemma_sort_eq x y
  | SortApp _ xs, SortApp _ ys -> lemma_sort_list_eq xs ys
  | _, _ -> ()

and lemma_sort_list_eq (xs ys:list sort)
  : Lemma (ensures sort_list_eq xs ys <==> xs == ys) (decreases xs) =
  match xs, ys with
  | x :: rest, y :: tail -> lemma_sort_eq x y; lemma_sort_list_eq rest tail
  | _, _ -> ()

let rec lemma_map_base (#a #b:sort -> Type0) (convert:(s:sort -> a s -> b s))
                       (sigma:signature) (s:sort) (v:tree a)
  : Lemma (has_sort sigma s (map_base convert v) == has_sort sigma s v) (decreases v) =
  match v with
  | Scalar _ _ -> ()
  | Constructor f xs -> lemma_map_base_fields convert sigma f.domain xs

and lemma_map_base_fields (#a #b:sort -> Type0) (convert:(s:sort -> a s -> b s))
                          (sigma:signature) (ss:list sort) (xs:list (tree a))
  : Lemma (fields_have_sorts sigma ss (map_base_fields convert xs) == fields_have_sorts sigma ss xs)
          (decreases xs) =
  match ss, xs with
  | s :: tail, x :: rest -> lemma_map_base convert sigma s x; lemma_map_base_fields convert sigma tail rest
  | _, _ -> ()

let rec lemma_fields_length (#base:sort -> Type0) (sigma:signature)
                            (ss:list sort) (vs:arguments base sigma ss)
  : Lemma (L.length vs == L.length ss) (decreases vs) =
  match ss, vs with
  | _ :: rest, _ :: tail -> lemma_fields_length sigma rest tail
  | _, _ -> ()

let rec lemma_fields_index (#base:sort -> Type0) (sigma:signature)
                           (ss:list sort) (vs:arguments base sigma ss)
                           (n:nat{n < L.length ss})
  : Lemma (ensures n < L.length vs /\ has_sort sigma (L.index ss n) (L.index vs n))
          (decreases vs) =
  match ss, vs with
  | _ :: rest, _ :: tail -> if n = 0 then () else lemma_fields_index sigma rest tail (n - 1)
  | _, _ -> ()

(* G1 typed-root prototype: the fallback is a ghost function, because a
   standard model may answer an ill-matched selector with an arbitrary
   (model-chosen, possibly ghost) value. A Tot fallback is still accepted. *)
let lemma_disjoint (#base:sort -> Type0) (f g:func_decl) (xs ys:list (tree base))
  : Lemma (requires f <> g) (ensures Constructor f xs =!= Constructor g ys) = ()

let lemma_injective (#base:sort -> Type0) (f:func_decl) (xs ys:list (tree base))
  : Lemma (Constructor f xs == Constructor f ys <==> xs == ys) = ()

let lemma_select_match (#base:sort -> Type0) (sigma:signature) (f:func_decl{L.mem f sigma})
                       (xs:arguments base sigma f.domain) (n:nat{n < L.length f.domain})
                       (fallback:value base sigma f.range -> GTot (value base sigma (L.index f.domain n)))
  : Lemma (ensures n < L.length xs /\
                   select sigma f n fallback (construct sigma f xs) == L.index xs n) =
  lemma_fields_index sigma f.domain xs n

let lemma_select_mismatch (#base:sort -> Type0) (sigma:signature) (f:func_decl{L.mem f sigma})
                          (n:nat{n < L.length f.domain})
                          (fallback:value base sigma f.range -> GTot (value base sigma (L.index f.domain n)))
                          (v:value base sigma f.range)
  : Lemma (requires not (recognize f v))
          (ensures select sigma f n fallback v == fallback v) =
  match v with Constructor _ _ -> () | _ -> ()

let lemma_reconstruct (#base:sort -> Type0) (sigma:signature) (f:func_decl)
                      (v:value base sigma f.range)
  : Lemma (requires recognize f v)
          (ensures Constructor f (fields v) == v /\
                   fields_have_sorts sigma f.domain (fields v))
  = match v with Constructor _ _ -> () | _ -> ()

let lemma_rebuild_from_selectors (#base:sort -> Type0) (sigma:signature)
                                (f:func_decl{L.mem f sigma})
                                (v:value base sigma f.range)
                                (xs:arguments base sigma f.domain{L.length xs = L.length f.domain})
                                (fallback:(n:nat{n < L.length f.domain} ->
                                  value base sigma f.range -> GTot (value base sigma (L.index f.domain n))))
  : Lemma (requires recognize f v /\
                    (forall (n:nat). n < L.length f.domain ==>
                      L.index xs n == select sigma f n (fallback n) v))
          (ensures construct sigma f xs == v) =
  lemma_reconstruct sigma f v;
  lemma_fields_length sigma f.domain (fields v);
  let at (n:nat)
    : Lemma (n < L.length xs ==> L.index xs n == L.index (fields v) n) =
    if n < L.length xs then lemma_select_match sigma f (fields v) n (fallback n) in
  FStar.Classical.forall_intro at;
  P.index_extensionality xs (fields v)

let rec lemma_constructor_member (sigma:signature) (s:sort) (f:func_decl)
  : Lemma (requires L.mem f sigma /\ f.range == s)
          (ensures L.mem f (constructors_of sigma s))
          (decreases sigma) =
  match sigma with
  | [] -> ()
  | g :: rest -> if f <> g then lemma_constructor_member rest s f

let lemma_exhaustive (#base:sort -> Type0) (sigma:signature) (s:sort)
                     (v:value base sigma s)
  : Lemma (requires datatype_sort sigma s)
          (ensures exists (f:func_decl). L.mem f (constructors_of sigma s) /\ recognize f v) =
  match v with
  | Constructor f _ -> lemma_constructor_member sigma s f
  | _ -> ()

let rec lemma_field_size (#base:sort -> Type0) (xs:list (tree base))
                         (n:nat{n < L.length xs})
  : Lemma (size (L.index xs n) <= fields_size xs) (decreases xs) =
  match xs with
  | _ :: rest -> if n = 0 then () else lemma_field_size rest (n - 1)
  | _ -> ()

let lemma_acyclic (#base:sort -> Type0) (f:func_decl) (xs:list (tree base))
                 (n:nat{n < L.length xs})
  : Lemma (ensures size (L.index xs n) < size (Constructor f xs) /\
                   L.index xs n =!= Constructor f xs) =
  lemma_field_size xs n

let rec lemma_descendant_size (#base:sort -> Type0) (path:list nat) (v w:tree base)
  : Lemma (requires descendant path v == Some w)
          (ensures size w <= size v /\ (path <> [] ==> size w < size v /\ w =!= v))
          (decreases path) =
  match path with
  | [] -> ()
  | n :: rest ->
    (match v with
     | Constructor _ xs ->
       lemma_field_size xs n;
       lemma_descendant_size rest (L.index xs n) w
     | _ -> ())

let lemma_quantifier_environments (#base:sort -> Type0) (sigma:signature)
                                  (i:interpretation base sigma)
                                  (left_scope right_scope:list sort)
                                  (rho:environment base sigma left_scope)
                                  (eta:environment base sigma right_scope)
                                  (k:quantifier_kind) (bound:list sort) (t:sort) (a b:expr)
  : Lemma (requires D.scoped (L.rev bound @ left_scope) a /\
                    D.scoped (L.rev bound @ right_scope) b /\
                    get_sort a == t /\ get_sort b == t /\ (k == Lambda_k \/ t == bool_sort) /\
                    (forall (vs:arguments base sigma (L.rev bound)).
                      evaluate sigma i (L.rev bound @ left_scope)
                        (extend sigma left_scope (L.rev bound) vs rho) a ==
                      evaluate sigma i (L.rev bound @ right_scope)
                        (extend sigma right_scope (L.rev bound) vs eta) b))
          (ensures evaluate sigma i left_scope rho (Quantifier k bound (quant_sort k bound t) a) ==
                   evaluate sigma i right_scope eta (Quantifier k bound (quant_sort k bound t) b)) =
  let left = evaluate_body sigma i left_scope rho bound a in
  let right = evaluate_body sigma i right_scope eta bound b in
  let pointwise (vs:arguments base sigma (L.rev bound))
    : Lemma (left vs == right vs) = () in
  FStar.Classical.forall_intro pointwise;
  assert (FStar.FunctionalExtensionality.feq_g left right);
  FStar.FunctionalExtensionality.extensionality_g
    (arguments base sigma (L.rev bound)) (fun _ -> tree base) left right;
  assert (left == right);
  assert (evaluate sigma i left_scope rho (Quantifier k bound (quant_sort k bound t) a) ==
          i.quantification k bound t (typed_body sigma bound t left));
  assert (evaluate sigma i right_scope eta (Quantifier k bound (quant_sort k bound t) b) ==
          i.quantification k bound t (typed_body sigma bound t right))

let lemma_quantifier_congruence (#base:sort -> Type0) (sigma:signature)
                                (i:interpretation base sigma)
                                (scope:list sort) (rho:environment base sigma scope)
                                (k:quantifier_kind) (bound:list sort) (t:sort) (a b:expr)
  : Lemma (requires D.scoped (L.rev bound @ scope) a /\ D.scoped (L.rev bound @ scope) b /\
                    get_sort a == t /\ get_sort b == t /\ (k == Lambda_k \/ t == bool_sort) /\
                    (forall (vs:arguments base sigma (L.rev bound)).
                      evaluate sigma i (L.rev bound @ scope)
                        (extend sigma scope (L.rev bound) vs rho) a ==
                      evaluate sigma i (L.rev bound @ scope)
                        (extend sigma scope (L.rev bound) vs rho) b))
          (ensures evaluate sigma i scope rho (Quantifier k bound (quant_sort k bound t) a) ==
                   evaluate sigma i scope rho (Quantifier k bound (quant_sort k bound t) b)) =
  lemma_quantifier_environments sigma i scope scope rho rho k bound t a b
