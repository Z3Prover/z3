module Z3.Util.RelationalReachability

open Z3.Ast.Syntax
open Z3.Proof.Syntax
module L = FStar.List.Tot

type relation_semantics = expr -> expr -> prop

let symmetric (rel:relation_semantics) : prop =
  forall (a b:expr). rel a b ==> rel b a

let transitive (rel:relation_semantics) : prop =
  forall (a b c:expr). rel a b /\ rel b c ==> rel a c

let reflexive (rel:relation_semantics) : prop =
  forall (a:expr). rel a a

let rec edges_hold (rel:relation_semantics) (r:relation) (js:list judgment)
  : Tot prop (decreases js) =
  match js with
  | [] -> True
  | j :: rest ->
    (match edge r j with Some (a, b) -> rel a b | None -> True) /\
    edges_hold rel r rest

val lemma_matching (rel:relation_semantics) (r:relation)
                       (a b:expr) (js:list judgment)
  : Lemma (requires edges_hold rel r js /\ matching r a b js)
          (ensures rel a b)


let rec arguments_related (rel:relation_semantics) (xs ys:list expr)
  : Tot prop (decreases xs) =
  match xs, ys with
  | [], [] -> True
  | x :: rest, y :: tail -> rel x y /\ arguments_related rel rest tail
  | _, _ -> False

val lemma_arguments (rel:relation_semantics) (r:relation)
                        (xs ys:list expr) (js:list judgment)
  : Lemma (requires reflexive rel /\ edges_hold rel r js /\ arguments_match r xs ys js)
          (ensures arguments_related rel xs ys)


let reachable_sound (rel:relation_semantics) (start:expr) (known:list expr) : prop =
  forall (e:expr). L.memP e known ==> rel start e

val lemma_extend (rel:relation_semantics) (start a b:expr) (known:list expr)
  : Lemma (requires transitive rel /\ reachable_sound rel start known /\
                    L.mem a known /\ rel a b)
          (ensures reachable_sound rel start (b :: known))

val lemma_extend_reachable (rel:relation_semantics) (r:relation) (start:expr)
                               (js:list judgment) (known:list expr)
  : Lemma (requires symmetric rel /\ transitive rel /\ edges_hold rel r js /\
                    reachable_sound rel start known)
          (ensures reachable_sound rel start (extend_reachable r js known))


val lemma_reachable (rel:relation_semantics) (r:relation) (start:expr)
                        (js:list judgment) (known:list expr) (fuel:nat)
  : Lemma (requires symmetric rel /\ transitive rel /\ edges_hold rel r js /\
                    reachable_sound rel start known)
          (ensures reachable_sound rel start (reachable fuel r js known))
