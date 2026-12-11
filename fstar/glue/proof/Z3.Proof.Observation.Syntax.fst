module Z3.Proof.Observation.Syntax

open Z3.Ast.Syntax
open Z3.Ast.Tags
module OS = Z3.Proof.Observation.Semantics

let lemma_decide_mp_oeq (#value:Type) (#domain:expr -> bool)
                        (vtrue:value) (denote:OS.denotation value domain)
                        (a:expr{domain a}) (relation:expr)
  : Lemma (requires Some? (decide_mp_oeq a relation) /\ denote a == vtrue /\
                    (match is_oeq relation with
                     | Some (s, t) -> domain s /\ domain t /\ OS.observations_agree vtrue denote s t
                     | None -> False))
          (ensures domain (Some?.v (decide_mp_oeq a relation)) /\
                   denote (Some?.v (decide_mp_oeq a relation)) == vtrue) =
  match is_oeq relation with
  | Some (s, t) -> OS.lemma_mp vtrue denote s t
  | None -> ()
