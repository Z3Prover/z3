module Z3.Checker.SkolemFirst

module Root = Z3.Document.Soundness
module Skolem = Z3.Quantifier.SkolemOnce

let certified schema doc =
  match Skolem.check schema doc with
  | Root.RootCertified -> true
  | _ -> false

let lemma_certified u schema doc model =
  Skolem.lemma_certified u schema doc model
