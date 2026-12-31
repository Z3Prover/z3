module Z3.Checker.DefinitionFallback

module Root = Z3.Document.Soundness
module Main = Z3.Checker.Main

let certified schema doc =
  match Main.check_definition schema doc with
  | Root.RootCertified -> true
  | _ -> false

let lemma_certified u schema doc model =
  Main.lemma_certified_definition u schema doc model
