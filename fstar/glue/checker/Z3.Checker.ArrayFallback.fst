module Z3.Checker.ArrayFallback

module P = Z3.Document.Syntax
module Array = Z3.Array.Document
module ArrayDefinition = Z3.Array.DefinitionDocument
module ArrayGround = Z3.Array.GroundDocument
module Definition = Z3.Definition.Document

let certified schema doc =
  candidates schema doc &&
  (Some? (Array.selected schema doc) ||
   (Definition.has_definition doc.P.entries &&
    (Some? (ArrayDefinition.selected schema doc) || Some? (ArrayGround.selected schema doc))))

let lemma_certified u schema doc symbols =
  if Some? (Array.selected schema doc) then Array.lemma_selected_certified u schema doc symbols
  else if Some? (ArrayDefinition.selected schema doc) then
    ArrayDefinition.lemma_selected_certified u schema doc symbols
  else ArrayGround.lemma_certified u schema doc symbols
