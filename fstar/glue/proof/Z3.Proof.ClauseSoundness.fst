module Z3.Proof.ClauseSoundness

open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Clause
open Z3.Proof.Syntax
open Z3.Proof.Index
open FStar.List.Tot
module P = Z3.Document.Syntax
module L = FStar.List.Tot

(* This elaborator produces ordinary hypotheses, unit resolutions, and
   discharged lemmas. The document kernel checks every selected proof step;
   neither literal IDs nor the elaborator's propagation results are trusted. *)
