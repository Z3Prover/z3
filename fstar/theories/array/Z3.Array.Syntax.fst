module Z3.Array.Syntax

open Z3.Ast.Syntax
open Z3.Ast.Tags
open Z3.Proof.Clause
open Z3.Bool.Rewrite
module L = FStar.List.Tot

let lemma_other_indices (guard a b u w stored k base k' original j v:expr)
  : Lemma (requires read_over_write_other guard a b /\
                    equality_parts guard == Some (u, w) /\
                    select_parts a == Some (stored, k) /\
                    select_parts b == Some (base, k') /\
                    store_parts stored == Some (original, j, v))
          (ensures base == original /\ k == k' /\ same_indices u w j k) = ()
