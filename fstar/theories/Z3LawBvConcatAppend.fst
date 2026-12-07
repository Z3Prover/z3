module Z3LawBvConcatAppend

#set-options "--fuel 3 --ifuel 2 --z3rlimit 80"

module BV = Z3BvTheory
module S = Z3SortedBv

(* A nonempty sequence, most significant word first. Each word carries
   its own width, so adjacent words need not have the same width. *)
type word_sequence =
  | Last : w:pos -> x:BV.bv w -> word_sequence
  | Prefix : w:pos -> x:BV.bv w -> rest:word_sequence -> word_sequence

let rec total_width (u:word_sequence) : Tot pos (decreases u) =
  match u with
  | Last w _ -> w
  | Prefix w _ rest -> w + total_width rest

let rec concatenate (u:word_sequence) : Tot (BV.bv (total_width u)) (decreases u) =
  match u with
  | Last _ x -> x
  | Prefix w x rest -> BV.bv_concat #w #(total_width rest) x (concatenate rest)

let rec append_words (u v:word_sequence)
  : Tot (r:word_sequence{total_width r == total_width u + total_width v}) (decreases u) =
  match u with
  | Last w x -> Prefix w x v
  | Prefix w x rest -> Prefix w x (append_words rest v)

private let lemma_concat_assoc (a b c:pos) (x:BV.bv a) (y:BV.bv b) (z:BV.bv c)
  : Lemma (BV.bv_concat #(a + b) #c (BV.bv_concat #a #b x y) z ==
           BV.bv_concat #a #(b + c) x (BV.bv_concat #b #c y z)) =
  S.lemma_concat_association_numbers b c x y z

let rec lemma_bv_concat_append (u v:word_sequence)
  : Lemma (ensures BV.bv_concat #(total_width u) #(total_width v)
                     (concatenate u) (concatenate v) == concatenate (append_words u v))
          (decreases u) =
  match u with
  | Last w x -> assert (append_words u v == Prefix w x v)
  | Prefix w x rest ->
    let tail = append_words rest v in
    assert (total_width tail == total_width rest + total_width v);
    assert (append_words u v == Prefix w x tail);
    lemma_bv_concat_append rest v;
    lemma_concat_assoc w (total_width rest) (total_width v) x (concatenate rest) (concatenate v)
