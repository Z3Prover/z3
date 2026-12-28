module Z3.Arith.Linear.Certificate

open Z3.Ast.Syntax
open Z3.Proof.Index
open FStar.List.Tot
module L = FStar.List.Tot
module A = Z3.Arith.Linear.Syntax

(* Native parameters are data, never a foreign checker verdict. *)
let rec lemma_read_many_acc (#a:Type) (n:nat) (p:parser a) (acc:list a) (ps:list raw_parameter)
  : Lemma (ensures read_many_acc n p acc ps ==
                   (match read_many n p ps with
                    | Some (xs, rest) -> Some (L.append (L.rev acc) xs, rest)
                    | None -> None))
          (decreases n) =
  if n = 0 then L.append_l_nil (L.rev acc)
  else match p ps with
       | Some (x, rest) ->
         lemma_read_many_acc (n - 1) p (x :: acc) rest;
         Z3.Util.List.lemma_rev_cons x acc;
         (match read_many (n - 1) p rest with
          | Some (xs, _) -> L.append_assoc (L.rev acc) [x] xs
          | None -> ())
       | None -> ()

let lemma_counted (#a:Type) (p:parser a) (ps:list raw_parameter)
  : Lemma (counted p ps == counted_spec p ps) =
  match read_uint ps with
  | Some (n, rest) -> if n <= L.length rest then lemma_read_many_acc n p [] rest else ()
  | None -> ()
