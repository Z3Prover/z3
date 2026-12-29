module Z3.Bv.Xnor

module L = FStar.List.Tot

// Each bit follows bit_blaster_tpl::mk_xnor (Boolean equivalence).
let binary (a b:bool) : bool = a = b

let rec fold (acc:bool) (rest:list bool) : Tot bool (decreases rest) =
  match rest with
  | [] -> acc
  | x :: tail -> fold (binary acc x) tail

// Z3's unary extension is complement, not the identity fold.
let evaluate (xs:list bool) : option bool =
  match xs with
  | [] -> None
  | [x] -> Some (not x)
  | x :: y :: rest -> Some (fold (binary x y) rest)

let rec xor (xs:list bool) : Tot bool (decreases xs) =
  match xs with
  | [] -> false
  | x :: rest -> x <> xor rest

let complemented (arity:nat) : bool = arity = 1 || arity % 2 = 0

val lemma_associative (a b c:bool)
  : Lemma (binary (binary a b) c == binary a (binary b c))

val lemma_fold (acc:bool) (rest:list bool)
  : Lemma (fold acc rest ==
      (if L.length rest % 2 = 0 then acc <> xor rest else not (acc <> xor rest)))

val lemma_evaluate (xs:list bool)
  : Lemma (requires Cons? xs)
          (ensures evaluate xs ==
            Some (if complemented (L.length xs) then not (xor xs) else xor xs))
