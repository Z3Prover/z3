module Z3.Regex.ReplacePreimageLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics
module R = Z3.Regex.Semantics
module A = Z3.Seq.ReplaceAllDispatch
module L = FStar.List.Tot

type regex =
  | Zero
  | Epsilon
  | Chars : list int -> regex
  | Any
  | Cat : regex -> regex -> regex
  | Union : regex -> regex -> regex
  | Star : regex -> regex
  | Loop : regex -> nat -> nat -> regex

let rec language (r:regex) : GTot (R.lang int) =
  match r with
  | Zero -> R.re_empty
  | Epsilon -> R.re_to_re []
  | Chars xs -> R.re_of_pred (fun x -> L.mem x xs)
  | Any -> R.re_allchar
  | Cat x y -> R.re_concat (language x) (language y)
  | Union x y -> R.re_union (language x) (language y)
  | Star x -> R.re_star (language x)
  | Loop x lo hi -> R.re_loop (language x) lo hi

let rec literal (xs:list int) : regex =
  match xs with
  | [] -> Epsilon
  | [x] -> Chars [x]
  | x::rest -> Cat (Chars [x]) (literal rest)
let join (x y:regex) =
  match x,y with Chars xs,Chars ys -> Chars (L.append xs ys) | _ -> Union x y
let rec interval (lo:int) (count:nat) : Tot (list int) (decreases count) =
  if count=0 then [] else lo::interval (lo+1) (count-1)
let rec subset (xs ys:list int) : bool =
  match xs with [] -> true | x::rest -> L.mem x ys && subset rest ys
let rec equivalent (x y:regex) : Tot bool (decreases x) =
  match x,y with
  | Zero,Zero | Epsilon,Epsilon | Any,Any -> true
  | Zero,Chars [] | Chars [],Zero -> true
  | Chars xs,Chars ys -> subset xs ys && subset ys xs
  | Cat a b,Cat c d -> equivalent a c && equivalent b d
  | Union a b,Union c d ->
    (equivalent a c && equivalent b d) || (equivalent a d && equivalent b c)
  | Star a,Star b -> equivalent a b
  | Loop a lo hi,Loop b l h -> lo=l && hi=h && equivalent a b
  | _,_ -> false

let letter (p q x:int) = if x=p then q else x
let rec inverse_chars (p q:int) (xs:list int) : list int =
  match xs with
  | [] -> []
  | x::rest ->
    let tail=inverse_chars p q rest in
    if x=q then p::q::tail else if x=p then tail else x::tail
let rec inverse (p q:int) (r:regex) : regex =
  match r with
  | Chars xs -> Chars (inverse_chars p q xs)
  | Cat x y -> Cat (inverse p q x) (inverse p q y)
  | Union x y -> Union (inverse p q x) (inverse p q y)
  | Star x -> Star (inverse p q x)
  | Loop x lo hi -> Loop (inverse p q x) lo hi
  | _ -> r

val lemma_replace (p q:int) (xs:list int)
  : Lemma (A.replace_all xs [p] [q] == Q.map (letter p q) xs)
val lemma_interval (lo:int) (count:nat) (x:int)
  : Lemma (L.mem x (interval lo count) == (lo <= x && x < lo+count))
val lemma_join (x y:regex)
  : Lemma (R.equiv (language (join x y)) (R.re_union (language x) (language y)))
val lemma_literal (xs:list int)
  : Lemma (R.equiv (language (literal xs)) (R.re_to_re xs))
val lemma_equivalent (x y:regex)
  : Lemma (requires equivalent x y) (ensures R.equiv (language x) (language y))
val lemma_inverse (p q:int) (r:regex)
  : Lemma (requires p<>q)
          (ensures forall w. R.mem w (language (inverse p q r)) <==>
                             R.mem (Q.map (letter p q) w) (language r))
