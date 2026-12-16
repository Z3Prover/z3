module Z3.Regex.ReplacePreimageLaws

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

module Q = Z3.Seq.Semantics
module R = Z3.Regex.Semantics
module A = Z3.Seq.ReplaceAllDispatch
module W = Z3.Regex.Rewrites
module L = FStar.List.Tot
module C = FStar.Classical

let rec lemma_replace (p q:int) (xs:list int) =
  match xs with [] -> () | _::rest -> lemma_replace p q rest

let rec lemma_interval (lo:int) (count:nat) (x:int)
  : Lemma (L.mem x (interval lo count) == (lo <= x && x < lo+count))
    (decreases count) =
  if count>0 then lemma_interval (lo+1) (count-1) x

let rec lemma_append (xs ys:list int) (x:int)
  : Lemma (L.mem x (L.append xs ys) == (L.mem x xs || L.mem x ys)) =
  match xs with [] -> () | _::rest -> lemma_append rest ys x

let lemma_join (x y:regex) =
  match x,y with
  | Chars xs,Chars ys ->
    let proof (w:list int)
      : Lemma (R.mem w (language (join x y)) <==>
               R.mem w (R.re_union (language x) (language y))) =
      match w with [c] -> lemma_append xs ys c | _ -> ()
    in C.forall_intro proof
  | _,_ -> ()

let rec lemma_literal (xs:list int) =
  match xs with
  | [] -> ()
  | [x] ->
    let proof (w:list int)
      : Lemma (R.mem w (language (literal xs)) <==> w==xs) =
      match w with [] | [_] | _::_::_ -> ()
    in C.forall_intro proof
  | x::rest ->
    lemma_literal rest;
    let forward (w:list int)
      : Lemma (requires R.mem w (language (literal xs))) (ensures w==xs) =
      let parts (u v:list int)
        : Lemma (requires w==Q.concat u v /\
                 R.mem u (language (Chars [x])) /\ R.mem v (language (literal rest)))
                (ensures w==xs) =
        match u with [_] -> () | _ -> ()
      in
      R.elim_concat (language (Chars [x])) (language (literal rest)) w (w==xs) parts
    in
    let backward (w:list int)
      : Lemma (requires w==xs) (ensures R.mem w (language (literal xs))) =
      R.intro_concat (language (Chars [x])) (language (literal rest)) w [x] rest
    in
    let proof (w:list int)
      : Lemma (R.mem w (language (literal xs)) <==> w==xs) =
      C.move_requires forward w; C.move_requires backward w
    in C.forall_intro proof

let rec lemma_subset (xs ys:list int) (x:int)
  : Lemma (requires subset xs ys /\ L.mem x xs) (ensures L.mem x ys) =
  match xs with [] -> () | _::rest -> if L.mem x rest then lemma_subset rest ys x

let rec lemma_equivalent (x y:regex) =
  match x,y with
  | Chars xs,Chars ys ->
    let proof (w:list int)
      : Lemma (R.mem w (language x) <==> R.mem w (language y)) =
      match w with
      | [c] ->
        if L.mem c xs then lemma_subset xs ys c;
        if L.mem c ys then lemma_subset ys xs c
      | _ -> ()
    in C.forall_intro proof
  | Cat a b,Cat c d ->
    lemma_equivalent a c; lemma_equivalent b d;
    W.lemma_concat_congr (language a) (language b) (language c) (language d)
  | Union a b,Union c d ->
    if equivalent a c && equivalent b d then
      (lemma_equivalent a c; lemma_equivalent b d)
    else (lemma_equivalent a d; lemma_equivalent b c)
  | Star a,Star b ->
    lemma_equivalent a b;
    let proof (w:list int)
      : Lemma (R.mem w (language x) <==> R.mem w (language y)) =
      C.move_requires (W.lemma_star_mono (language a) (language b)) w;
      C.move_requires (W.lemma_star_mono (language b) (language a)) w
    in C.forall_intro proof
  | Loop a lo hi,Loop b _ _ ->
    lemma_equivalent a b;
    let powers (n:nat) : Lemma (R.equiv (R.re_pow (language a) n) (R.re_pow (language b) n)) =
      let proof (w:list int)
        : Lemma (R.mem w (R.re_pow (language a) n) <==> R.mem w (R.re_pow (language b) n)) =
        C.move_requires (W.lemma_pow_mono (language a) (language b) n) w;
        C.move_requires (W.lemma_pow_mono (language b) (language a) n) w
      in C.forall_intro proof
    in C.forall_intro powers
  | _,_ -> ()

let rec lemma_chars (p q:int) (xs:list int) (c:int)
  : Lemma (requires p<>q)
          (ensures L.mem c (inverse_chars p q xs) == L.mem (letter p q c) xs) =
  match xs with [] -> () | _::rest -> lemma_chars p q rest c

let rec lemma_map_concat (p q:int) (xs ys:list int)
  : Lemma (Q.map (letter p q) (Q.concat xs ys) ==
           Q.concat (Q.map (letter p q) xs) (Q.map (letter p q) ys)) =
  match xs with [] -> () | _::rest -> lemma_map_concat p q rest ys

let rec lemma_map_split (p q:int) (xs prefix suffix:list int)
  : Lemma (requires Q.map (letter p q) xs == Q.concat prefix suffix)
          (ensures (let n=L.length prefix in
            xs==Q.concat (Q.take xs n) (Q.drop xs n) /\
            Q.map (letter p q) (Q.take xs n)==prefix /\
            Q.map (letter p q) (Q.drop xs n)==suffix)) (decreases prefix) =
  match prefix,xs with
  | [],_ -> ()
  | _::rest,_::tail -> lemma_map_split p q tail rest suffix
  | _,_ -> ()

let preimage (p q:int) (l:R.lang int) : R.lang int =
  fun w -> R.mem (Q.map (letter p q) w) l

let lemma_concat (p q:int) (x y:R.lang int)
  : Lemma (R.equiv (preimage p q (R.re_concat x y))
                   (R.re_concat (preimage p q x) (preimage p q y))) =
  let forward (w:list int)
    : Lemma (requires R.mem w (preimage p q (R.re_concat x y)))
            (ensures R.mem w (R.re_concat (preimage p q x) (preimage p q y))) =
    let goal=R.mem w (R.re_concat (preimage p q x) (preimage p q y)) in
    R.elim_concat x y (Q.map (letter p q) w) goal (fun u v ->
      lemma_map_split p q w u v;
      let n=L.length u in
      R.intro_concat (preimage p q x) (preimage p q y) w (Q.take w n) (Q.drop w n))
  in
  let backward (w:list int)
    : Lemma (requires R.mem w (R.re_concat (preimage p q x) (preimage p q y)))
            (ensures R.mem w (preimage p q (R.re_concat x y))) =
    let goal=R.mem w (preimage p q (R.re_concat x y)) in
    R.elim_concat (preimage p q x) (preimage p q y) w goal (fun u v ->
      lemma_map_concat p q u v;
      R.intro_concat x y (Q.map (letter p q) w)
        (Q.map (letter p q) u) (Q.map (letter p q) v))
  in
  let proof (w:list int)
    : Lemma (R.mem w (preimage p q (R.re_concat x y)) <==>
             R.mem w (R.re_concat (preimage p q x) (preimage p q y))) =
    C.move_requires forward w; C.move_requires backward w
  in C.forall_intro proof

let lemma_nil (p q:int) (w:list int)
  : Lemma (Q.map (letter p q) w==[] <==> w==[]) =
  match w with [] -> () | _::_ -> ()

let rec lemma_power (p q:int) (x y:R.lang int) (n:nat)
  : Lemma (requires R.equiv x (preimage p q y))
          (ensures R.equiv (R.re_pow x n) (preimage p q (R.re_pow y n)))
    (decreases n) =
  if n=0 then C.forall_intro (lemma_nil p q)
  else (
    lemma_power p q x y (n-1);
    lemma_concat p q y (R.re_pow y (n-1));
    W.lemma_concat_congr x (R.re_pow x (n-1))
      (preimage p q y) (preimage p q (R.re_pow y (n-1))))

let rec lemma_inverse (p q:int) (r:regex) =
  match r with
  | Chars xs ->
    let proof (w:list int)
      : Lemma (R.mem w (language (inverse p q r)) <==>
               R.mem (Q.map (letter p q) w) (language r)) =
      match w with [c] -> lemma_chars p q xs c | [] -> () | _::_::_ -> ()
    in C.forall_intro proof
  | Cat x y ->
    lemma_inverse p q x; lemma_inverse p q y;
    lemma_concat p q (language x) (language y);
    W.lemma_concat_congr (language (inverse p q x)) (language (inverse p q y))
      (preimage p q (language x)) (preimage p q (language y))
  | Union x y -> lemma_inverse p q x; lemma_inverse p q y
  | Star x ->
    lemma_inverse p q x;
    let proof (n:nat)
      : Lemma (R.equiv (R.re_pow (language (inverse p q x)) n)
                       (preimage p q (R.re_pow (language x) n))) =
      lemma_power p q (language (inverse p q x)) (language x) n
    in C.forall_intro proof
  | Loop x _ _ ->
    lemma_inverse p q x;
    let proof (n:nat)
      : Lemma (R.equiv (R.re_pow (language (inverse p q x)) n)
                       (preimage p q (R.re_pow (language x) n))) =
      lemma_power p q (language (inverse p q x)) (language x) n
    in C.forall_intro proof
  | Epsilon -> C.forall_intro (lemma_nil p q)
  | Any ->
    let proof (w:list int)
      : Lemma (R.mem w (language (inverse p q r)) <==>
               R.mem (Q.map (letter p q) w) (language r)) =
      match w with [] | [_] | _::_::_ -> ()
    in C.forall_intro proof
  | Zero -> ()
