module Z3.Char.NativeDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax

let rec element (m:interpretation) (e:expr) : GTot character_value (decreases e) =
  match code e with
  | Some n -> n
  | None ->
    (match e with
     | App f [x] ->
       if opcode f [x]=982 then
         let n=word m x in if valid_code n then n else m.element e
       else m.element e
     | _ -> m.element e)
and word (m:interpretation) (e:expr) : GTot word_value (decreases e) =
  match numeral e with
  | Some n -> n
  | None ->
    (match e with
     | App f [x] -> if opcode f [x]=981 then element m x else m.word e
     | _ -> m.word e)

let rec predicate (m:interpretation) (e:expr) : GTot bool (decreases e) =
  match e with
  | App f [] ->
    if opcode f []=8 then true else if opcode f []=9 then false else m.predicate e
  | App f [x] ->
    if opcode f [x]=983 then let n=element m x in 48<=n && n<=57 else m.predicate e
  | App f [x;y] ->
    let op=opcode f [x;y] in
    if op=980 then element m x<=element m y
    else if op=7 then element m x=element m y
    else if op=13 then predicate m x && predicate m y
    else m.predicate e
  | _ -> m.predicate e

let lemma_code (m:interpretation) (e:expr)
  : Lemma (match code e with Some n -> element m e == n | _ -> True) = ()

let lemma_numeral (m:interpretation) (e:expr)
  : Lemma (match numeral e with Some n -> word m e == n | _ -> True) = ()

let lemma_interval (m:interpretation) (a b:expr)
  : Lemma (requires interval_false a b)
          (ensures not (predicate m a && predicate m b)) =
  match a,b with
  | App f [lo;x],App g [y;hi] -> lemma_code m lo; lemma_code m hi
  | _,_ -> ()

let lemma_boolean (m:interpretation) (e:expr)
  : Lemma (match boolean e with Some b -> predicate m e == b | _ -> True) =
  match e with
  | App f [x] -> lemma_code m x
  | App f [x;y] ->
    lemma_code m x; lemma_code m y;
    if opcode f [x;y]=13 && interval_false x y then lemma_interval m x y
    else if opcode f [x;y]=13 && interval_false y x then lemma_interval m y x
  | _ -> ()

let lemma_normalize_character (m:interpretation) (e:expr)
  : Lemma (element m (normalize_character e) == element m e) =
  match e with
  | App f [x] ->
    lemma_numeral m x;
    (match numeral x with
     | Some n -> if valid_code n then lemma_code m (character n)
     | None -> (match x with App g [c] -> () | _ -> ()))
  | _ -> ()

let lemma_normalize_word (m:interpretation) (e:expr)
  : Lemma (word m (normalize_word e) == word m e) =
  match e with
  | App f [x] ->
    lemma_code m x;
    (match code x with Some n -> lemma_numeral m (bits n) | _ -> ())
  | _ -> ()

let lemma_check (m:interpretation) (a b:expr) =
  if get_sort a=bool_sort then (lemma_boolean m a; lemma_boolean m b)
  else if get_sort a=char_sort then (lemma_normalize_character m a; lemma_normalize_character m b)
  else (lemma_normalize_word m a; lemma_normalize_word m b)
