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

let rec predicate (m:interpretation) (e:expr) : GTot bool (decreases %[e]) =
  match e with
  | App f [] ->
    if opcode f []=8 || opcode f []=13 then true
    else if opcode f []=9 then false else m.predicate e
  | App f [x] ->
    if opcode f [x]=1 then not (predicate m x)
    else if opcode f [x]=13 then conjunction m [x]
    else if opcode f [x]=983 then let n=element m x in 48<=n && n<=57 else m.predicate e
  | App f [x;y] ->
    let op=opcode f [x;y] in
    if op=980 then element m x<=element m y
    else if op=7 then element m x=element m y
    else if op=13 then conjunction m [x;y]
    else m.predicate e
  | App f xs -> if opcode f xs=13 then conjunction m xs else m.predicate e
  | _ -> m.predicate e
and conjunction (m:interpretation) (xs:list expr) : GTot bool (decreases %[xs]) =
  match xs with [] -> true | x::rest -> predicate m x && conjunction m rest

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

let lemma_binary_conjunction (m:interpretation) (x y:expr)
  : Lemma (conjunction m [x;y] == (predicate m x && predicate m y)) =
  assert (conjunction m [] == true);
  assert (conjunction m [y] == predicate m y)

let rec lemma_boolean (m:interpretation) (e:expr)
  : Lemma (match boolean e with Some b -> predicate m e == b | _ -> True)
    (decreases e) =
  match e with
  | App f [x] -> lemma_code m x; if opcode f [x]=1 then lemma_boolean m x
  | App f [x;y] ->
    lemma_code m x; lemma_code m y;
    if opcode f [x;y]=13 then lemma_binary_conjunction m x y;
    if opcode f [x;y]=13 && interval_false x y then lemma_interval m x y
    else if opcode f [x;y]=13 && interval_false y x then lemma_interval m y x
  | _ -> ()

let rec lemma_conjunction_append (m:interpretation) (xs ys:list expr)
  : Lemma (conjunction m (FStar.List.Tot.append xs ys) ==
      (conjunction m xs && conjunction m ys)) =
  match xs with [] -> () | _::rest -> lemma_conjunction_append m rest ys

let lemma_conjunction_shape (m:interpretation) (e:expr) (xs:list expr)
  : Lemma (requires (match e with App f args -> args=xs /\ opcode f args=13 | _ -> false))
    (ensures predicate m e == conjunction m xs) =
  match xs with [] -> () | [_] -> () | [_;_] -> () | _ -> ()

let rec lemma_clauses (m:interpretation) (fuel:nat) (e:expr)
  : Lemma (conjunction m (clauses fuel e) == predicate m e)
    (decreases %[fuel; 0]) =
  if fuel>0 then (
    lemma_boolean m e;
    match boolean e with
    | Some false -> lemma_boolean m (truth false)
    | Some true -> ()
    | None ->
      (match e with
       | App f xs ->
         if opcode f xs=13 then (
           lemma_conjunction_shape m e xs;
           lemma_clauses_many m (fuel-1) xs)
       | _ -> ()))
and lemma_clauses_many (m:interpretation) (fuel:nat) (xs:list expr)
  : Lemma (conjunction m (clauses_many fuel xs) == conjunction m xs)
    (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_clauses m fuel x;
    lemma_clauses_many m fuel rest;
    lemma_conjunction_append m (clauses fuel x) (clauses_many fuel rest)

let lemma_entailed (m:interpretation) (p q:expr)
  : Lemma (requires entailed p q /\ predicate m p) (ensures predicate m q) =
  match p,q with
  | App _ [_;c],App _ [_;upper] -> lemma_code m c; lemma_code m upper
  | _,_ -> ()

let rec lemma_without (m:interpretation) (p:expr) (xs:list expr)
  : Lemma (requires predicate m p)
    (ensures conjunction m (without p xs) == conjunction m xs) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_without m p rest;
    if entailed p x then lemma_entailed m p x

let lemma_normalize_boolean (m:interpretation) (e:expr)
  : Lemma (conjunction m (normalize_boolean e) == predicate m e) =
  lemma_clauses m 16 e;
  match clauses 16 e with
  | [] -> ()
  | x::rest -> if predicate m x then lemma_without m x rest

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
  if get_sort a=bool_sort then (
    lemma_boolean m a; lemma_boolean m b;
    lemma_normalize_boolean m a; lemma_normalize_boolean m b)
  else if get_sort a=char_sort then (lemma_normalize_character m a; lemma_normalize_character m b)
  else (lemma_normalize_word m a; lemma_normalize_word m b)
