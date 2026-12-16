module Z3.Char.NativeDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module D = Z3.Ast.Scope
module L = FStar.List.Tot

let char_sort = SortApp CharSymbol []
let bits_sort = SortApp (BvSymbol 18) []
let valid_code (n:int) = 0 <= n && n <= 196607
type character_value = n:int{valid_code n}
type word_value = n:int{0 <= n && n < 262144}
let decl (op:int) (name:string) (domain:list sort) (range:sort) : func_decl =
  {decl_name=name; domain=domain; range=range; interp=Some op; int_params=[]}
let character (n:int) = App {(decl 423 "Char" [] char_sort) with int_params=[n]} []
let bits (n:int) = App {(decl 108 "bv" [] bits_sort) with int_params=[18;n]} []
let truth (b:bool) = App (decl (if b then 8 else 9) (if b then "true" else "false") [] bool_sort) []
let code (e:expr) : option character_value =
  match e with
  | App f [] ->
    (match f.int_params with [n] -> if valid_code n && e=character n then Some n else None | _ -> None)
  | _ -> None
let numeral (e:expr) : option word_value =
  match e with
  | App f [] ->
    (match f.int_params with
     | [18;n] -> if 0 <= n && n < 262144 && e=bits n then Some n else None
     | _ -> None)
  | _ -> None
let opcode (f:func_decl) (args:list expr) : nat =
  if f.domain <> L.map get_sort args then 0
  else if f=decl 13 "and" (L.map (fun _ -> bool_sort) args) bool_sort then 13
  else match f.interp,args with
  | Some 8, [] -> if f=decl 8 "true" [] bool_sort then 8 else 0
  | Some 9, [] -> if f=decl 9 "false" [] bool_sort then 9 else 0
  | Some 1, [_] -> if f=decl 1 "not" [bool_sort] bool_sort then 1 else 0
  | Some 13, [_;_] -> if f=decl 13 "and" [bool_sort;bool_sort] bool_sort then 13 else 0
  | Some 7, [_;_] -> if f=decl 7 "=" [char_sort;char_sort] bool_sort then 7 else 0
  | Some 980, [_;_] -> if f=decl 980 "char.<=" [char_sort;char_sort] bool_sort then 980 else 0
  | Some 981, [_] -> if f=decl 981 "char.to_bv" [char_sort] bits_sort then 981 else 0
  | Some 982, [_] -> if f=decl 982 "char.from_bv" [bits_sort] char_sort then 982 else 0
  | Some 983, [_] -> if f=decl 983 "char.is_digit" [char_sort] bool_sort then 983 else 0
  | _,_ -> 0
let interval_false (a b:expr) : bool =
  match a,b with
  | App f [lo;x], App g [y;hi] ->
    if opcode f [lo;x]<>980 || opcode g [y;hi]<>980 || x<>y then false
    else (match code lo,code hi with Some l,Some h -> h<l | _,_ -> false)
  | _,_ -> false
let rec boolean (e:expr) : Tot (option bool) (decreases e) =
  match e with
  | App f [] ->
    if opcode f []=8 then Some true else if opcode f []=9 then Some false else None
  | App f [x] ->
    if opcode f [x]=1 then
      (match boolean x with Some b -> Some (not b) | _ -> None)
    else if opcode f [x]<>983 then None
    else (match code x with Some n -> Some (48 <= n && n <= 57) | _ -> None)
  | App f [x;y] ->
    let op=opcode f [x;y] in
    if op=980 then
      if x=y || code x=Some 0 || code y=Some 196607 then Some true
      else (match code x,code y with Some a,Some b -> Some (a<=b) | _,_ -> None)
    else if op=7 then
      if x=y then Some true
      else (match code x,code y with Some a,Some b -> Some (a=b) | _,_ -> None)
    else if op=13 && (interval_false x y || interval_false y x) then Some false
    else None
  | _ -> None
let normalize_character (e:expr) : expr =
  match e with
  | App f [x] ->
    if opcode f [x]<>982 then e
    else (match numeral x with
          | Some n -> if valid_code n then character n else e
          | None ->
            (match x with App g [c] -> if opcode g [c]=981 then c else e | _ -> e))
  | _ -> e
let normalize_word (e:expr) : expr =
  match e with
  | App f [x] ->
    if opcode f [x]<>981 then e
    else (match code x with Some n -> bits n | _ -> e)
  | _ -> e
let rec clauses (fuel:nat) (e:expr) : Tot (list expr) (decreases %[fuel; 0]) =
  if fuel=0 then [e] else
  match boolean e with
  | Some true -> []
  | Some false -> [truth false]
  | None ->
    (match e with
     | App f xs -> if opcode f xs=13 then clauses_many (fuel-1) xs else [e]
     | _ -> [e])
and clauses_many (fuel:nat) (xs:list expr)
  : Tot (list expr) (decreases %[fuel; 1; xs]) =
  match xs with [] -> [] | x::rest -> L.append (clauses fuel x) (clauses_many fuel rest)
let entailed (p q:expr) =
  match p,q with
  | App f [x;c],App g [y;upper] ->
    if opcode f [x;c]<>7 || opcode g [y;upper]<>980 || x<>y then false
    else (match code c,code upper with Some n,Some k -> n<=k | _,_ -> false)
  | _,_ -> false
let rec without (p:expr) (xs:list expr) : Tot (list expr) =
  match xs with
  | [] -> []
  | x::rest -> if entailed p x then without p rest else x::without p rest
let prune (xs:list expr) =
  match xs with [] -> [] | x::rest -> x::without x rest
let normalize_boolean (e:expr) = prune (clauses 16 e)
let check (a b:expr) : bool =
  get_sort a=get_sort b && Some? (arguments_budget 128 [a;b]) &&
  D.scoped [] a && D.scoped [] b &&
  (if get_sort a=bool_sort then
     (Some? (boolean a) && boolean a=boolean b) || normalize_boolean a=normalize_boolean b
   else if get_sort a=char_sort then normalize_character a=normalize_character b
   else if get_sort a=bits_sort then normalize_word a=normalize_word b
   else false)

noeq type interpretation = {
  element:expr -> GTot character_value;
  word:expr -> GTot word_value;
  predicate:expr -> GTot bool;
}
val element (m:interpretation) (e:expr) : GTot character_value
val word (m:interpretation) (e:expr) : GTot word_value
val predicate (m:interpretation) (e:expr) : GTot bool
val conjunction (m:interpretation) (xs:list expr) : GTot bool
let equivalent (m:interpretation) (a b:expr) : prop =
  if get_sort a=bool_sort then predicate m a == predicate m b
  else if get_sort a=char_sort then element m a == element m b
  else word m a == word m b
val lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b)
