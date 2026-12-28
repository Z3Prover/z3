module Z3.FloatingPoint.ConversionDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
open FStar.Real
module R = Z3.Proof.Clause
module A = Z3.Arith.Linear.Syntax
module B = Z3.Bv.Syntax
module F = Z3.FloatingPoint.RewriteDispatch
module V = Z3.FloatingPoint.Value
module E = Z3.FloatingPoint.Encoding

let choose (#a:Type) (fallback:a) (value:option a) : Tot a =
  match value with Some result -> result | None -> fallback

let rounded_value (m:interpretation) (s:sort) (rm:int) (q:E.rational) : GTot V.value =
  choose (m.rounded s rm q) (exact s q)

let lemma_choice_subterms (e:expr)
  : Lemma (match choice e with
           | Some (c, x, y) -> c << e /\ x << e /\ y << e
           | None -> True) =
  match e with App f [c; x; y] -> () | _ -> ()

let rec number (m:interpretation) (e:expr) : GTot V.value (decreases e) =
  match literal e with
  | Some value -> value
  | None ->
    lemma_choice_subterms e;
    (match choice e with
     | Some (c, x, y) -> if truth m c then number m x else number m y
     | None ->
       match e with
       | App f [x] ->
         if opcode f [x] = 952 then choose (m.base.floating e) (from_bits f.range (word m x))
         else if F.opcode f [x] = 905 then V.neg (number m x)
         else if F.opcode f [x] = 906 then V.absolute (number m x)
         else m.base.floating e
       | App f [x; y] ->
         let op = opcode f [x; y] in
         if op = 953 then
           (match A.numeral y with
            | Some q -> rounded_value m f.range (mode m x) q
            | None -> m.base.floating e)
         else if op = 954 || op = 955 then
           (match width (get_sort y) with
            | Some w ->
              let n = word m y in
              rounded_value m f.range (mode m x) ((if op = 954 then signed w n else n), 1)
            | None -> m.base.floating e)
         else if op = 956 then
           (match number m y with
            | V.NaN -> V.NaN
            | V.Infinity n -> V.Infinity n
            | V.Zero n -> V.Zero n
            | value ->
              (match ratio (get_sort y) value with
               | Some q -> rounded_value m f.range (mode m x) q
               | None -> m.base.floating e))
         else choose (m.base.floating e) (E.minimum (F.opcode f [x; y]) (number m x) (number m y))
       | App f [x; y; z] ->
         let op = opcode f [x; y; z] in
         if op = 951 then choose (m.base.floating e) (fields f.range (word m x) (word m y) (word m z))
         else if op = 957 then
           (match A.numeral y, A.numeral z with
            | Some q, Some (n, d) ->
              if d = 1 then
                (match scale q n with
                 | Some scaled -> rounded_value m f.range (mode m x) scaled
                 | None -> m.base.floating e)
              else m.base.floating e
            | _, _ -> m.base.floating e)
         else m.base.floating e
       | _ -> m.base.floating e)

and word (m:interpretation) (e:expr) : GTot int (decreases e) =
  match B.numeral e with
  | Some (_, n) -> n
  | None ->
    (match e with
     | App f [x] ->
       if opcode f [x] = 960 then
         (match dimensions (get_sort x) with
          | Some (eb, sb) -> choose (m.bits e) (E.encode eb sb (number m x))
          | None -> m.bits e)
       else m.bits e
     | App f [rm; x] ->
       let op = opcode f [rm; x] in
       if op = 958 || op = 959 then
         (match ratio (get_sort x) (number m x) with
          | Some q -> choose (m.bits e) (integer_bits f.range op q)
          | None -> m.bits e)
       else m.bits e
     | _ -> m.bits e)

and mode (m:interpretation) (e:expr) : GTot int (decreases e) =
  match F.rounding_literal e with
  | Some n -> n
  | None ->
    (match e with
     | App f [x] ->
       if opcode f [x] = 962 then
         let n = word m x in
         if 0 <= n && n <= 4 then n else m.base.rounding e
       else m.base.rounding e
     | _ -> m.base.rounding e)

and truth (m:interpretation) (e:expr) : GTot bool (decreases e) =
  if e = R.true_expr then true
  else if e = R.false_expr then false
  else (
  lemma_choice_subterms e;
  match choice e with
  | Some (c, x, y) -> if truth m c then truth m x else truth m y
  | None ->
    (match e with
     | App f [x] ->
       let op = F.opcode f [x] in
       if 912 <= op && op <= 918 then V.predicate op (number m x) else m.base.boolean e
     | _ -> m.base.boolean e))

let embed (q:E.rational) : GTot real =
  let n, d = q in of_int n /. of_int d

let real_number (m:interpretation) (e:expr) : GTot real =
  match A.numeral e with
  | Some q -> if get_sort e = A.real_s then embed q else m.real_value e
  | None ->
    (match e with
     | App f [x] ->
       if opcode f [x] = 961 then
         (match ratio (get_sort x) (number m x) with Some q -> embed q | _ -> m.real_value e)
       else m.real_value e
     | _ -> m.real_value e)

let lemma_word_literal (m:interpretation) (e:expr)
  : Lemma (match B.numeral e with
           | Some (w, n) -> word m e == n /\ width (get_sort e) == Some w
           | None -> True) =
  ()

let rec lemma_constant_float (m:interpretation) (e:expr)
  : Lemma (match constant_float e with Some v -> number m e == v | None -> True)
    (decreases e) =
  match e with
  | App f [x] ->
    lemma_constant_float m x;
    lemma_word_literal m x
  | App f [x; y] ->
    lemma_constant_float m x;
    lemma_constant_float m y;
    lemma_word_literal m y
  | App f [x; y; z] ->
    lemma_word_literal m x;
    lemma_word_literal m y;
    lemma_word_literal m z
  | _ -> ()

let lemma_constant_mode (m:interpretation) (e:expr)
  : Lemma (match constant_mode e with Some v -> mode m e == v | None -> True) =
  match e with App f [x] -> lemma_word_literal m x | _ -> ()

let lemma_constant_bool (m:interpretation) (e:expr)
  : Lemma (match constant_bool e with Some v -> truth m e == v | None -> True) =
  match e with App f [x] -> lemma_constant_float m x | _ -> ()

let lemma_constant_bv (m:interpretation) (e:expr)
  : Lemma (match constant_bv e with Some v -> word m e == v | None -> True) =
  match e with
  | App f [x] -> lemma_constant_float m x
  | App f [rm; x] -> lemma_constant_float m x
  | _ -> ()

let lemma_constant_real (m:interpretation) (e:expr)
  : Lemma (match constant_real e with Some v -> real_number m e == embed v | None -> True) =
  match e with App f [x] -> lemma_constant_float m x | _ -> ()

let lemma_boolean_choice (m:interpretation) (b c:expr)
  : Lemma (requires b == c \/ choice b == Some (c, R.true_expr, R.false_expr))
          (ensures truth m b == truth m c) =
  match b with App f [x; y; z] -> () | _ -> ()

let lemma_directed (m:interpretation) (a b:expr)
  : Lemma (requires directed a b /\ get_sort a == get_sort b)
          (ensures equivalent m a b) =
  match a with
  | App f [x] ->
    (match choice x with
     | Some (c, yes, no) ->
       lemma_constant_float m yes;
       lemma_constant_float m no;
       lemma_boolean_choice m b c
     | None -> ())
  | _ -> ()

let lemma_check (m:interpretation) (a b:expr)
  : Lemma (requires check a b) (ensures equivalent m a b) =
  if constant_equal a b then (
    lemma_constant_float m a; lemma_constant_float m b;
    lemma_constant_mode m a; lemma_constant_mode m b;
    lemma_constant_bool m a; lemma_constant_bool m b;
    lemma_constant_bv m a; lemma_constant_bv m b;
    lemma_constant_real m a; lemma_constant_real m b)
  else if directed a b then lemma_directed m a b
  else lemma_directed m b a
