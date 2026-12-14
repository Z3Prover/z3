module Z3.Datatype.RewriteDispatch

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

open Z3.Ast.Syntax
module L = FStar.List.Tot
module D = Z3.Ast.Scope

let rec lemma_fields_length (m:model) (xs:list scalar)
  : Lemma (L.length (eval_fields m xs) == L.length xs) (decreases xs)
  = match xs with [] -> () | _ :: rest -> lemma_fields_length m rest

let rec lemma_index (m:model) (xs:list scalar) (n:nat)
  : Lemma (requires n < L.length xs)
          (ensures at n (eval_fields m xs) == eval_scalar m (L.index xs n))
          (decreases xs)
  = match xs with
    | [] -> ()
    | _ :: rest -> if n > 0 then lemma_index m rest (n - 1)

let rec lemma_replace (m:model) (xs:list scalar) (n:nat) (v:scalar)
  : Lemma (eval_fields m (replace n v xs) == replace n (eval_scalar m v) (eval_fields m xs))
          (decreases xs)
  = match xs with
    | [] -> ()
    | _ :: rest -> if n > 0 then lemma_replace m rest (n - 1) v

let rec lemma_normalize_scalar (m:model) (x:scalar)
  : Lemma (eval_scalar m (normalize_scalar x) == eval_scalar m x) (decreases x)
  = match x with
    | Project c n d ->
      lemma_normalize_data m d;
      (match normalize_data d with
       | Construct tag xs -> if c = tag && n < L.length xs then lemma_index m xs n
       | _ -> ())
    | _ -> ()
and lemma_normalize_data (m:model) (d:datum)
  : Lemma (eval_data m (normalize_data d) == eval_data m d) (decreases d)
  = match d with
    | Construct _ xs -> lemma_normalize_fields m xs
    | Update c n base v ->
      lemma_normalize_data m base;
      lemma_normalize_scalar m v;
      (match normalize_data base with
       | Construct tag xs -> if c = tag then lemma_replace m xs n (normalize_scalar v)
       | _ -> ())
    | _ -> ()
and lemma_normalize_fields (m:model) (xs:list scalar)
  : Lemma (eval_fields m (normalize_fields xs) == eval_fields m xs) (decreases xs)
  = match xs with
    | [] -> ()
    | x :: rest -> lemma_normalize_scalar m x; lemma_normalize_fields m rest

let rec lemma_recognize (m:model) (c:int) (d:datum)
  : Lemma (eval_formula m (recognize c d) == ((eval_data m d).tag = c)) (decreases d)
  = match d with
    | Update _ _ base _ -> lemma_recognize m c base
    | _ -> ()

let rec lemma_conjoin (m:model) (xs:list formula)
  : Lemma (eval_formula m (conjoin xs) == eval_formulas m xs) (decreases xs)
  = match xs with
    | [] -> ()
    | Boolean false :: _ -> ()
    | Boolean true :: rest -> lemma_conjoin m rest
    | x :: rest ->
      lemma_conjoin m rest;
      (match conjoin rest with
       | Boolean false -> ()
       | Boolean true -> ()
       | tail ->
         assert (eval_formulas m [tail] == eval_formula m tail);
         assert (eval_formulas m [x; tail] == (eval_formula m x && eval_formula m tail)))

let rec lemma_equal_fields (m:model) (xs ys:list scalar)
  : Lemma (requires L.length xs = L.length ys)
          (ensures (eval_fields m xs == eval_fields m ys) <==>
                   eval_formulas m (field_equalities xs ys)) (decreases xs)
  = match xs, ys with
    | x :: rest, y :: tail ->
      lemma_equal_fields m rest tail;
      if x = y then () else ()
    | _, _ -> ()

let rec lemma_normalize_formula (m:model) (f:formula)
  : Lemma (eval_formula m (normalize_formula f) == eval_formula m f) (decreases f)
  = match f with
    | Recognize c d ->
      lemma_normalize_data m d;
      lemma_recognize m c (normalize_data d)
    | ScalarEqual a b -> lemma_normalize_scalar m a; lemma_normalize_scalar m b
    | DataEqual a b ->
      lemma_normalize_data m a;
      lemma_normalize_data m b;
      (match normalize_data a, normalize_data b with
       | Construct c xs, Construct d ys ->
         lemma_fields_length m xs;
         lemma_fields_length m ys;
         if c = d && L.length xs = L.length ys then (
           lemma_equal_fields m xs ys;
           lemma_conjoin m (field_equalities xs ys))
       | _, _ -> ())
    | Conjunction xs -> lemma_normalize_formulas m xs; lemma_conjoin m (normalize_formulas xs)
    | _ -> ()
and lemma_normalize_formulas (m:model) (xs:list formula)
  : Lemma (eval_formulas m (normalize_formulas xs) == eval_formulas m xs) (decreases xs)
  = match xs with
    | [] -> ()
    | x :: rest -> lemma_normalize_formula m x; lemma_normalize_formulas m rest

let lemma_check (m:model) (a b:expr)
  : Lemma (requires check a b)
          (ensures D.scoped [] a /\ D.scoped [] b /\
            (exists s. check_with s a b /\
              (if get_sort a = integer_sort
               then eval_scalar m (parse_scalar s a) == eval_scalar m (parse_scalar s b)
               else if get_sort a = carrier s
               then eval_data m (parse_data s a) == eval_data m (parse_data s b)
               else eval_formula m (parse_formula s a) == eval_formula m (parse_formula s b))))
  = match find_schema [a; b] with
    | None -> ()
    | Some s ->
      if get_sort a = integer_sort then (
        lemma_normalize_scalar m (parse_scalar s a);
        lemma_normalize_scalar m (parse_scalar s b))
      else if get_sort a = carrier s then (
        lemma_normalize_data m (parse_data s a);
        lemma_normalize_data m (parse_data s b))
      else (
        lemma_normalize_formula m (parse_formula s a);
        lemma_normalize_formula m (parse_formula s b));
      assert (exists witness. witness == s /\ check_with witness a b /\
        (if get_sort a = integer_sort
         then eval_scalar m (parse_scalar witness a) == eval_scalar m (parse_scalar witness b)
         else if get_sort a = carrier witness
         then eval_data m (parse_data witness a) == eval_data m (parse_data witness b)
         else eval_formula m (parse_formula witness a) == eval_formula m (parse_formula witness b)))
