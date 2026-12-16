module ArenaSeqReplacementTests

open Z3.Ast.Syntax
open Z3.Ast.Tags
module R = Z3.Seq.NativeReplacementDispatch
module S = Z3.Seq.RewriteDispatch
module G = Z3.Seq.GroundDispatch
module L = FStar.List.Tot

let atom (name:string) (s:sort) =
  App { (S.decl 0 name [] s) with interp=None } []
let text (ns:list int) =
  App { (S.decl 422 "String" [] G.string_sort) with int_params=ns } []
let unit (a:expr) =
  App (S.decl op_seq_unit "seq.unit" [get_sort a] (SortApp SeqSymbol [get_sort a])) [a]
let word (a b:expr) = S.concat_expr (get_sort a) [a; b]
let number (n:int) =
  App { (S.decl op_num_rational "Int" [] S.int_sort) with int_params=[n; 1] } []
let first (a b c:expr) =
  let s = get_sort a in
  App (S.decl S.op_seq_replace (S.seq_name s "str.replace" "seq.replace")
    [s; s; s] s) [a; b; c]
let every (a b c:expr) =
  let s = get_sort a in
  App (S.decl R.op_seq_replace_all "str.replace_all" [s; s; s] s) [a; b; c]
let s = atom "s" G.string_sort
let t = atom "t" G.string_sort
let ints = SortApp SeqSymbol [S.int_sort]
let a = atom "a" ints
let b = atom "b" ints
let d = atom "d" ints
let x = atom "x" S.int_sort
let one = unit (number 1)
let two = unit (number 2)
let c1 = text [97]
let c2 = text [98]
let c3 = text [99]
let xx = text [88]
let aba = text [97; 98; 97]
let ababa = text [97; 98; 97; 98; 97]
let ba = text [98; 97]
let positive_cases : list (expr & expr) =
  [(first ababa ba c3, text [97; 99; 98; 97]);
   (first (word a b) a d, word d b);
   (first (word (text [97; 98; 99; 97]) s) (text [98; 99]) xx,
      word (text [97; 88; 97]) s);
   (first (word one (word two a)) two b, word one (word b a));
   (first (word one a) two b, word one (first a two b));
   (first (word one (word (unit x) a)) two b,
      word one (first (word (unit x) a) two b));
   (every s (text []) t, s);
   (every s t t, s);
   (every (text []) s (text []), text []);
   (every c1 (text [97; 98]) s, c1);
   (every ababa ba c3, text [97; 99; 99]);
   (every aba c1 s, word s (word c2 s));
   (every (word one (word two one)) one a, word a (word two a));
   (every (text []) s t, text []);
   (first s (text []) t, word t s);
   (first s s t, t);
   (first (word one two) two (unit (number 4)), word one (unit (number 4)));
   (every (word (unit (number 196608)) (word one (unit (number 196608))))
      (unit (number 196608)) b, word b (word one b));
   (every (text [97; 97; 97]) (text [97; 97]) xx, text [88; 97]);
   (every (unit x) (unit x) b, b)]
let mutate (e:expr) (name:string) (tag:option int) (params:list int) =
  match e with
  | App f xs -> App { f with decl_name=name; interp=tag; int_params=params } xs
  | _ -> e
let wrong_domain (e:expr) =
  match e with App f xs -> App { f with domain=[bool_sort; bool_sort; bool_sort] } xs | _ -> e
let negative_cases : list (expr & expr) =
  [(first ababa ba c3, text [97; 99; 99]);
   (first (word a b) a d, word b d);
   (first (word (text [97; 98; 99; 97]) s) (text [98; 99]) xx,
      word (text [97; 88]) s);
   (first (word one (word two a)) two b, word one (word a b));
   (first (word one a) two b, word two (first a two b));
   (first (word (unit x) a) two b, word (unit x) (first a two b));
   (every s (text []) t, word t s);
   (every s t t, t);
   (every (text []) s (text []), c1);
   (every c1 (text [97; 98]) s, s);
   (every ababa ba c3, text [97; 99; 98; 97]);
   (every aba c1 s, word s c2);
   (every (word one (word two one)) one a, word a (word two one));
   (first s (text []) t, s);
   (every (text [97; 97; 97]) (text [97; 97]) xx, text [88; 88]);
   (every (unit (number 196608)) (unit (number 196607)) b, b);
   (mutate (every (word one (word two one)) one a) "seq.replace_all"
      (Some R.op_seq_replace_all) [], word a (word two a));
   (mutate (every s (text []) t) "str.replace_all" None [], s);
   (mutate (every s (text []) t) "str.replace_all" (Some R.op_seq_replace_all) [1], s);
   (wrong_domain (every s (text []) t), s)]
let cases = L.append positive_cases negative_cases
let cases_length () : Lemma (L.length cases == 40) =
  assert_norm (L.length cases == 40)
let classifier_controls () : Lemma True =
  assert_norm (L.for_all (fun (a, b) -> R.check a b) positive_cases);
  assert_norm (L.for_all (fun (a, b) -> not (R.check a b)) negative_cases)
