module Z3.Seq.ReplaceAllDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module E = Z3.Seq.EqualityDispatch
module H = Z3.Seq.ConditionalDispatch
module M = Z3.Regex.MembershipDispatch
module Q = Z3.Seq.Semantics
module W = Z3.Seq.Rewrites
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let rec lemma_cut_split (#a:eqtype) (ps xs rest:list a)
  : Lemma (requires cut_result ps xs==Some rest)
          (ensures Q.concat ps rest==xs) (decreases ps) =
  match ps,xs with
  | [],_ -> ()
  | _::pt,_::xt -> lemma_cut_split pt xt rest
  | _ -> ()
let rec lemma_cut_self (#a:eqtype) (xs:list a)
  : Lemma (cut_result xs xs==Some []) =
  match xs with [] -> () | _::rest -> lemma_cut_self rest
let rec lemma_identity (#a:eqtype) (xs ps:list a)
  : Lemma (replace_all xs ps ps==xs) (decreases (L.length xs)) =
  match ps with
  | [] -> ()
  | _::_ ->
    (match cut ps xs with
     | Some rest -> lemma_identity rest ps; lemma_cut_split ps xs rest
     | None -> (match xs with [] -> () | _::rest -> lemma_identity rest ps))
let lemma_empty (#a:eqtype) (ps rs:list a)
  : Lemma (replace_all [] ps rs==[]) =
  match ps with [] -> () | _::_ -> ()
let lemma_self (#a:eqtype) (xs rs:list a) =
  lemma_cut_self xs;
  lemma_empty xs rs;
  W.lemma_concat_empty_r rs;
  match xs with [] -> () | _::_ -> ()

let rec lemma_piece_append (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (xs ys:list E.piece)
  : Lemma (E.word v el (L.append xs ys)==Q.concat (E.word v el xs) (E.word v el ys)) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_piece_append v el rest ys;
    W.lemma_concat_assoc (E.value v el x) (E.word v el rest) (E.word v el ys)
let rec lemma_elements (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a) (xs:list expr)
  : Lemma (E.word v el (E.elements xs)==G.denote el xs) =
  match xs with [] -> () | _::rest -> lemma_elements v el rest
let rec lemma_pieces (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (language:expr -> list a -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model v el integer boolean language)
          (ensures E.word v el (E.pieces fuel e)==v e) (decreases %[fuel; 0]) =
  W.lemma_concat_empty_r (v e);
  if fuel>0 then
    match G.literal e with
    | Some xs -> lemma_elements v el xs
    | None ->
      assert (v e==S.meaning (S.view e) v el integer);
      (match S.view e with
       | S.Concat xs -> lemma_pieces_many v el integer boolean language (fuel-1) xs
       | _ -> ())
and lemma_pieces_many (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (language:expr -> list a -> GTot bool) (fuel:nat) (xs:list expr)
  : Lemma (requires model v el integer boolean language)
          (ensures E.word v el (E.pieces_many fuel xs)==S.concat_values v xs)
          (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_pieces v el integer boolean language fuel x;
    lemma_pieces_many v el integer boolean language fuel rest;
    lemma_piece_append v el (E.pieces fuel x) (E.pieces_many fuel rest)
let rec lemma_plain (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a) (xs:list E.piece)
  : Lemma (word v el (plain xs)==E.word v el xs) =
  match xs with [] -> () | _::rest -> lemma_plain v el rest
let rec lemma_word_append (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (xs ys:list token)
  : Lemma (word v el (L.append xs ys)==Q.concat (word v el xs) (word v el ys)) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_word_append v el rest ys;
    W.lemma_concat_assoc (value v el x) (word v el rest) (word v el ys)
let rec lemma_matching (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (ps xs:list E.piece)
  : Lemma (requires (forall x y. E.different x y ==> el x<>el y))
          (ensures (match matching ps xs with
            | Hit rest -> cut_result (E.word v el ps) (E.word v el xs)==Some (E.word v el rest) /\
                          (ps=[] \/ E.word v el ps<>[])
            | Miss -> cut_result (E.word v el ps) (E.word v el xs)==None /\ E.word v el ps<>[]
            | Undecided -> True)) (decreases ps) =
  match ps,xs with
  | E.Element p::pt,E.Element x::xt ->
    if p=x then lemma_matching v el pt xt
    else if E.different p x then assert (el p<>el x)
  | _ -> ()
let rec lemma_replace (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (language:expr -> list a -> GTot bool) (fuel:nat) (xs ps rs:list E.piece)
  : Lemma (requires model v el integer boolean language)
          (ensures word v el (replace fuel xs ps rs)==
            replace_all (E.word v el xs) (E.word v el ps) (E.word v el rs)) =
  if ps=[] then lemma_plain v el xs
  else if xs=[] then lemma_empty (E.word v el ps) (E.word v el rs)
  else if fuel=0 then W.lemma_concat_empty_r (
    replace_all (E.word v el xs) (E.word v el ps) (E.word v el rs))
  else (
    lemma_matching v el ps xs;
    match matching ps xs with
    | Hit rest ->
      lemma_plain v el rs;
      lemma_replace v el integer boolean language (fuel-1) rest ps rs;
      lemma_word_append v el (plain rs) (replace (fuel-1) rest ps rs)
    | Miss ->
      (match xs with
       | [] -> ()
       | E.Element _::rest -> lemma_replace v el integer boolean language (fuel-1) rest ps rs
       | _ -> W.lemma_concat_empty_r (
           replace_all (E.word v el xs) (E.word v el ps) (E.word v el rs)))
    | Undecided -> W.lemma_concat_empty_r (
        replace_all (E.word v el xs) (E.word v el ps) (E.word v el rs)))

let lemma_application_shape (fuel:pos) (e x p r:expr)
  : Lemma (requires view e==Some (x,p,r))
          (ensures normalize fuel e==
            (if p=r || E.pieces 32 p=[] then normalize (fuel-1) x
             else if x=p then [Self x r]
             else replace 32 (E.pieces 32 x) (E.pieces 32 p) (E.pieces 32 r))) = ()
let lemma_other_shape (fuel:pos) (e:expr)
  : Lemma (requires view e==None)
          (ensures normalize fuel e==
            (match S.view e with
             | S.Concat xs -> normalize_many (fuel-1) xs
             | _ -> (match self_conditional e with
               | Some (x,r) -> [Self x r] | _ -> plain (E.pieces 32 e)))) = ()
let lemma_replacement_points (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (language:expr -> list a -> GTot bool) (x p r:expr)
  : Lemma (requires model v el integer boolean language)
          (ensures word v el (replace 32 (E.pieces 32 x) (E.pieces 32 p) (E.pieces 32 r))==
            replace_all (v x) (v p) (v r)) =
  lemma_pieces v el integer boolean language 32 x;
  lemma_pieces v el integer boolean language 32 p;
  lemma_pieces v el integer boolean language 32 r;
  lemma_replace v el integer boolean language 32 (E.pieces 32 x) (E.pieces 32 p) (E.pieces 32 r)
let lemma_self_conditional_shape (e x r:expr)
  : Lemma (requires self_conditional e==Some (x,r))
          (ensures (match H.conditional e with
            | Some (condition,yes,no) ->
              no==r /\ S.sequence_sort (get_sort e) /\
              (match C.boolean_view condition with
               | C.Equal a empty -> a==x /\ E.pieces 32 empty=[] /\ E.pieces 32 yes=[]
               | _ -> False)
            | _ -> False)) = ()
let lemma_self_conditional (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (language:expr -> list a -> GTot bool) (e x r:expr)
  : Lemma (requires model v el integer boolean language /\ self_conditional e==Some (x,r))
          (ensures v e==(if v x=[] then [] else v r)) =
  lemma_self_conditional_shape e x r;
  match H.conditional e with
  | Some (condition,yes,no) ->
    H.lemma_conditional v el integer boolean e condition yes no;
    (match C.boolean_view condition with
     | C.Equal _ empty ->
       lemma_pieces v el integer boolean language 32 empty;
       lemma_pieces v el integer boolean language 32 yes;
       assert (boolean condition==C.boolean_meaning v boolean condition)
     | _ -> ())
  | _ -> ()
let rec lemma_normalize (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (language:expr -> list a -> GTot bool) (fuel:nat) (e:expr)
  : Lemma (requires model v el integer boolean language)
          (ensures word v el (normalize fuel e)==v e) (decreases %[fuel; 0]) =
  if fuel=0 then (
    lemma_plain v el (E.pieces 32 e);
    lemma_pieces v el integer boolean language 32 e)
  else match view e with
  | Some (x,p,r) ->
    lemma_application_shape fuel e x p r;
    assert (v e==replace_all (v x) (v p) (v r));
    if p=r then (
      lemma_identity (v x) (v p);
      lemma_normalize v el integer boolean language (fuel-1) x)
    else if E.pieces 32 p=[] then (
      lemma_pieces v el integer boolean language 32 p;
      lemma_normalize v el integer boolean language (fuel-1) x)
    else if x=p then (
      lemma_self (v x) (v r);
      W.lemma_concat_empty_r (if v x=[] then [] else v r))
    else lemma_replacement_points v el integer boolean language x p r
  | None ->
    lemma_other_shape fuel e;
    (match S.view e with
     | S.Concat xs ->
       assert (v e==S.concat_values v xs);
       lemma_normalize_many v el integer boolean language (fuel-1) xs
     | _ ->
       (match self_conditional e with
        | Some (x,r) ->
          lemma_self_conditional v el integer boolean language e x r;
          W.lemma_concat_empty_r (if v x=[] then [] else v r)
        | _ ->
          lemma_plain v el (E.pieces 32 e);
          lemma_pieces v el integer boolean language 32 e))
and lemma_normalize_many (#a:eqtype) (v:expr -> GTot (list a)) (el:expr -> GTot a)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (language:expr -> list a -> GTot bool) (fuel:nat) (xs:list expr)
  : Lemma (requires model v el integer boolean language)
          (ensures word v el (normalize_many fuel xs)==S.concat_values v xs)
          (decreases %[fuel; 1; xs]) =
  match xs with
  | [] -> ()
  | x::rest ->
    lemma_normalize v el integer boolean language fuel x;
    lemma_normalize_many v el integer boolean language fuel rest;
    lemma_word_append v el (normalize fuel x) (normalize_many fuel rest)
let lemma_check_values (#a:eqtype) v el integer boolean language x y =
  if S.sequence_sort (get_sort x) then (
    lemma_normalize v el integer boolean language 16 x;
    lemma_normalize v el integer boolean language 16 y)
  else match M.view x,M.view y with
  | M.Member a r,M.Member b _ ->
    lemma_normalize v el integer boolean language 16 a;
    lemma_normalize v el integer boolean language 16 b;
    assert (boolean x==language r (v a));
    assert (boolean y==language r (v b))
  | _ -> ()
#push-options "--fuel 0 --ifuel 0"
let lemma_check (#a:eqtype) (#base:sort -> Type0) sigma i rho
    sequence_project boolean_project el integer language x y =
  lemma_check_values (S.typed_sequence sigma i rho sequence_project) el integer
    (C.typed_boolean sigma i rho boolean_project) language x y;
  let s=get_sort x in
  let u=V.evaluate sigma i [] rho x in
  let v=V.evaluate sigma i [] rho y in
  if S.sequence_sort s then assert (sequence_project s u==sequence_project s v)
  else assert (boolean_project s u==boolean_project s v)
#pop-options
