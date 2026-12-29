module Z3.Seq.NumericDispatch

#set-options "--fuel 3 --ifuel 1 --z3rlimit 50"

open Z3.Ast.Syntax
module S = Z3.Seq.RewriteDispatch
module C = Z3.Seq.ScalarDispatch
module G = Z3.Seq.GroundDispatch
module B = Z3.Seq.BoundaryDispatch
module H = Z3.Seq.ConditionalDispatch
module T = Z3.Seq.StringToInt
module BV = Z3.Bv.Syntax
module V = Z3.Datatype.Value
module L = FStar.List.Tot

let lemma_view_shape (e:expr)
  : Lemma (ensures (match view e with
      | Decimal x -> e==from_int x /\ get_sort e==G.string_sort /\ get_sort x==S.int_sort
      | Parsed x -> e==to_int x /\ get_sort e==S.int_sort /\ get_sort x==G.string_sort
      | Unsigned w x -> e==from_bv false w x /\ get_sort e==G.string_sort /\ width x==Some w
      | Signed w x -> e==from_bv true w x /\ get_sort e==G.string_sort /\ width x==Some w
      | UnsignedInt w x -> e==unsigned_int w x /\ get_sort e==S.int_sort /\ width x==Some w
      | Other -> True)) =
  match e with
  | App _ [x] -> (match width x with Some _ -> () | _ -> ())
  | _ -> ()
let lemma_models (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat) (e:expr)
  : Lemma (requires model v el integer boolean bits)
    (ensures primitive v integer bits e /\
      integer e==C.integer_meaning v integer e /\
      integer e==B.integer_meaning integer boolean e /\
      boolean e==C.boolean_meaning v boolean e /\
      boolean e==B.boolean_meaning integer boolean e) = ()

let lemma_encode_empty (ds:list T.digit)
  : Lemma ((encode ds==[]) <==> ds==[]) =
  match ds with [] -> () | _::_ -> ()
let rec lemma_parse_acc_encode (ds:list T.digit) (acc:int)
  : Lemma (T.stoi_acc is_digit digit_value (encode ds) acc==
           T.stoi_acc T.digit_is_digit T.digit_digit_val ds acc) =
  match ds with
  | [] -> ()
  | d::rest -> lemma_parse_acc_encode rest (10*acc+d)
let lemma_parse_encode (ds:list T.digit)
  : Lemma (parse (encode ds)==T.stoi_d ds) =
  match ds with [] -> () | d::rest -> lemma_parse_acc_encode rest d
let lemma_decimal_parse n =
  lemma_parse_encode (T.itos n);
  if n>=0 then T.lemma_itos_stoi_round_trip n
let lemma_decimal_empty n =
  lemma_encode_empty (T.itos n);
  T.lemma_itos_empty_iff_neg n
let lemma_decimal_canonical n =
  lemma_decimal_parse n
let lemma_decimal_injective n m =
  lemma_decimal_empty n;
  lemma_decimal_empty m;
  lemma_decimal_parse n;
  lemma_decimal_parse m
let lemma_string_equality n cs =
  if cs=[] then lemma_decimal_empty n
  else let m=parse cs in
    if m>=0 && decimal m=cs then lemma_decimal_injective n m
    else (
      lemma_decimal_canonical n;
      if m<0 then () else ())

let rec lemma_characters (el:expr -> GTot int) (es:list expr) (cs:list int)
  : Lemma (requires characters es==Some cs /\
                    (forall n. G.valid_character n ==> el (G.character n)==n))
          (ensures G.denote el es==cs) =
  match es with
  | [] -> ()
  | x::rest ->
    (match character x,characters rest with
     | Some _,Some tail -> lemma_characters el rest tail
     | _ -> ())
let lemma_word (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat)
    (e:expr) (cs:list int)
  : Lemma (requires model v el integer boolean bits /\ word e==Some cs)
          (ensures v e==cs /\ get_sort e==G.string_sort) =
  match G.evaluate 16 e with
  | Some es ->
    G.lemma_evaluate v el integer boolean 16 e es;
    lemma_characters el es cs
  | _ -> ()
let lemma_number (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat)
    (e:expr) (n:int)
  : Lemma (requires model v el integer boolean bits /\ S.number e==Some n)
          (ensures integer e==n /\ get_sort e==S.int_sort) =
  assert (integer e==C.integer_meaning v integer e)
let lemma_string_test (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat)
    (e x y n:expr) (cs:list int)
  : Lemma (requires model v el integer boolean bits /\
      C.boolean_view e==C.Equal x y /\ view x==Decimal n /\ word y==Some cs)
    (ensures term_value v integer boolean e==
      reduction_value integer bits (string_equality n cs)) =
  lemma_models v el integer boolean bits e;
  lemma_models v el integer boolean bits x;
  lemma_view_shape x;
  lemma_word v el integer boolean bits y cs;
  lemma_string_equality (integer n) cs
let lemma_integer_test (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat) (e:expr)
  : Lemma (requires model v el integer boolean bits)
    (ensures (match B.boolean_view e with
      | B.IntegerEqual x y -> (match S.number y with
          | Some n -> term_value v integer boolean e==Boolean (integer x=n) | _ -> True)
      | B.Compare B.Lt x y -> S.zero y ==>
          term_value v integer boolean e==Boolean (integer x<0)
      | _ -> True)) =
  lemma_models v el integer boolean bits e;
  match B.boolean_view e with
  | B.IntegerEqual _ y ->
    (match S.number y with Some n -> lemma_number v el integer boolean bits y n | _ -> ())
  | B.Compare B.Lt _ y -> if S.zero y then lemma_number v el integer boolean bits y 0
  | _ -> ()
let lemma_boolean (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat) (e:expr)
  : Lemma (requires model v el integer boolean bits /\ boolean_reduce e<>Unknown)
          (ensures term_value v integer boolean e==
                   reduction_value integer bits (boolean_reduce e)) =
  lemma_models v el integer boolean bits e;
  match C.boolean_view e with
  | C.Constant _ -> ()
  | C.Equal x y ->
    (match view x,word y with
     | Decimal n,Some cs ->
       lemma_string_test v el integer boolean bits e x y n cs
     | _ -> ())
  | _ ->
    lemma_integer_test v el integer boolean bits e
let lemma_guard_shape (e condition x y:expr)
  : Lemma (requires H.conditional e==Some (condition,x,y) /\ get_sort x==S.int_sort /\
      condition==B.relation B.Ge x (C.numeral 0))
    (ensures B.boolean_view condition==B.Compare B.Ge x (C.numeral 0)) = ()
let lemma_guard_value (integer:expr -> GTot int) (boolean:expr -> GTot bool)
    (e condition x y:expr)
  : Lemma (requires H.conditional e==Some (condition,x,y) /\ get_sort e==S.int_sort /\
      B.boolean_view condition==B.Compare B.Ge x (C.numeral 0) /\
      integer e==B.integer_meaning integer boolean e /\
      boolean condition==B.boolean_meaning integer boolean condition /\
      integer (C.numeral 0)==0 /\ integer y== -1)
    (ensures integer e==(if integer x>=0 then integer x else -1)) = ()
let lemma_roundtrip_guard (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat)
    (e condition x y:expr)
  : Lemma (requires model v el integer boolean bits /\
      H.conditional e==Some (condition,x,y) /\ get_sort e==S.int_sort /\
      get_sort x==S.int_sort /\ condition==B.relation B.Ge x (C.numeral 0) /\
      S.number y==Some (-1))
    (ensures term_value v integer boolean e==
      Integer (if integer x>=0 then integer x else -1)) =
  lemma_guard_shape e condition x y;
  lemma_number v el integer boolean bits (C.numeral 0) 0;
  lemma_number v el integer boolean bits y (-1);
  assert (integer e==B.integer_meaning integer boolean e);
  assert (boolean condition==B.boolean_meaning integer boolean condition);
  lemma_guard_value integer boolean e condition x y
let lemma_other (v:expr -> GTot (list int)) (el:expr -> GTot int)
    (integer:expr -> GTot int) (boolean:expr -> GTot bool) (bits:expr -> GTot nat) (e:expr)
  : Lemma (requires model v el integer boolean bits /\ view e==Other /\ reduce e<>Unknown)
    (ensures term_value v integer boolean e==reduction_value integer bits (reduce e)) =
    (match S.number e with
     | Some n -> lemma_number v el integer boolean bits e n
     | _ ->
       (match word e with
        | Some cs -> lemma_word v el integer boolean bits e cs
        | _ ->
          (match H.conditional e with
           | Some (condition,x,y) ->
             if get_sort e=S.int_sort && get_sort x=S.int_sort &&
                condition=B.relation B.Ge x (C.numeral 0) && S.number y=Some (-1)
             then lemma_roundtrip_guard v el integer boolean bits e condition x y
             else lemma_boolean v el integer boolean bits e
           | _ -> lemma_boolean v el integer boolean bits e)))
let lemma_reduce v el integer boolean bits e =
  lemma_view_shape e;
  lemma_models v el integer boolean bits e;
  match view e with
  | Decimal x ->
    (match S.number x with Some n -> lemma_number v el integer boolean bits x n | _ -> ())
  | Unsigned _ x | Signed _ x ->
    (match BV.numeral x with Some _ -> () | _ -> ())
  | Parsed x ->
    lemma_view_shape x;
    lemma_models v el integer boolean bits x;
    (match view x with
     | Decimal n -> lemma_decimal_parse (integer n)
     | Unsigned _ n -> lemma_decimal_parse (bits n)
     | _ -> (match word x with Some cs -> lemma_word v el integer boolean bits x cs | _ -> ()))
  | UnsignedInt _ _ -> ()
  | Other -> lemma_other v el integer boolean bits e
let lemma_check_values v el integer boolean bits x y =
  lemma_reduce v el integer boolean bits x;
  lemma_reduce v el integer boolean bits y
let lemma_check #base sigma i rho sequence_project integer_project boolean_project el bits x y =
  lemma_check_values (S.typed_sequence sigma i rho sequence_project) el
    (C.typed_integer sigma i rho integer_project) (C.typed_boolean sigma i rho boolean_project) bits x y

#push-options "--fuel 3 --ifuel 1 --z3rlimit 10"
private let lemma_signed_digits (w:pos) (n:nat{n<pow2 w})
  : Lemma (signed_decimal (signed w n)==
      (if signed w n<0 then 45::decimal ((pow2 w-n)%pow2 w) else decimal n)) =
  if n<pow2 (w-1) then ()
  else assert ((pow2 w-n)%pow2 w=pow2 w-n)

private let lemma_signed_shape (w:pos) (x:expr)
  : Lemma (requires width x=Some w)
    (ensures view (from_bv true w x)=Signed w x /\
      view (from_bv false w x)=Unsigned w x /\
      view (from_bv false w (negate_bits w x))=Unsigned w (negate_bits w x) /\
      S.sequence_sort G.string_sort /\
      S.same_sorts G.string_sort [minus_word;from_bv false w (negate_bits w x)] /\
      get_sort (signed_result w x)=G.string_sort /\
      width (zero_bits w)=Some w /\ BV.numeral (zero_bits w)=Some (w,0) /\
      H.conditional (signed_result w x)=Some (signed_less w x (zero_bits w),
        S.concat_expr G.string_sort [minus_word;from_bv false w (negate_bits w x)],
        from_bv false w x)) =
  assert_norm (S.sequence_sort G.string_sort);
  match get_sort x with SortApp (BvSymbol _) [] -> () | _ -> ()

private let lemma_signed_guard v el integer boolean bits (w:pos) x
  : Lemma (requires signed_model v el integer boolean bits /\ width x=Some w)
    (ensures boolean (signed_less w x (zero_bits w))==(signed w (bits x)<0) /\
      bits (negate_bits w x)==(pow2 w-bits x)%pow2 w /\ bits x<pow2 w) =
  lemma_signed_shape w x;
  assert (bits (zero_bits w)=0);
  assert (signed w 0=0)

private let lemma_minus_shape ()
  : Lemma (G.evaluate 16 minus_word=Some [G.character 45] /\ G.valid_character 45) =
  assert_norm (G.evaluate 16 minus_word=Some [G.character 45] /\ G.valid_character 45)

private let lemma_minus_word v el integer boolean bits
  : Lemma (requires model v el integer boolean bits) (ensures v minus_word==[45]) =
  lemma_minus_shape ();
  G.lemma_evaluate v el integer boolean 16 minus_word [G.character 45];
  assert (el (G.character 45)=45)

private let lemma_conversion v el integer boolean bits e
  : Lemma (requires model v el integer boolean bits)
    (ensures primitive v integer bits e) = ()

private let lemma_concat_pair (v:expr -> GTot (list int)) (a b:expr)
  : Lemma (S.concat_values v [a;b]==Z3.Seq.Semantics.concat (v a) (v b)) =
  Z3.Seq.Rewrites.lemma_concat_empty_r (v b)

private let lemma_signed_branches v el integer boolean bits (w:pos) x
  : Lemma (requires signed_model v el integer boolean bits /\ width x=Some w)
    (ensures
      v (from_bv true w x)==signed_decimal (signed w (bits x)) /\
      v (from_bv false w x)==decimal (bits x) /\
      v (S.concat_expr G.string_sort [minus_word;from_bv false w (negate_bits w x)])==
        45::decimal (bits (negate_bits w x))) =
  lemma_signed_shape w x;
  lemma_conversion v el integer boolean bits (from_bv true w x);
  lemma_conversion v el integer boolean bits (from_bv false w x);
  lemma_conversion v el integer boolean bits (from_bv false w (negate_bits w x));
  assert (v (from_bv false w (negate_bits w x))==decimal (bits (negate_bits w x)));
  lemma_minus_word v el integer boolean bits;
  S.lemma_concat v el integer G.string_sort [minus_word;from_bv false w (negate_bits w x)];
  lemma_concat_pair v minus_word (from_bv false w (negate_bits w x))

private let lemma_signed_result v el integer boolean bits (w:pos) x
  : Lemma (requires signed_model v el integer boolean bits /\ width x=Some w)
    (ensures v (from_bv true w x)==v (signed_result w x)) =
  lemma_signed_shape w x;
  lemma_signed_guard v el integer boolean bits w x;
  lemma_signed_branches v el integer boolean bits w x;
  assert (v (signed_result w x)==H.sequence_meaning v boolean (signed_result w x));
  lemma_signed_digits w (bits x)

private let lemma_signed_rewrite v el integer boolean bits e out
  : Lemma (requires signed_model v el integer boolean bits /\ signed_rewrite e=Some out)
    (ensures v e==v out) =
  lemma_view_shape e;
  match view e with Signed w x -> lemma_signed_result v el integer boolean bits w x | _ -> ()

let lemma_check_signed_values v el integer boolean bits x y =
  if signed_rewrite x=Some y then lemma_signed_rewrite v el integer boolean bits x y
  else lemma_signed_rewrite v el integer boolean bits y x
#pop-options
