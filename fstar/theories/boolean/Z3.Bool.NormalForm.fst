module Z3.Bool.NormalForm

open FStar.List.Tot
module B = Z3.Bool.TruthTable
let lemma_make_not_sound (rho:Z3.Ast.Syntax.expr -> bool) (s:formula)
  : Lemma (B.eval rho (make_not s) == not (B.eval rho s)) =
  match s with B.Bool _ | B.Not _ -> () | _ -> ()

let lemma_make_eq_sound (rho:Z3.Ast.Syntax.expr -> bool) (s t:formula)
  : Lemma (B.eval rho (make_eq s t) == (B.eval rho s = B.eval rho t)) =
  if s = t then ()
  else match s, t with
  | B.Bool _, _ -> lemma_make_not_sound rho t
  | _, B.Bool _ -> lemma_make_not_sound rho s
  | _, _ -> ()

let rec lemma_eval_append (rho:Z3.Ast.Syntax.expr -> bool) (op:B.nary_op)
                          (xs ys:list formula)
  : Lemma (B.eval_args rho op (xs @ ys) ==
           B.combine op (B.eval_args rho op xs) (B.eval_args rho op ys))
          (decreases xs) =
  match xs with [] -> () | _ :: rest -> lemma_eval_append rho op rest ys

let rec lemma_join_sound (rho:Z3.Ast.Syntax.expr -> bool) (op:B.nary_op)
                         (xs:list formula)
  : Lemma (B.eval_args rho op (join op xs) == B.eval_args rho op xs)
          (decreases xs) =
  match xs with
  | [] -> ()
  | B.Nary other args :: rest ->
    lemma_join_sound rho op rest;
    if op = other then lemma_eval_append rho op args (join op rest)
  | _ :: rest -> lemma_join_sound rho op rest

let rec lemma_member_eval (rho:Z3.Ast.Syntax.expr -> bool) (x:formula) (ys:list formula)
  : Lemma (requires mem x ys)
          (ensures (B.eval_args rho B.And ys ==> B.eval rho x) /\
                   (B.eval rho x ==> B.eval_args rho B.Or ys))
          (decreases ys) =
  match ys with
  | [] -> ()
  | y :: rest -> if x <> y then lemma_member_eval rho x rest

let rec lemma_common_member (xs ys:list formula)
  : Lemma (requires Some? (common_member xs ys))
          (ensures mem (Some?.v (common_member xs ys)) xs /\
                   mem (Some?.v (common_member xs ys)) ys)
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest -> if not (mem x ys) then lemma_common_member rest ys

let rec lemma_complement_sound (rho:Z3.Ast.Syntax.expr -> bool)
                               (x:formula) (ys:list formula)
  : Lemma (requires has_complement x ys)
          (ensures not (B.eval_args rho B.And (x :: ys)) /\
                   B.eval_args rho B.Or (x :: ys))
          (decreases ys) =
  match ys with
  | [] -> ()
  | y :: rest ->
    if complementary x y then (match x, y with B.Not _, _ | _, B.Not _ -> () | _, _ -> ())
    else lemma_complement_sound rho x rest

let lemma_absorbed_sound (rho:Z3.Ast.Syntax.expr -> bool) (op:B.nary_op)
                        (x:formula) (ys:list formula)
  : Lemma (requires op <> B.Xor /\ absorbed op x ys)
          (ensures B.eval_args rho op (x :: ys) == B.eval_args rho op ys) =
  match x with
  | B.Nary other args ->
    lemma_common_member args ys;
    let a = Some?.v (common_member args ys) in
    lemma_member_eval rho a args;
    lemma_member_eval rho a ys;
    (match op with B.And | B.Or | B.Xor -> ())
  | _ -> ()

let rec lemma_prune_absorbed_sound (rho:Z3.Ast.Syntax.expr -> bool) (op:B.nary_op)
                                  (x:formula) (ys:list formula)
  : Lemma (requires op <> B.Xor /\ B.eval rho x == B.neutral op)
          (ensures B.eval_args rho op (prune_absorbed op x ys) == B.eval_args rho op ys)
          (decreases ys) =
  match ys with
  | [] -> ()
  | y :: rest ->
    lemma_prune_absorbed_sound rho op x rest;
    if absorbed op y [x] then (
      lemma_absorbed_sound rho op y [x];
      match op with B.And | B.Or | B.Xor -> ())

let lemma_insert_sound (rho:Z3.Ast.Syntax.expr -> bool) (op:B.nary_op)
                       (x:formula) (ys:list formula)
  : Lemma (requires op <> B.Xor)
          (ensures B.eval_args rho op (insert op x ys) == B.eval_args rho op (x :: ys)) =
  let unit = B.Bool (B.neutral op) in
  let zero = B.Bool (not (B.neutral op)) in
  if x = unit || x = zero || ys = [zero] then ()
  else if has_complement x ys then (
    lemma_complement_sound rho x ys;
    match op with B.And | B.Or | B.Xor -> ())
  else if mem x ys then (
    lemma_member_eval rho x ys;
    match op with B.And | B.Or | B.Xor -> ())
  else if absorbed op x ys then lemma_absorbed_sound rho op x ys
  else if B.eval rho x = B.neutral op then lemma_prune_absorbed_sound rho op x ys
  else (match op with B.And | B.Or | B.Xor -> ())

let rec lemma_reduce_args_sound (rho:Z3.Ast.Syntax.expr -> bool) (op:B.nary_op)
                               (xs:list formula)
  : Lemma (requires op <> B.Xor)
          (ensures B.eval_args rho op (reduce_args op xs) == B.eval_args rho op xs)
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_reduce_args_sound rho op rest;
    lemma_insert_sound rho op x (reduce_args op rest)

let lemma_make_nary_sound (rho:Z3.Ast.Syntax.expr -> bool) (op:B.nary_op) (xs:list formula)
  : Lemma (requires op <> B.Xor)
          (ensures B.eval rho (make_nary op xs) == B.eval_args rho op xs) =
  lemma_join_sound rho op xs;
  lemma_reduce_args_sound rho op (join op xs);
  match reduce_args op (join op xs) with [] | [_] -> () | _ -> ()

let rec lemma_normalize_sound (rho:Z3.Ast.Syntax.expr -> bool) (negative:bool) (s:formula)
  : Lemma (B.eval rho (normalize negative s) ==
           (if negative then not (B.eval rho s) else B.eval rho s))
          (decreases s) =
  match s with
  | B.Atom _ | B.Bool _ -> ()
  | B.Not a -> lemma_normalize_sound rho (not negative) a
  | B.Nary op args ->
    if op = B.Xor then lemma_normalize_args_sound rho false op args
    else (
      lemma_normalize_args_sound rho negative op args;
      lemma_make_nary_sound rho (if negative then dual op else op) (normalize_args negative args))
  | B.Implies a b ->
    lemma_normalize_sound rho (not negative) a;
    lemma_normalize_sound rho negative b;
    lemma_make_nary_sound rho (if negative then B.And else B.Or)
      [normalize (not negative) a; normalize negative b]
  | B.Eq a b ->
    lemma_normalize_sound rho false a;
    lemma_normalize_sound rho false b;
    lemma_make_eq_sound rho (normalize false a) (normalize false b);
    if negative then lemma_make_not_sound rho (make_eq (normalize false a) (normalize false b))

and lemma_normalize_args_sound (rho:Z3.Ast.Syntax.expr -> bool) (negative:bool)
                               (op:B.nary_op) (args:list formula)
  : Lemma (requires not negative \/ op <> B.Xor)
          (ensures
            B.eval_args rho (if negative then dual op else op) (normalize_args negative args) ==
            (if negative then not (B.eval_args rho op args) else B.eval_args rho op args))
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_normalize_sound rho negative a;
    lemma_normalize_args_sound rho negative op rest

(* Set matching proves associativity/commutativity/idempotence without
   enumerating assignments. Fuel bounds recursive contextual comparison. *)
let rec lemma_shape_equal_by_sound (rho:Z3.Ast.Syntax.expr -> bool)
                                  (same:Z3.Ast.Syntax.expr -> Z3.Ast.Syntax.expr -> Tot bool)
                                  (fuel:nat) (s t:formula)
  : Lemma (requires shape_equal_by same fuel s t /\
                    (forall (a b:Z3.Ast.Syntax.expr). same a b ==> rho a == rho b))
          (ensures B.eval rho s == B.eval rho t)
          (decreases %[fuel; 0]) =
  if s = t || fuel = 0 then ()
  else match s, t with
  | B.Atom _, B.Atom _ -> ()
  | B.Not a, B.Not b -> lemma_shape_equal_by_sound rho same (fuel - 1) a b
  | B.Eq a b, B.Eq c d ->
    if shape_equal_by same (fuel - 1) a c && shape_equal_by same (fuel - 1) b d then (
      lemma_shape_equal_by_sound rho same (fuel - 1) a c;
      lemma_shape_equal_by_sound rho same (fuel - 1) b d)
    else (
      lemma_shape_equal_by_sound rho same (fuel - 1) a d;
      lemma_shape_equal_by_sound rho same (fuel - 1) b c)
  | B.Nary op xs, B.Nary other ys ->
    lemma_shape_included_by_sound rho same (fuel - 1) xs ys;
    lemma_shape_included_by_sound rho same (fuel - 1) ys xs;
    (match op with B.And | B.Or | B.Xor -> ())
  | _, _ -> ()

and lemma_shape_included_by_sound (rho:Z3.Ast.Syntax.expr -> bool)
                                 (same:Z3.Ast.Syntax.expr -> Z3.Ast.Syntax.expr -> Tot bool)
                                 (fuel:nat) (xs ys:list formula)
  : Lemma (requires shape_included_by same fuel xs ys /\
                    (forall (a b:Z3.Ast.Syntax.expr). same a b ==> rho a == rho b))
          (ensures
            (B.eval_args rho B.And ys ==> B.eval_args rho B.And xs) /\
            (B.eval_args rho B.Or xs ==> B.eval_args rho B.Or ys))
          (decreases %[fuel; length xs + length ys + 1]) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_shape_member_by_sound rho same fuel x ys;
    lemma_shape_included_by_sound rho same fuel rest ys

and lemma_shape_member_by_sound (rho:Z3.Ast.Syntax.expr -> bool)
                               (same:Z3.Ast.Syntax.expr -> Z3.Ast.Syntax.expr -> Tot bool)
                               (fuel:nat) (x:formula) (ys:list formula)
  : Lemma (requires shape_member_by same fuel x ys /\
                    (forall (a b:Z3.Ast.Syntax.expr). same a b ==> rho a == rho b))
          (ensures
            (B.eval_args rho B.And ys ==> B.eval rho x) /\
            (B.eval rho x ==> B.eval_args rho B.Or ys))
          (decreases %[fuel; length ys]) =
  match ys with
  | [] -> ()
  | y :: rest ->
    if fuel > 0 && shape_equal_by same (fuel - 1) x y
    then lemma_shape_equal_by_sound rho same (fuel - 1) x y
    else lemma_shape_member_by_sound rho same fuel x rest

let lemma_shape_equal_sound (rho:Z3.Ast.Syntax.expr -> bool) (fuel:nat) (s t:formula)
  : Lemma (requires shape_equal fuel s t)
          (ensures B.eval rho s == B.eval rho t) =
  lemma_shape_equal_by_sound rho (fun a b -> a = b) fuel s t

let lemma_shape_included_sound (rho:Z3.Ast.Syntax.expr -> bool)
                              (fuel:nat) (xs ys:list formula)
  : Lemma (requires shape_included fuel xs ys)
          (ensures
            (B.eval_args rho B.And ys ==> B.eval_args rho B.And xs) /\
            (B.eval_args rho B.Or xs ==> B.eval_args rho B.Or ys)) =
  lemma_shape_included_by_sound rho (fun a b -> a = b) fuel xs ys

let lemma_shape_member_sound (rho:Z3.Ast.Syntax.expr -> bool)
                            (fuel:nat) (x:formula) (ys:list formula)
  : Lemma (requires shape_member fuel x ys)
          (ensures
            (B.eval_args rho B.And ys ==> B.eval rho x) /\
            (B.eval rho x ==> B.eval_args rho B.Or ys)) =
  lemma_shape_member_by_sound rho (fun a b -> a = b) fuel x ys

let lemma_normal_equivalent_sound (rho:Z3.Ast.Syntax.expr -> bool) (s t:formula)
  : Lemma (requires normal_equivalent s t)
          (ensures B.eval rho s == B.eval rho t) =
  lemma_normalize_sound rho false s;
  lemma_normalize_sound rho false t;
  lemma_shape_equal_sound rho 32 (normalize false s) (normalize false t)

(* Propagate the assumption that every disjunct is false. Unlike a truth
   table, this handles an arbitrarily wide Tseitin gate without branching. *)
let rec lemma_forced_sound (rho:Z3.Ast.Syntax.expr -> bool)
                           (negative:list formula) (s:formula) (truth:bool)
  : Lemma (requires not (B.eval_args rho B.Or negative) /\ forced negative s truth)
          (ensures B.eval rho s == truth)
          (decreases s) =
  if truth && has_complement s negative then lemma_complement_sound rho s negative
  else if not truth && mem s negative then lemma_member_eval rho s negative
  else match s with
  | B.Atom _ | B.Bool _ -> ()
  | B.Not a -> lemma_forced_sound rho negative a (not truth)
  | B.Nary B.And args ->
    if truth then lemma_forced_all_sound rho negative true args
    else lemma_forced_any_sound rho negative false args
  | B.Nary B.Or args ->
    if truth then lemma_forced_any_sound rho negative true args
    else lemma_forced_all_sound rho negative false args
  | B.Nary B.Xor [a; b] ->
    if forced negative a true && forced negative b (not truth) then (
      lemma_forced_sound rho negative a true;
      lemma_forced_sound rho negative b (not truth))
    else (
      lemma_forced_sound rho negative a false;
      lemma_forced_sound rho negative b truth)
  | B.Nary B.Xor _ -> ()
  | B.Implies a b ->
    if truth then (
      if forced negative a false then lemma_forced_sound rho negative a false
      else lemma_forced_sound rho negative b true)
    else (
      lemma_forced_sound rho negative a true;
      lemma_forced_sound rho negative b false)
  | B.Eq a b ->
    if forced negative a true && forced negative b truth then (
      lemma_forced_sound rho negative a true;
      lemma_forced_sound rho negative b truth)
    else (
      lemma_forced_sound rho negative a false;
      lemma_forced_sound rho negative b (not truth))

and lemma_forced_all_sound (rho:Z3.Ast.Syntax.expr -> bool)
                          (negative:list formula) (truth:bool) (args:list formula)
  : Lemma (requires not (B.eval_args rho B.Or negative) /\ forced_all negative truth args)
          (ensures (if truth then B.eval_args rho B.And args
                    else not (B.eval_args rho B.Or args)))
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_forced_sound rho negative a truth;
    lemma_forced_all_sound rho negative truth rest

and lemma_forced_any_sound (rho:Z3.Ast.Syntax.expr -> bool)
                          (negative:list formula) (truth:bool) (args:list formula)
  : Lemma (requires not (B.eval_args rho B.Or negative) /\ forced_any negative truth args)
          (ensures (if truth then B.eval_args rho B.Or args
                    else not (B.eval_args rho B.And args)))
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    if forced negative a truth then lemma_forced_sound rho negative a truth
    else lemma_forced_any_sound rho negative truth rest

(* Compute both polarities once; separate recursive queries duplicate nested equalities. *)
let rec lemma_forced_pair (negative:list formula) (s:formula)
  : Lemma (
      let p, n = forced_pair negative s in
      p == forced negative s true /\ n == forced negative s false)
      (decreases s) =
  match s with
  | B.Atom _ | B.Bool _ -> ()
  | B.Not a -> lemma_forced_pair negative a
  | B.Nary B.Xor [a; b] ->
    lemma_forced_pair negative a;
    lemma_forced_pair negative b
  | B.Nary op args ->
    if op <> B.Xor then lemma_forced_pair_args negative op args
  | B.Implies a b | B.Eq a b ->
    lemma_forced_pair negative a;
    lemma_forced_pair negative b

and lemma_forced_pair_args (negative:list formula) (op:B.nary_op{op <> B.Xor})
                           (args:list formula)
  : Lemma (
      let p, n = forced_pair_args negative op args in
      p == (if op = B.And then forced_all negative true args else forced_any negative true args) /\
      n == (if op = B.And then forced_any negative false args else forced_all negative false args))
      (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_forced_pair negative a;
    lemma_forced_pair_args negative op rest

(* Retain single-polarity short circuits outside equality and XOR. *)
let rec lemma_forced_polarity (negative:list formula) (s:formula) (truth:bool)
  : Lemma (forced_polarity negative s truth == forced negative s truth)
          (decreases s) =
  match s with
  | B.Atom _ | B.Bool _ -> ()
  | B.Not a -> lemma_forced_polarity negative a (not truth)
  | B.Nary B.And args ->
    if truth then lemma_forced_polarity_all negative true args
    else lemma_forced_polarity_any negative false args
  | B.Nary B.Or args ->
    if truth then lemma_forced_polarity_any negative true args
    else lemma_forced_polarity_all negative false args
  | B.Nary B.Xor [a; b] | B.Eq a b ->
    lemma_forced_pair negative a;
    lemma_forced_pair negative b
  | B.Nary B.Xor _ -> ()
  | B.Implies a b ->
    lemma_forced_polarity negative a (not truth);
    lemma_forced_polarity negative b truth

and lemma_forced_polarity_all (negative:list formula) (truth:bool) (args:list formula)
  : Lemma (forced_polarity_all negative truth args == forced_all negative truth args)
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_forced_polarity negative a truth;
    lemma_forced_polarity_all negative truth rest

and lemma_forced_polarity_any (negative:list formula) (truth:bool) (args:list formula)
  : Lemma (forced_polarity_any negative truth args == forced_any negative truth args)
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_forced_polarity negative a truth;
    lemma_forced_polarity_any negative truth rest

let lemma_clause_tautology_sound (rho:Z3.Ast.Syntax.expr -> bool) (s:formula)
  : Lemma (requires clause_tautology s)
          (ensures B.eval rho s) =
  FStar.Classical.excluded_middle (B.eval rho s);
  lemma_forced_polarity (disjuncts s) s true;
  if not (B.eval rho s) then (
    (match s with B.Nary B.Or _ -> () | _ -> ());
    lemma_forced_sound rho (disjuncts s) s true)

let lemma_neutral_assumption (rho:Z3.Ast.Syntax.expr -> bool) (op:B.nary_op) (s:formula)
  : Lemma (requires op <> B.Xor /\ B.eval rho s == B.neutral op)
          (ensures not (B.eval rho (neutral_assumption op s))) =
  lemma_make_not_sound rho s;
  match op with B.And | B.Or | B.Xor -> ()

(* Shared disjuncts may be assumed false when comparing the remaining
   formula. Keep negated compound terms intact to expose complements. *)
let rec lemma_specialize_sound (rho:Z3.Ast.Syntax.expr -> bool)
                               (negative:list formula) (s:formula)
  : Lemma (requires not (B.eval_args rho B.Or negative))
          (ensures B.eval rho (specialize negative s) == B.eval rho s)
          (decreases s) =
  lemma_forced_polarity negative s true;
  lemma_forced_polarity negative s false;
  if forced negative s true then lemma_forced_sound rho negative s true
  else if forced negative s false then lemma_forced_sound rho negative s false
  else match s with
  | B.Atom _ | B.Bool _ -> ()
  | B.Not a ->
    lemma_specialize_sound rho negative a;
    lemma_make_not_sound rho (specialize negative a)
  | B.Nary op args ->
    if op = B.Xor then lemma_specialize_args_sound rho negative op args
    else (
      lemma_specialize_context_args_sound rho negative op args;
      lemma_reduce_args_sound rho op (specialize_context_args negative op args);
      lemma_make_nary_sound rho op (reduce_args op (specialize_context_args negative op args)))
  | B.Implies a b ->
    lemma_specialize_sound rho negative a;
    lemma_specialize_sound rho negative b;
    lemma_make_not_sound rho (specialize negative a);
    lemma_make_nary_sound rho B.Or
      [make_not (specialize negative a); specialize negative b]
  | B.Eq a b ->
    lemma_specialize_sound rho negative a;
    lemma_specialize_sound rho negative b;
    lemma_make_eq_sound rho (specialize negative a) (specialize negative b)

and lemma_specialize_args_sound (rho:Z3.Ast.Syntax.expr -> bool)
                                (negative:list formula) (op:B.nary_op)
                                (args:list formula)
  : Lemma (requires not (B.eval_args rho B.Or negative))
          (ensures B.eval_args rho op (specialize_args negative args) ==
                   B.eval_args rho op args)
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_specialize_sound rho negative a;
    lemma_specialize_args_sound rho negative op rest

and lemma_specialize_context_args_sound (rho:Z3.Ast.Syntax.expr -> bool)
                                        (negative:list formula) (op:B.nary_op)
                                        (args:list formula)
  : Lemma (requires not (B.eval_args rho B.Or negative) /\ op <> B.Xor)
          (ensures B.eval_args rho op (specialize_context_args negative op args) ==
                   B.eval_args rho op args)
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_specialize_sound rho negative a;
    let x = specialize negative a in
    if x = B.Bool (not (B.neutral op)) then
      (match op with B.And | B.Or | B.Xor -> ())
    else if x = B.Bool (B.neutral op) then
      lemma_specialize_context_args_sound rho negative op rest
    else if B.eval rho x = B.neutral op then (
      lemma_neutral_assumption rho op x;
      lemma_specialize_context_args_sound rho (neutral_assumption op x :: negative) op rest)
    else (match op with B.And | B.Or | B.Xor -> ())

let rec lemma_intersect_disjunction (rho:Z3.Ast.Syntax.expr -> bool) (xs ys:list formula)
  : Lemma (B.eval_args rho B.Or (B.intersect xs ys) ==>
           B.eval_args rho B.Or xs /\ B.eval_args rho B.Or ys)
          (decreases xs) =
  match xs with
  | [] -> ()
  | x :: rest ->
    lemma_intersect_disjunction rho rest ys;
    if mem x ys then lemma_member_eval rho x ys

let lemma_direct_contextual_equivalent_sound (rho:Z3.Ast.Syntax.expr -> bool) (s t:formula)
  : Lemma (requires direct_contextual_equivalent s t)
          (ensures B.eval rho s == B.eval rho t) =
  let common = B.intersect (disjuncts s) (disjuncts t) in
  lemma_intersect_disjunction rho (disjuncts s) (disjuncts t);
  if B.eval_args rho B.Or common then (
    (match s with B.Nary B.Or _ -> () | _ -> ());
    (match t with B.Nary B.Or _ -> () | _ -> ()))
  else (
    lemma_specialize_sound rho common s;
    lemma_specialize_sound rho common t;
    lemma_normal_equivalent_sound rho (specialize common s) (specialize common t))

let rec lemma_reverse_sound (rho:Z3.Ast.Syntax.expr -> bool) (s:formula)
  : Lemma (B.eval rho (reverse s) == B.eval rho s) (decreases s) =
  match s with
  | B.Atom _ | B.Bool _ -> ()
  | B.Not a -> lemma_reverse_sound rho a
  | B.Nary op args -> lemma_reverse_args_sound rho op args
  | B.Implies a b | B.Eq a b -> lemma_reverse_sound rho a; lemma_reverse_sound rho b

and lemma_reverse_args_sound (rho:Z3.Ast.Syntax.expr -> bool) (op:B.nary_op) (args:list formula)
  : Lemma (B.eval_args rho op (reverse_args args) == B.eval_args rho op args)
          (decreases args) =
  match args with
  | [] -> ()
  | a :: rest ->
    lemma_reverse_sound rho a;
    lemma_reverse_args_sound rho op rest;
    lemma_eval_append rho op (reverse_args rest) [reverse a];
    match op with B.And | B.Or | B.Xor -> ()

let lemma_contextual_equivalent_sound (rho:Z3.Ast.Syntax.expr -> bool) (s t:formula)
  : Lemma (requires contextual_equivalent s t)
          (ensures B.eval rho s == B.eval rho t) =
  if normal_equivalent s t then lemma_normal_equivalent_sound rho s t
  else if direct_contextual_equivalent s t then lemma_direct_contextual_equivalent_sound rho s t
  else if direct_contextual_equivalent (normalize false s) (normalize false t) then (
    lemma_normalize_sound rho false s;
    lemma_normalize_sound rho false t;
    lemma_direct_contextual_equivalent_sound rho (normalize false s) (normalize false t))
  else if direct_contextual_equivalent (normalize true s) (normalize true t) then (
    lemma_normalize_sound rho true s;
    lemma_normalize_sound rho true t;
    lemma_direct_contextual_equivalent_sound rho (normalize true s) (normalize true t))
  else if direct_contextual_equivalent (reverse s) (reverse t) then (
    lemma_reverse_sound rho s;
    lemma_reverse_sound rho t;
    lemma_direct_contextual_equivalent_sound rho (reverse s) (reverse t))
  else (
    lemma_normalize_sound rho false s;
    lemma_normalize_sound rho false t;
    lemma_reverse_sound rho (normalize false s);
    lemma_reverse_sound rho (normalize false t);
    lemma_direct_contextual_equivalent_sound rho
      (reverse (normalize false s)) (reverse (normalize false t)))

let rec lemma_normalize_context_sound (rho:Z3.Ast.Syntax.expr -> bool) (fuel:nat) (s:formula)
  : Lemma (B.eval rho (normalize_context fuel s) == B.eval rho s) (decreases fuel) =
  if fuel > 0 then (
    lemma_normalize_sound rho false s;
    lemma_specialize_sound rho [] (normalize false s);
    let next = specialize [] (normalize false s) in
    if next <> s then lemma_normalize_context_sound rho (fuel - 1) next)

let lemma_equivalent_sound (rho:Z3.Ast.Syntax.expr -> bool) (s t:formula)
  : Lemma (requires equivalent s t)
          (ensures B.eval rho s == B.eval rho t) =
  if contextual_equivalent s t then lemma_contextual_equivalent_sound rho s t
  else (
    lemma_normalize_context_sound rho 2 s;
    lemma_normalize_context_sound rho 2 t;
    lemma_contextual_equivalent_sound rho (normalize_context 2 s) (normalize_context 2 t))

(* The first atom of [B.support e] (lemma_first_atom), without building the support. *)
let lemma_first_of_append (#a:Type) (xs ys:list a)
  : Lemma (first_of (xs @ ys) == (match first_of xs with None -> first_of ys | r -> r)) =
  match xs with [] -> () | _ -> ()

let rec lemma_shannon_sound (rho:Z3.Ast.Syntax.expr -> bool) (fuel:nat) (s t:formula)
  : Lemma (requires shannon fuel s t)
          (ensures B.eval rho s == B.eval rho t)
          (decreases fuel) =
  if normal_equivalent s t then lemma_normal_equivalent_sound rho s t
  else if fuel > 0 then
    match (match first_atom s with None -> first_atom t | atom -> atom) with
    | None -> ()
    | Some atom ->
      let negative = if rho atom then [B.Not (B.Atom atom)] else [B.Atom atom] in
      lemma_specialize_sound rho negative s;
      lemma_specialize_sound rho negative t;
      lemma_shannon_sound rho (fuel - 1) (specialize negative s) (specialize negative t)
