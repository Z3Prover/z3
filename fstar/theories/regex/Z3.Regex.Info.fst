module Z3.Regex.Info

open Z3.Seq.Semantics
open Z3.Regex.Semantics
open Z3.Ast.Syntax
open Z3.Regex.ExprTheory
open Z3.Bool.Semantics
open Z3.Regex.Bounds
open Z3.Seq.LengthAbstraction
module Classical = FStar.Classical
module ML = FStar.Math.Lemmas

(* ----------------------------------------------------------------- *)
(* Nullability (mirrors Z3's `lbool`)                                  *)
(* ----------------------------------------------------------------- *)

let lemma_sound_star (#a:eqtype) (l:lang a) (i:info)
  : Lemma (requires info_sound i l) (ensures info_sound (info_star i) (re_star l))
  = lemma_star_nil l;
    let g = la_period_for_star i.la in
    lemma_la_period_for_star i.la;
    lemma_la_star_sound i.la g l

let lemma_sound_opt (#a:eqtype) (l:lang a) (i:info)
  : Lemma (requires info_sound i l) (ensures info_sound (info_opt i) (re_opt l))
  = lemma_la_opt_sound i.la l

(* Membership of the empty word in `re_plus l`, from membership in
   `l` (take the single-repetition witness). *)
let lemma_plus_nullable_intro (#a:eqtype) (l:lang a)
  : Lemma (requires mem empty l) (ensures mem empty (re_plus l))
  = lemma_concat_empty_r (empty #a);
    intro_concat l (re_pow l 0) empty empty empty;
    Classical.exists_intro (fun (n:nat{n >= 1}) -> mem empty (re_pow l n)) 1

let lemma_plus_not_nullable (#a:eqtype) (l:lang a)
  : Lemma (requires ~(mem empty l)) (ensures ~(mem empty (re_plus l)))
  = let aux (_:squash (mem empty (re_plus l))) : Lemma False =
      Classical.exists_elim False #(n:nat{n >= 1}) #(fun n -> mem empty (re_pow l n)) ()
        (fun n -> lemma_pow_nullable_forces l n)
    in
    Classical.impl_intro aux

let lemma_sound_plus (#a:eqtype) (l:lang a) (i:info)
  : Lemma (requires info_sound i l) (ensures info_sound (info_plus i) (re_plus l))
  = (if i.nullable = LTrue then lemma_plus_nullable_intro l);
    (if i.nullable = LFalse then lemma_plus_not_nullable l);
    let bound (w:seq a) : Lemma (requires mem w (re_plus l)) (ensures i.min_length <= len w) =
      Classical.exists_elim (i.min_length <= len w) #(n:nat{n >= 1}) #(fun n -> mem w (re_pow l n)) ()
        (fun n ->
          let hmin (w':seq a) : Lemma (requires mem w' l) (ensures i.min_length <= len w') = () in
          lemma_pow_min_length l i.min_length hmin n w;
          FStar.Math.Lemmas.lemma_mult_le_right i.min_length 1 n)
    in
    Classical.forall_intro (Classical.move_requires bound);
    let g = la_period_for_star i.la in
    lemma_la_period_for_star i.la;
    lemma_la_plus_sound i.la g l

let lemma_sound_complement (#a:eqtype) (l:lang a) (i:info)
  : Lemma (requires info_sound i l) (ensures info_sound (info_complement i) (re_compl l))
  = let m = (match i.nullable with LTrue -> 1 | _ -> 0) in
    let bound (w:seq a) : Lemma (requires mem w (re_compl l)) (ensures m <= len w) =
      if i.nullable = LTrue then begin
        if len w = 0 then lemma_len_zero w
      end
    in
    Classical.forall_intro (Classical.move_requires bound);
    lemma_la_trivial_sound m Infinite (re_compl l)

let lemma_sound_concat (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_concat i1 i2) (re_concat l1 l2))
  = let bound (w:seq a) : Lemma (requires mem w (re_concat l1 l2))
                                 (ensures i1.min_length + i2.min_length <= len w /\ eb_le (len w) (eb_add i1.max_length i2.max_length)) =
      elim_concat l1 l2 w (i1.min_length + i2.min_length <= len w /\ eb_le (len w) (eb_add i1.max_length i2.max_length)) (fun w1 w2 ->
        lemma_len_concat w1 w2)
    in
    Classical.forall_intro (Classical.move_requires bound);
    (if i1.nullable = LTrue && i2.nullable = LTrue then begin
       lemma_concat_empty_r (empty #a);
       intro_concat l1 l2 empty empty empty
     end);
    (if i1.nullable = LFalse || i2.nullable = LFalse then begin
       let aux (_:squash (mem empty (re_concat l1 l2))) : Lemma False =
         elim_concat l1 l2 empty False (fun w1 w2 -> lemma_concat_empty_iff w1 w2)
       in
       Classical.impl_intro aux
     end);
    lemma_la_concat_sound i1.la i2.la l1 l2

let lemma_sound_union (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_union i1 i2) (re_union l1 l2))
  = lemma_la_unite_sound i1.la i2.la l1 l2

(* Unlike every other `lemma_sound_X`, `info_orelse`'s soundness is
   NOT stated against a single combined language: `(ite c t f)`'s
   actual denotation (under a fixed `sl`) is exactly `l1` or exactly
   `l2` (whichever `eval_cond sl c` picks out, theories/regex/Z3.Regex.ExprTheory.fst),
   never a union of both. What is true -- and all that is needed,
   since `compute_info` cannot evaluate `c` -- is that `info_orelse
   i1 i2` is simultaneously a sound summary of *either* branch
   individually, so it remains sound whichever one a fixed model
   actually selects. *)
let lemma_sound_orelse (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_orelse i1 i2) l1 /\ info_sound (info_orelse i1 i2) l2)
  = lemma_la_unite_sound i1.la i2.la l1 l2;
    lemma_la_sound_monotone (la_unite i1.la i2.la) (re_union l1 l2) l1;
    lemma_la_sound_monotone (la_unite i1.la i2.la) (re_union l1 l2) l2

let lemma_sound_inter (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_inter i1 i2) (re_inter l1 l2))
  = lemma_la_sound_monotone i1.la l1 (re_inter l1 l2);
    lemma_la_sound_monotone i2.la l2 (re_inter l1 l2);
    lemma_la_meet_sound i1.la i2.la (re_inter l1 l2)

let lemma_sound_diff (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_diff i1 i2) (re_diff l1 l2))
  = lemma_la_sound_monotone i1.la l1 (re_diff l1 l2)

let lemma_sound_xor (#a:eqtype) (l1 l2:lang a) (i1 i2:info)
  : Lemma (requires info_sound i1 l1 /\ info_sound i2 l2)
          (ensures info_sound (info_xor i1 i2) (re_xor l1 l2))
  = lemma_la_unite_sound i1.la i2.la l1 l2;
    lemma_la_sound_monotone (la_unite i1.la i2.la) (re_union l1 l2) (re_xor l1 l2)

let lemma_sound_reverse (#a:eqtype) (l:lang a) (i:info)
  : Lemma (requires info_sound i l) (ensures info_sound i (re_reverse l))
  = let bound (w:seq a) : Lemma (requires mem w (re_reverse l))
                                 (ensures i.min_length <= len w /\ eb_le (len w) i.max_length /\ gamma i.la (len w)) =
      lemma_len_reverse w
    in
    Classical.forall_intro (Classical.move_requires bound)

let lemma_sound_loop_bounded (#a:eqtype) (l:lang a) (i:info) (lo hi:nat{lo <= hi})
  : Lemma (requires info_sound i l) (ensures info_sound (info_loop i lo (Bound hi)) (re_loop l lo hi))
  = (if i.nullable = LTrue || lo = 0 then begin
       if lo = 0 then Classical.exists_intro (fun (n:nat{lo <= n /\ n <= hi}) -> mem empty (re_pow l n)) 0
       else begin
         lemma_pow_nullable_intro l lo;
         Classical.exists_intro (fun (n:nat{lo <= n /\ n <= hi}) -> mem empty (re_pow l n)) lo
       end
     end);
    (if i.nullable = LFalse && lo > 0 then begin
       let aux (_:squash (mem empty (re_loop l lo hi))) : Lemma False =
         Classical.exists_elim False #(n:nat{lo <= n /\ n <= hi}) #(fun n -> mem empty (re_pow l n)) ()
           (fun n -> lemma_pow_nullable_forces l n)
       in
       Classical.impl_intro aux
     end);
    let bound (w:seq a) : Lemma (requires mem w (re_loop l lo hi))
                                 (ensures lo * i.min_length <= len w /\ eb_le (len w) (eb_scale hi i.max_length)) =
      Classical.exists_elim (lo * i.min_length <= len w /\ eb_le (len w) (eb_scale hi i.max_length))
        #(n:nat{lo <= n /\ n <= hi}) #(fun n -> mem w (re_pow l n)) ()
        (fun n ->
          let hmin (w':seq a) : Lemma (requires mem w' l) (ensures i.min_length <= len w') = () in
          lemma_pow_min_length l i.min_length hmin n w;
          FStar.Math.Lemmas.lemma_mult_le_right i.min_length lo n;
          (match i.max_length with
           | Bound m ->
             let hmax (w':seq a) : Lemma (requires mem w' l) (ensures len w' <= m) = () in
             lemma_pow_max_length l m hmax n w;
             FStar.Math.Lemmas.lemma_mult_le_right m n hi
           | Infinite -> ()))
    in
    Classical.forall_intro (Classical.move_requires bound);
    (let g = la_period_for_star i.la in
     lemma_la_period_for_star i.la;
     lemma_la_loop_bounded_sound i.la g l lo hi)

let lemma_sound_loop_lo (#a:eqtype) (l:lang a) (i:info) (lo:nat)
  : Lemma (requires info_sound i l) (ensures info_sound (info_loop i lo Infinite) (re_loop_lo l lo))
  = (if i.nullable = LTrue || lo = 0 then begin
     (if lo > 0 then lemma_pow_nullable_intro l lo);
       lemma_star_nil l;
       lemma_concat_empty_r (empty #a);
       intro_concat (re_pow l lo) (re_star l) empty empty empty
     end);
    (if i.nullable = LFalse && lo > 0 then begin
       let aux (_:squash (mem empty (re_loop_lo l lo))) : Lemma False =
         elim_concat (re_pow l lo) (re_star l) empty False (fun w1 w2 ->
           lemma_concat_empty_iff w1 w2;
           lemma_pow_nullable_forces l lo)
       in
       Classical.impl_intro aux
     end);
    let bound (w:seq a) : Lemma (requires mem w (re_loop_lo l lo)) (ensures lo * i.min_length <= len w) =
      elim_concat (re_pow l lo) (re_star l) w (lo * i.min_length <= len w) (fun w1 w2 ->
        let hmin (w':seq a) : Lemma (requires mem w' l) (ensures i.min_length <= len w') = () in
        lemma_pow_min_length l i.min_length hmin lo w1;
        lemma_len_concat w1 w2)
    in
    Classical.forall_intro (Classical.move_requires bound);
    (let g = la_period_for_star i.la in
     lemma_la_period_for_star i.la;
     lemma_la_loop_lo_sound i.la g l lo)

(* ----------------------------------------------------------------- *)
(* Main theorem: `compute_info` is a sound summary of `to_lang`        *)
(* ----------------------------------------------------------------- *)

(* The relation that `lemma_compute_info_sound` establishes between
   `compute_info`'s and `to_lang`'s results on the same expression:
   either both recognize `e` (as a regex expression) and the computed
   `info` soundly summarizes the computed language, or neither does. *)
let rec lemma_compute_info_sound (#a:eqtype) (sl:seq_lit a) (e:expr)
  : Lemma (ensures info_matches #a (compute_info sl e) (to_lang sl e))
          (decreases e)
  = match e with
    | Var _ _ | Quantifier _ _ _ _ -> ()
    | App f args ->
      if is_re_op f Re_empty_set then ()
      else if is_re_op f Re_full_seq_set then ()
      else if is_re_op f Re_full_char_set then ()
      else if is_re_op f Re_of_pred then ()
      else if is_re_op f Re_range then ()
      else if is_re_op f Re_seq_to_re then ()
      else if is_re_op f Re_plus then
        (match args with
         | [r] ->
           lemma_compute_info_sound sl r;
           (match compute_info sl r, to_lang sl r with
            | Some i, Some l -> lemma_sound_plus l i
            | _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_star then
        (match args with
         | [r] ->
           lemma_compute_info_sound sl r;
           (match compute_info sl r, to_lang sl r with
            | Some i, Some l -> lemma_sound_star l i
            | _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_option then
        (match args with
         | [r] ->
           lemma_compute_info_sound sl r;
           (match compute_info sl r, to_lang sl r with
            | Some i, Some l -> lemma_sound_opt l i
            | _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_complement then
        (match args with
         | [r] ->
           lemma_compute_info_sound sl r;
           (match compute_info sl r, to_lang sl r with
            | Some i, Some l -> lemma_sound_complement l i
            | _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_reverse then
        (match args with
         | [r] ->
           lemma_compute_info_sound sl r;
           (match compute_info sl r, to_lang sl r with
            | Some i, Some l -> lemma_sound_reverse l i
            | _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_concat then
        (match args with
         | [r1; r2] ->
           lemma_compute_info_sound sl r1;
           lemma_compute_info_sound sl r2;
           (match compute_info sl r1, to_lang sl r1, compute_info sl r2, to_lang sl r2 with
            | Some i1, Some l1, Some i2, Some l2 -> lemma_sound_concat l1 l2 i1 i2
            | _, _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_union then
        (match args with
         | [r1; r2] ->
           lemma_compute_info_sound sl r1;
           lemma_compute_info_sound sl r2;
           (match compute_info sl r1, to_lang sl r1, compute_info sl r2, to_lang sl r2 with
            | Some i1, Some l1, Some i2, Some l2 -> lemma_sound_union l1 l2 i1 i2
            | _, _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_intersect then
        (match args with
         | [r1; r2] ->
           lemma_compute_info_sound sl r1;
           lemma_compute_info_sound sl r2;
           (match compute_info sl r1, to_lang sl r1, compute_info sl r2, to_lang sl r2 with
            | Some i1, Some l1, Some i2, Some l2 -> lemma_sound_inter l1 l2 i1 i2
            | _, _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_diff then
        (match args with
         | [r1; r2] ->
           lemma_compute_info_sound sl r1;
           lemma_compute_info_sound sl r2;
           (match compute_info sl r1, to_lang sl r1, compute_info sl r2, to_lang sl r2 with
            | Some i1, Some l1, Some i2, Some l2 -> lemma_sound_diff l1 l2 i1 i2
            | _, _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_xor then
        (match args with
         | [r1; r2] ->
           lemma_compute_info_sound sl r1;
           lemma_compute_info_sound sl r2;
           (match compute_info sl r1, to_lang sl r1, compute_info sl r2, to_lang sl r2 with
            | Some i1, Some l1, Some i2, Some l2 -> lemma_sound_xor l1 l2 i1 i2
            | _, _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_loop then
        (match args, f.int_params with
         | [r], [lo] ->
           if lo >= 0 then begin
             lemma_compute_info_sound sl r;
             (match compute_info sl r, to_lang sl r with
              | Some i, Some l -> lemma_sound_loop_lo l i lo
              | _, _ -> ())
           end
         | [r], [lo; hi] ->
           if lo >= 0 && hi >= lo then begin
             lemma_compute_info_sound sl r;
             (match compute_info sl r, to_lang sl r with
              | Some i, Some l -> lemma_sound_loop_bounded l i lo hi
              | _, _ -> ())
           end
         | _, _ -> ())
      else if is_basic_op f Op_ite then
        (match args with
         | [c; t; fe] ->
           lemma_compute_info_sound sl t;
           lemma_compute_info_sound sl fe;
           (match compute_info sl t, to_lang sl t, compute_info sl fe, to_lang sl fe with
            | Some i1, Some l1, Some i2, Some l2 -> lemma_sound_orelse l1 l2 i1 i2
            | _, _, _, _ -> ())
         | _ -> ())
      else ()

(* ----------------------------------------------------------------- *)
(* Congruence of Z3.Regex.Semantics's combinators under `equiv`             *)
(* -- needed below to show that `interpreted = true` really does      *)
(* mean "denotes the same language regardless of which `seq_lit` is   *)
(* used for the (now absent) symbolic leaves".                        *)
(* ----------------------------------------------------------------- *)

let lemma_union_cong (#a:eqtype) (l1 l1' l2 l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2') (ensures equiv (re_union l1 l2) (re_union l1' l2'))
  = ()

let lemma_inter_cong (#a:eqtype) (l1 l1' l2 l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2') (ensures equiv (re_inter l1 l2) (re_inter l1' l2'))
  = ()

let lemma_compl_cong (#a:eqtype) (l l':lang a)
  : Lemma (requires equiv l l') (ensures equiv (re_compl l) (re_compl l'))
  = ()

let lemma_diff_cong (#a:eqtype) (l1 l1' l2 l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2') (ensures equiv (re_diff l1 l2) (re_diff l1' l2'))
  = lemma_compl_cong l2 l2'

let lemma_xor_cong (#a:eqtype) (l1 l1' l2 l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2') (ensures equiv (re_xor l1 l2) (re_xor l1' l2'))
  = ()

let lemma_concat_cong (#a:eqtype) (l1 l1' l2 l2':lang a)
  : Lemma (requires equiv l1 l1' /\ equiv l2 l2') (ensures equiv (re_concat l1 l2) (re_concat l1' l2'))
  = let fwd (w:seq a) : Lemma (requires mem w (re_concat l1 l2)) (ensures mem w (re_concat l1' l2')) =
      Classical.exists_elim (mem w (re_concat l1' l2')) #(seq a & seq a)
        #(fun p -> w == concat (fst p) (snd p) /\ mem (fst p) l1 /\ mem (snd p) l2) ()
        (fun p -> Classical.exists_intro
           (fun (p':(seq a & seq a)) -> w == concat (fst p') (snd p') /\ mem (fst p') l1' /\ mem (snd p') l2') p)
    in
    let bwd (w:seq a) : Lemma (requires mem w (re_concat l1' l2')) (ensures mem w (re_concat l1 l2)) =
      Classical.exists_elim (mem w (re_concat l1 l2)) #(seq a & seq a)
        #(fun p -> w == concat (fst p) (snd p) /\ mem (fst p) l1' /\ mem (snd p) l2') ()
        (fun p -> Classical.exists_intro
           (fun (p':(seq a & seq a)) -> w == concat (fst p') (snd p') /\ mem (fst p') l1 /\ mem (snd p') l2) p)
    in
    Classical.forall_intro (Classical.move_requires fwd);
    Classical.forall_intro (Classical.move_requires bwd)

let rec lemma_pow_cong (#a:eqtype) (l l':lang a) (n:nat)
  : Lemma (requires equiv l l') (ensures equiv (re_pow l n) (re_pow l' n))
  = if n = 0 then ()
    else begin
      lemma_pow_cong l l' (n - 1);
      lemma_concat_cong l l' (re_pow l (n - 1)) (re_pow l' (n - 1))
    end

let lemma_star_cong (#a:eqtype) (l l':lang a)
  : Lemma (requires equiv l l') (ensures equiv (re_star l) (re_star l'))
  = let fwd (w:seq a) : Lemma (requires mem w (re_star l)) (ensures mem w (re_star l')) =
      Classical.exists_elim (mem w (re_star l')) #nat #(fun n -> mem w (re_pow l n)) ()
        (fun n -> lemma_pow_cong l l' n; Classical.exists_intro (fun n -> mem w (re_pow l' n)) n)
    in
    let bwd (w:seq a) : Lemma (requires mem w (re_star l')) (ensures mem w (re_star l)) =
      Classical.exists_elim (mem w (re_star l)) #nat #(fun n -> mem w (re_pow l' n)) ()
        (fun n -> lemma_pow_cong l l' n; Classical.exists_intro (fun n -> mem w (re_pow l n)) n)
    in
    Classical.forall_intro (Classical.move_requires fwd);
    Classical.forall_intro (Classical.move_requires bwd)

let lemma_plus_cong (#a:eqtype) (l l':lang a)
  : Lemma (requires equiv l l') (ensures equiv (re_plus l) (re_plus l'))
  = let fwd (w:seq a) : Lemma (requires mem w (re_plus l)) (ensures mem w (re_plus l')) =
      Classical.exists_elim (mem w (re_plus l')) #(n:nat{n >= 1}) #(fun n -> mem w (re_pow l n)) ()
        (fun n -> lemma_pow_cong l l' n; Classical.exists_intro (fun (n:nat{n >= 1}) -> mem w (re_pow l' n)) n)
    in
    let bwd (w:seq a) : Lemma (requires mem w (re_plus l')) (ensures mem w (re_plus l)) =
      Classical.exists_elim (mem w (re_plus l)) #(n:nat{n >= 1}) #(fun n -> mem w (re_pow l' n)) ()
        (fun n -> lemma_pow_cong l l' n; Classical.exists_intro (fun (n:nat{n >= 1}) -> mem w (re_pow l n)) n)
    in
    Classical.forall_intro (Classical.move_requires fwd);
    Classical.forall_intro (Classical.move_requires bwd)

let lemma_opt_cong (#a:eqtype) (l l':lang a)
  : Lemma (requires equiv l l') (ensures equiv (re_opt l) (re_opt l'))
  = lemma_union_cong (re_to_re empty) (re_to_re empty) l l'

let lemma_reverse_cong (#a:eqtype) (l l':lang a)
  : Lemma (requires equiv l l') (ensures equiv (re_reverse l) (re_reverse l'))
  = ()

let lemma_loop_cong (#a:eqtype) (l l':lang a) (lo hi:nat)
  : Lemma (requires equiv l l') (ensures equiv (re_loop l lo hi) (re_loop l' lo hi))
  = let fwd (w:seq a) : Lemma (requires mem w (re_loop l lo hi)) (ensures mem w (re_loop l' lo hi)) =
      Classical.exists_elim (mem w (re_loop l' lo hi)) #(n:nat{lo <= n /\ n <= hi}) #(fun n -> mem w (re_pow l n)) ()
        (fun n -> lemma_pow_cong l l' n; Classical.exists_intro (fun (n:nat{lo <= n /\ n <= hi}) -> mem w (re_pow l' n)) n)
    in
    let bwd (w:seq a) : Lemma (requires mem w (re_loop l' lo hi)) (ensures mem w (re_loop l lo hi)) =
      Classical.exists_elim (mem w (re_loop l lo hi)) #(n:nat{lo <= n /\ n <= hi}) #(fun n -> mem w (re_pow l' n)) ()
        (fun n -> lemma_pow_cong l l' n; Classical.exists_intro (fun (n:nat{lo <= n /\ n <= hi}) -> mem w (re_pow l n)) n)
    in
    Classical.forall_intro (Classical.move_requires fwd);
    Classical.forall_intro (Classical.move_requires bwd)

let lemma_loop_lo_cong (#a:eqtype) (l l':lang a) (lo:nat)
  : Lemma (requires equiv l l') (ensures equiv (re_loop_lo l lo) (re_loop_lo l' lo))
  = lemma_pow_cong l l' lo;
    lemma_star_cong l l';
    lemma_concat_cong (re_pow l lo) (re_pow l' lo) (re_star l) (re_star l')

(* ----------------------------------------------------------------- *)
(* `interpreted` soundness: ground (`interpreted = true`) expressions  *)
(* denote the same language under every `seq_lit` agreeing on which   *)
(* leaves are literal -- the formal counterpart of `rex::is_ground`,  *)
(* and precisely what PR #11091/issue #11090 found violated by the    *)
(* old (unfixed) `OP_RE_RANGE` case, which reported `interpreted =    *)
(* true` for a symbolic range unconditionally.                        *)
(* ----------------------------------------------------------------- *)

(* Two `seq_lit`s that cannot be told apart by `compute_info`/
   `to_lang`'s leaf-recognition logic: same literal/symbolic
   classification of every expression, and the same element order
   (so `re.range`'s denotation cannot differ for reasons other than a
   genuinely different model of a symbolic leaf). *)
let rec lemma_compute_info_interpreted_sound (#a:eqtype) (sl sl':seq_lit a) (e:expr)
  : Lemma (requires compatible sl sl')
          (ensures same_interpreted (compute_info sl e) (compute_info sl' e) /\
                   (is_interpreted (compute_info sl e) ==> langs_equiv_opt #a (to_lang sl e) (to_lang sl' e)))
          (decreases e)
  = match e with
    | Var _ _ | Quantifier _ _ _ _ -> ()
    | App f args ->
      if is_re_op f Re_empty_set then ()
      else if is_re_op f Re_full_seq_set then ()
      else if is_re_op f Re_full_char_set then ()
      else if is_re_op f Re_of_pred then ()
      else if is_re_op f Re_range then
        (match args with
         | [lo; hi] ->
           if is_ground_leaf sl lo && is_ground_leaf sl hi then begin
             lemma_eval_leaf_ground sl sl' lo;
             lemma_eval_leaf_ground sl sl' hi
           end
         | _ -> ())
      else if is_re_op f Re_seq_to_re then
        (match args with
         | [s] -> if is_ground_leaf sl s then lemma_eval_leaf_ground sl sl' s
         | _ -> ())
      else if is_re_op f Re_plus then
        (match args with
         | [r] ->
           lemma_compute_info_interpreted_sound sl sl' r;
           (match compute_info sl r, to_lang sl r, to_lang sl' r with
            | Some i, Some l, Some l' -> if i.interpreted then lemma_plus_cong l l'
            | _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_star then
        (match args with
         | [r] ->
           lemma_compute_info_interpreted_sound sl sl' r;
           (match compute_info sl r, to_lang sl r, to_lang sl' r with
            | Some i, Some l, Some l' -> if i.interpreted then lemma_star_cong l l'
            | _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_option then
        (match args with
         | [r] ->
           lemma_compute_info_interpreted_sound sl sl' r;
           (match compute_info sl r, to_lang sl r, to_lang sl' r with
            | Some i, Some l, Some l' -> if i.interpreted then lemma_opt_cong l l'
            | _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_complement then
        (match args with
         | [r] ->
           lemma_compute_info_interpreted_sound sl sl' r;
           (match compute_info sl r, to_lang sl r, to_lang sl' r with
            | Some i, Some l, Some l' -> if i.interpreted then lemma_compl_cong l l'
            | _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_reverse then
        (match args with
         | [r] ->
           lemma_compute_info_interpreted_sound sl sl' r;
           (match compute_info sl r, to_lang sl r, to_lang sl' r with
            | Some i, Some l, Some l' -> if i.interpreted then lemma_reverse_cong l l'
            | _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_concat then
        (match args with
         | [r1; r2] ->
           lemma_compute_info_interpreted_sound sl sl' r1;
           lemma_compute_info_interpreted_sound sl sl' r2;
           if is_interpreted (compute_info sl r1) && is_interpreted (compute_info sl r2) then
             (match to_lang sl r1, to_lang sl' r1, to_lang sl r2, to_lang sl' r2 with
              | Some l1, Some l1', Some l2, Some l2' -> lemma_concat_cong l1 l1' l2 l2'
              | _, _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_union then
        (match args with
         | [r1; r2] ->
           lemma_compute_info_interpreted_sound sl sl' r1;
           lemma_compute_info_interpreted_sound sl sl' r2;
           if is_interpreted (compute_info sl r1) && is_interpreted (compute_info sl r2) then
             (match to_lang sl r1, to_lang sl' r1, to_lang sl r2, to_lang sl' r2 with
              | Some l1, Some l1', Some l2, Some l2' -> lemma_union_cong l1 l1' l2 l2'
              | _, _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_intersect then
        (match args with
         | [r1; r2] ->
           lemma_compute_info_interpreted_sound sl sl' r1;
           lemma_compute_info_interpreted_sound sl sl' r2;
           if is_interpreted (compute_info sl r1) && is_interpreted (compute_info sl r2) then
             (match to_lang sl r1, to_lang sl' r1, to_lang sl r2, to_lang sl' r2 with
              | Some l1, Some l1', Some l2, Some l2' -> lemma_inter_cong l1 l1' l2 l2'
              | _, _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_diff then
        (match args with
         | [r1; r2] ->
           lemma_compute_info_interpreted_sound sl sl' r1;
           lemma_compute_info_interpreted_sound sl sl' r2;
           if is_interpreted (compute_info sl r1) && is_interpreted (compute_info sl r2) then
             (match to_lang sl r1, to_lang sl' r1, to_lang sl r2, to_lang sl' r2 with
              | Some l1, Some l1', Some l2, Some l2' -> lemma_diff_cong l1 l1' l2 l2'
              | _, _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_xor then
        (match args with
         | [r1; r2] ->
           lemma_compute_info_interpreted_sound sl sl' r1;
           lemma_compute_info_interpreted_sound sl sl' r2;
           if is_interpreted (compute_info sl r1) && is_interpreted (compute_info sl r2) then
             (match to_lang sl r1, to_lang sl' r1, to_lang sl r2, to_lang sl' r2 with
              | Some l1, Some l1', Some l2, Some l2' -> lemma_xor_cong l1 l1' l2 l2'
              | _, _, _, _ -> ())
         | _ -> ())
      else if is_re_op f Re_loop then
        (match args, f.int_params with
         | [r], [lo] ->
           if lo >= 0 then begin
             lemma_compute_info_interpreted_sound sl sl' r;
             if is_interpreted (compute_info sl r) then
               (match to_lang sl r, to_lang sl' r with
                | Some l, Some l' -> lemma_loop_lo_cong l l' lo
                | _, _ -> ())
           end
         | [r], [lo; hi] ->
           if lo >= 0 && hi >= lo then begin
             lemma_compute_info_interpreted_sound sl sl' r;
             if is_interpreted (compute_info sl r) then
               (match to_lang sl r, to_lang sl' r with
                | Some l, Some l' -> lemma_loop_cong l l' lo hi
                | _, _ -> ())
           end
         | _, _ -> ())
      else if is_basic_op f Op_ite then
        (* `interpreted = false` always for `info_orelse` (the
           deliberately conservative choice `info::orelse` itself
           makes), so the language-equivalence consequent is vacuous
           here; only the `Some`/`None` agreement between `sl`/`sl'`
           needs establishing, which follows from the two recursive
           calls' own (`same_interpreted`) guarantees. *)
        (match args with
         | [_c; t; fe] ->
           lemma_compute_info_interpreted_sound sl sl' t;
           lemma_compute_info_interpreted_sound sl sl' fe
         | _ -> ())
      else ()
