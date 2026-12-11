module Z3.Proof.BinderScopeSoundness

open Z3.Ast.Syntax
open Z3.Proof.Syntax
open Z3.Proof.BinderScope
module I = Z3.Proof.Index
module D = Z3.Definition.Syntax
module DV = Z3.Datatype.Value
module L = FStar.List.Tot

(* --- Specification ------------------------------------------------------------ *)

let binder_judgment_scoped (scope:list sort) (j:judgment) : bool =
  match j with
  | Holds e -> D.scoped scope e
  | Equal a b | Observational a b -> D.scoped scope a && D.scoped scope b

(* The scope of the premises of an entry used at `s`. *)
let premise_scope_of (e:binder_entry) (s:list sort) : list sort =
  match e.binder_sorts with
  | Some bs -> L.append (L.rev bs) s
  | None -> s

let rec premises_demanded (t:scope_demands) (k:int) (ps:list int) (scope:list sort)
  : Tot bool (decreases ps) =
  match ps with
  | [] -> true
  | p :: rest -> 0 <= p && p < k && L.mem scope (scope_demanded t p) && premises_demanded t k rest scope

let rec entry_scoped (t:scope_demands) (k:int) (e:binder_entry) (j:judgment) (scopes:list (list sort))
  : Tot bool (decreases scopes) =
  match scopes with
  | [] -> true
  | s :: rest ->
    binder_judgment_scoped s j && premises_demanded t k e.binder_premises (premise_scope_of e s) &&
    entry_scoped t k e j rest

let rec entries_scoped (t:scope_demands) (cache:I.index_tree judgment) (k:nat) (entries:list binder_entry)
  : Tot bool (decreases entries) =
  match entries with
  | [] -> true
  | e :: rest ->
    (match I.index_find cache k with
     | Some j -> entry_scoped t k e j (scope_demanded t k)
     | None -> false) &&
    entries_scoped t cache (k + 1) rest

(* --- The bounded primitives compute the specification -------------------------- *)

(* The scope-length loop: `acc` plus the length and the work left, or `None`
   when the list is longer than the work. *)
val lemma_length_acc (#a:Type) (work acc:nat) (l:list a)
  : Lemma (ensures scope_length_acc work acc l ==
                   (if L.length l <= work then Some (acc + L.length l, work - L.length l) else None))


let rec scope_length_rec (#a:Type) (work:nat) (l:list a)
  : Tot (option (nat & nat)) (decreases l) =
  match l with
  | [] -> Some (0, work)
  | _ :: rest ->
    if work = 0 then None
    else (match scope_length_rec (work - 1) rest with
          | Some (n, w) -> Some (n + 1, w)
          | None -> None)

val lemma_length_rec (#a:Type) (work:nat) (l:list a)
  : Lemma (ensures scope_length_rec work l ==
                   (if L.length l <= work then Some (L.length l, work - L.length l) else None))


val lemma_length_same (#a:Type) (work:nat) (l:list a)
  : Lemma (scope_length_within work l == scope_length_rec work l)

val lemma_length_within (#a:Type) (work:nat) (l:list a)
  : Lemma (requires Some? (scope_length_within work l))
          (ensures fst (Some?.v (scope_length_within work l)) == L.length l)

val lemma_count_cells (#a:Type) (acc:nat) (l:list a)
  : Lemma (ensures count_cells acc l == acc + L.length l)

val lemma_name_length (s:string) : Lemma (name_length s == FStar.String.strlen s)

val lemma_name_pair_units (a b:string)
  : Lemma (name_pair_units a b == name_length a + name_length b)

let rec sort_eq_within_rec (work:nat) (s t:sort) : Tot (option (bool & nat)) (decreases s) =
  match scope_charge work 1 with
  | None -> None
  | Some w ->
    (match s, t with
     | BaseSort a, BaseSort b ->
       (match scope_charge w (name_length a + name_length b) with
        | Some w' -> Some (a = b, w')
        | None -> None)
     | ArraySort d1 r1, ArraySort d2 r2 ->
       (match sort_list_eq_within_rec w d1 d2 with
        | Some (true, w') -> sort_eq_within_rec w' r1 r2
        | r -> r)
     | SortApp k1 a1, SortApp k2 a2 ->
       if k1 = k2 then sort_list_eq_within_rec w a1 a2 else Some (false, w)
     | _, _ -> Some (false, w))

and sort_list_eq_within_rec (work:nat) (l1 l2:list sort) : Tot (option (bool & nat)) (decreases l1) =
  match scope_charge work 1 with
  | None -> None
  | Some w ->
    (match l1, l2 with
     | [], [] -> Some (true, w)
     | a :: l1', b :: l2' ->
       (match sort_eq_within_rec w a b with
        | Some (true, w') -> sort_list_eq_within_rec w' l1' l2'
        | r -> r)
     | _, _ -> Some (false, w))

(* What the worklist means: the recursive comparisons of its tasks in order,
   up to the first that is not `Some (true, _)`. *)
let rec sort_tasks_spec (work:nat) (tasks:list sort_task) : Tot (option (bool & nat)) (decreases tasks) =
  match tasks with
  | [] -> Some (true, work)
  | SortPair s t :: rest ->
    (match sort_eq_within_rec work s t with
     | Some (true, w) -> sort_tasks_spec w rest
     | r -> r)
  | SortListPair l1 l2 :: rest ->
    (match sort_list_eq_within_rec work l1 l2 with
     | Some (true, w) -> sort_tasks_spec w rest
     | r -> r)

val lemma_sort_tasks (work:nat) (tasks:list sort_task)
  : Lemma (ensures sort_tasks_within work tasks == sort_tasks_spec work tasks)

val lemma_sort_same (work:nat) (s t:sort)
  : Lemma (sort_eq_within work s t == sort_eq_within_rec work s t)

val lemma_sort_list_same (work:nat) (l1 l2:list sort)
  : Lemma (sort_list_eq_within work l1 l2 == sort_list_eq_within_rec work l1 l2)

val lemma_sort_eq_within_rec (work:nat) (s t:sort)
  : Lemma (requires Some? (sort_eq_within_rec work s t))
          (ensures fst (Some?.v (sort_eq_within_rec work s t)) == sort_eq s t)


val lemma_sort_list_eq_within_rec (work:nat) (l1 l2:list sort)
  : Lemma (requires Some? (sort_list_eq_within_rec work l1 l2))
          (ensures fst (Some?.v (sort_list_eq_within_rec work l1 l2)) == sort_list_eq l1 l2)


val lemma_sort_eq_within (work:nat) (s t:sort)
  : Lemma (requires Some? (sort_eq_within work s t))
          (ensures fst (Some?.v (sort_eq_within work s t)) == sort_eq s t)

val lemma_sort_list_eq_within (work:nat) (l1 l2:list sort)
  : Lemma (requires Some? (sort_list_eq_within work l1 l2))
          (ensures fst (Some?.v (sort_list_eq_within work l1 l2)) == sort_list_eq l1 l2)

val lemma_sort_equal_within (work:nat) (s t:sort)
  : Lemma (requires Some? (sort_eq_within work s t))
          (ensures fst (Some?.v (sort_eq_within work s t)) == (s = t))

val lemma_sorts_match_within (work:nat) (args:list expr) (dom:list sort)
  : Lemma (requires Some? (sorts_match_within work args dom))
          (ensures fst (Some?.v (sorts_match_within work args dom)) == sorts_match args dom)


val lemma_mem_within (work:nat) (scope:list sort) (scopes:list (list sort))
  : Lemma (requires Some? (scope_mem_within work scope scopes))
          (ensures fst (Some?.v (scope_mem_within work scope scopes)) == L.mem scope scopes)


val lemma_nth (scope:list sort) (n:nat)
  : Lemma (requires n < L.length scope)
          (ensures scope_nth scope n == Some (L.index scope n))


val lemma_binder_scope_length (bs scope:list sort)
  : Lemma (L.length (L.append (L.rev bs) scope) == L.length bs + L.length scope)

val lemma_scope_under_rev_acc (bs scope:list sort)
  : Lemma (ensures scope_under bs scope == L.rev_acc bs scope)

val lemma_rev_acc_scope (#a:Type) (bs scope:list a)
  : Lemma (L.rev_acc bs scope == L.append (L.rev bs) scope)

val lemma_scope_under (bs scope:list sort)
  : Lemma (scope_under bs scope == L.append (L.rev bs) scope)

let rec scoped_within_rec (work:nat) (scope:list sort) (len:nat) (e:expr)
  : Tot (option (bool & nat)) (decreases e) =
  match scope_charge work 1 with
  | None -> None
  | Some w ->
    (match e with
     | Var n s ->
       if n < len then
         (match scope_charge w (n + 1) with
          | Some w' ->
            (match scope_nth scope n with
             | Some s' -> sort_eq_within w' s' s
             | None -> Some (false, w'))
          | None -> None)
       else Some (false, w)
     | App f args ->
       (match sorts_match_within w args f.domain with
        | Some (true, w') -> scoped_args_within_rec w' scope len args
        | r -> r)
     | Quantifier k bs s b ->
       (match scope_length_within w bs with
        | Some (m, w1) ->
          (match scope_charge w1 (2 * m + 1) with
           | Some w2 ->
             (match sort_eq_within w2 s (quant_sort k bs (get_sort b)) with
              | Some (true, w3) ->
                (match (if k = Lambda_k then Some (true, w3) else sort_eq_within w3 (get_sort b) bool_sort) with
                 | Some (true, w4) -> scoped_within_rec w4 (L.append (L.rev bs) scope) (m + len) b
                 | r -> r)
              | r -> r)
           | None -> None)
        | None -> None))

and scoped_args_within_rec (work:nat) (scope:list sort) (len:nat) (args:list expr)
  : Tot (option (bool & nat)) (decreases args) =
  match args with
  | [] -> Some (true, work)
  | a :: rest ->
    (match scoped_within_rec work scope len a with
     | Some (true, w) -> scoped_args_within_rec w scope len rest
     | Some (false, w) -> Some (false, w)
     | None -> None)

(* The premise scope of 0ebb92579, proof only. *)
let binder_premise_scope_append (work:nat) (e:binder_entry) (scope:list sort) (len:nat)
  : option (list sort & nat & nat) =
  match e.binder_sorts with
  | None -> Some (scope, len, work)
  | Some bs ->
    (match scope_length_within work bs with
     | Some (m, w) ->
       if m + len > binder_scope_limit then None
       else (match scope_charge w (2 * m + 1) with
             | Some w' -> Some (L.append (L.rev bs) scope, m + len, w')
             | None -> None)
     | None -> None)

(* What the worklist of frames means: the recursive walk of every frame in
   order, up to the first that is not `Some (true, _)`. *)
let rec scoped_frames_spec (work:nat) (frames:list scope_frame)
  : Tot (option (bool & nat)) (decreases frames) =
  match frames with
  | [] -> Some (true, work)
  | (scope, len, es) :: rest ->
    (match scoped_args_within_rec work scope len es with
     | Some (true, w) -> scoped_frames_spec w rest
     | r -> r)

val lemma_scoped_frames (work:nat) (frames:list scope_frame)
  : Lemma (ensures scoped_frames_within work frames == scoped_frames_spec work frames)


val lemma_scoped_same (work:nat) (scope:list sort) (len:nat) (e:expr)
  : Lemma (scoped_within work scope len e == scoped_within_rec work scope len e)

val lemma_scoped_args_same (work:nat) (scope:list sort) (len:nat) (args:list expr)
  : Lemma (scoped_args_within work scope len args == scoped_args_within_rec work scope len args)

val lemma_premise_scope_same (work:nat) (e:binder_entry) (scope:list sort) (len:nat)
  : Lemma (binder_premise_scope_within work e scope len == binder_premise_scope_append work e scope len)

val lemma_scoped_within_rec (work:nat) (scope:list sort) (len:nat) (e:expr)
  : Lemma (requires len == L.length scope /\ Some? (scoped_within_rec work scope len e))
          (ensures fst (Some?.v (scoped_within_rec work scope len e)) == D.scoped scope e)


val lemma_scoped_args_within_rec (work:nat) (scope:list sort) (len:nat) (args:list expr)
  : Lemma (requires len == L.length scope /\ Some? (scoped_args_within_rec work scope len args))
          (ensures fst (Some?.v (scoped_args_within_rec work scope len args)) == D.scoped_args scope args)


val lemma_scoped_within (work:nat) (scope:list sort) (len:nat) (e:expr)
  : Lemma (requires len == L.length scope /\ Some? (scoped_within work scope len e))
          (ensures fst (Some?.v (scoped_within work scope len e)) == D.scoped scope e)

val lemma_scoped_args_within (work:nat) (scope:list sort) (len:nat) (args:list expr)
  : Lemma (requires len == L.length scope /\ Some? (scoped_args_within work scope len args))
          (ensures fst (Some?.v (scoped_args_within work scope len args)) == D.scoped_args scope args)

val lemma_judgment_scoped_within (work:nat) (scope:list sort) (len:nat) (j:judgment)
  : Lemma (requires len == L.length scope /\ Some? (judgment_scoped_within work scope len j) /\
                    fst (Some?.v (judgment_scoped_within work scope len j)) == true)
          (ensures binder_judgment_scoped scope j)

val lemma_premise_scope_within (work:nat) (e:binder_entry) (scope:list sort) (len:nat)
  : Lemma (requires len == L.length scope /\ Some? (binder_premise_scope_within work e scope len))
          (ensures (let (s', len', _) = Some?.v (binder_premise_scope_within work e scope len) in
                    s' == premise_scope_of e scope /\ len' == L.length s'))

val lemma_premises_within (t:scope_demands) (k:int) (ps:list int) (scope:list sort) (work:nat)
  : Lemma (requires Some? (scope_premises_demanded t k ps scope work))
          (ensures premises_demanded t k ps scope)


val lemma_entry_checked (t:scope_demands) (k:int) (e:binder_entry) (j:judgment)
                            (scopes:list (list sort)) (work:nat)
  : Lemma (requires Some? (scope_entry_checked t k e j scopes work))
          (ensures entry_scoped t k e j scopes)


val lemma_entries_checked (t:scope_demands) (cache:I.index_tree judgment) (k:nat)
                              (entries:list binder_entry) (work:nat)
  : Lemma (requires Some? (scope_entries_checked t cache k entries work))
          (ensures entries_scoped t cache k entries)


val lemma_premises_demanded (t:scope_demands) (k:int) (ps:list int) (scope:list sort) (p:int)
  : Lemma (requires premises_demanded t k ps scope /\ L.memP p ps)
          (ensures 0 <= p /\ p < k /\ L.memP scope (scope_demanded t p))


val lemma_entry_scoped (t:scope_demands) (k:int) (e:binder_entry) (j:judgment)
                           (scopes:list (list sort)) (s:list sort)
  : Lemma (requires entry_scoped t k e j scopes /\ L.memP s scopes)
          (ensures binder_judgment_scoped s j /\ premises_demanded t k e.binder_premises (premise_scope_of e s))


val lemma_entries_scoped (t:scope_demands) (cache:I.index_tree judgment) (k:nat)
                             (entries:list binder_entry) (i:nat)
  : Lemma (requires entries_scoped t cache k entries /\ i < L.length entries)
          (ensures Some? (I.index_find cache (k + i)) /\
                   entry_scoped t (k + i) (L.index entries i) (Some?.v (I.index_find cache (k + i)))
                     (scope_demanded t (k + i)))


val lemma_scoped_at (t:scope_demands) (cache:I.index_tree judgment) (entries:list binder_entry)
                    (k:nat) (s:list sort)
  : Lemma (requires entries_scoped t cache 0 entries /\ k < L.length entries /\ L.memP s (scope_demanded t k))
          (ensures Some? (I.index_find cache k) /\
                   binder_judgment_scoped s (Some?.v (I.index_find cache k)) /\
                   premises_demanded t k (L.index entries k).binder_premises
                     (premise_scope_of (L.index entries k) s))

val lemma_guard (count work:nat) (c:binder_certificate) (cache:I.index_tree judgment)
  : Lemma (requires binder_scoped_within count work c cache)
          (ensures 0 <= c.binder_root /\ c.binder_root < L.length c.binder_entries /\
                   Some? (binder_scopes count work c) /\
                   L.memP [] (scope_demanded (fst (Some?.v (binder_scopes count work c))) c.binder_root) /\
                   entries_scoped (fst (Some?.v (binder_scopes count work c))) cache 0 c.binder_entries)

val lemma_root_scoped (count work:nat) (c:binder_certificate) (cache:I.index_tree judgment)
  : Lemma (requires binder_scoped_within count work c cache)
          (ensures 0 <= c.binder_root /\ c.binder_root < L.length c.binder_entries /\
                   Some? (I.index_find cache c.binder_root) /\
                   binder_judgment_scoped [] (Some?.v (I.index_find cache c.binder_root)))

val lemma_edge_scoped (count work:nat) (c:binder_certificate) (cache:I.index_tree judgment)
                      (t:scope_demands) (k:nat) (s:list sort) (p:int)
  : Lemma (requires binder_scoped_within count work c cache /\ Some? (binder_scopes count work c) /\
                    fst (Some?.v (binder_scopes count work c)) == t /\
                    k < L.length c.binder_entries /\ L.memP s (scope_demanded t k) /\
                    L.memP p (L.index c.binder_entries k).binder_premises)
          (ensures (let s' = premise_scope_of (L.index c.binder_entries k) s in
                    Some? (I.index_find cache k) /\ binder_judgment_scoped s (Some?.v (I.index_find cache k)) /\
                    0 <= p /\ p < k /\ L.memP s' (scope_demanded t p) /\
                    Some? (I.index_find cache p) /\ binder_judgment_scoped s' (Some?.v (I.index_find cache p))))
