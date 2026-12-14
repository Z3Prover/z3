module Z3.Arena.Pb.Rewriter

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

module U = FStar.UInt32

(* False, true, atom, not, and, or, >=, <=, =, empty sum, weighted term. *)
type node = { op:U.t; left:U.t; right:U.t; magnitude:U.t; negative:bool; depth:U.t }
type packet = {
  n0:node; n1:node; n2:node; n3:node; n4:node; n5:node; n6:node; n7:node;
  n8:node; n9:node; n10:node; n11:node; n12:node; n13:node; n14:node; n15:node;
  n16:node; n17:node; n18:node; n19:node; n20:node; n21:node; n22:node; n23:node;
  n24:node; n25:node; n26:node; n27:node; n28:node; n29:node; n30:node; n31:node;
  source:U.t; target:U.t
}
[@@"opaque_to_smt"]
let get (p:packet) (i:U.t) : node =
  if i = 0ul then p.n0 else if i = 1ul then p.n1
  else if i = 2ul then p.n2 else if i = 3ul then p.n3
  else if i = 4ul then p.n4 else if i = 5ul then p.n5
  else if i = 6ul then p.n6 else if i = 7ul then p.n7
  else if i = 8ul then p.n8 else if i = 9ul then p.n9
  else if i = 10ul then p.n10 else if i = 11ul then p.n11
  else if i = 12ul then p.n12 else if i = 13ul then p.n13
  else if i = 14ul then p.n14 else if i = 15ul then p.n15
  else if i = 16ul then p.n16 else if i = 17ul then p.n17
  else if i = 18ul then p.n18 else if i = 19ul then p.n19
  else if i = 20ul then p.n20 else if i = 21ul then p.n21
  else if i = 22ul then p.n22 else if i = 23ul then p.n23
  else if i = 24ul then p.n24 else if i = 25ul then p.n25
  else if i = 26ul then p.n26 else if i = 27ul then p.n27
  else if i = 28ul then p.n28 else if i = 29ul then p.n29
  else if i = 30ul then p.n30 else p.n31

let sum_node (n:node) = n.op = 9ul || n.op = 10ul
let operand (p:packet) (i j depth:U.t) (sum:bool) =
  U.lt j i && U.lt (get p j).depth depth && sum_node (get p j) = sum
let valid_node (p:packet) (i:U.t) =
  let n = get p i in
  U.lte n.depth 12ul &&
  (if n.op = 0ul || n.op = 1ul || n.op = 9ul then not n.negative
   else if n.op = 2ul then not n.negative && U.lt n.magnitude 3ul
   else if n.op = 3ul then not n.negative && operand p i n.left n.depth false
   else if n.op = 4ul || n.op = 5ul then
     not n.negative && operand p i n.left n.depth false && operand p i n.right n.depth false
   else if n.op = 6ul || n.op = 7ul || n.op = 8ul then
     U.lte n.magnitude 128ul && operand p i n.left n.depth true
   else if n.op = 10ul then U.lte n.magnitude 128ul &&
     operand p i n.left n.depth true && operand p i n.right n.depth false
   else false)
let rec valid_nodes (p:packet) (i:U.t{U.v i <= 32}) : Tot bool
  (decreases (32 - U.v i)) =
  if i = 32ul then true else valid_node p i && valid_nodes p (U.add i 1ul)

type result = { truth:bool; positive:U.t; negative:U.t }
let zero () : result = { truth=false; positive=0ul; negative=0ul }

let rec evaluate (p:packet) (i:U.t) (x y z:bool)
  : Tot (v:result{U.v v.positive <= 128 * (U.v i + 1) /\
                 U.v v.negative <= 128 * (U.v i + 1)})
  (decreases (U.v i)) =
  if U.lte 32ul i then zero () else
  let n = get p i in
  if n.op = 1ul then { (zero ()) with truth=true }
  else if n.op = 2ul then
    { (zero ()) with truth=(if n.magnitude = 0ul then x else if n.magnitude = 1ul then y else z) }
  else if U.lt n.left i then
    let a = evaluate p n.left x y z in
    if n.op = 3ul then { (zero ()) with truth=not a.truth }
    else if (n.op = 6ul || n.op = 7ul || n.op = 8ul) && U.lte n.magnitude 128ul then
      let left = U.add a.positive (if n.negative then n.magnitude else 0ul) in
      let right = U.add a.negative (if n.negative then 0ul else n.magnitude) in
      { (zero ()) with truth=(if n.op = 6ul then U.lte right left
                             else if n.op = 7ul then U.lte left right else left = right) }
    else if U.lt n.right i then
      let b = evaluate p n.right x y z in
      if n.op = 4ul || n.op = 5ul then
        { (zero ()) with truth=(if n.op = 4ul then a.truth && b.truth else a.truth || b.truth) }
      else if n.op = 10ul && U.lte n.magnitude 128ul then
        { truth=false;
          positive=U.add a.positive (if b.truth && not n.negative then n.magnitude else 0ul);
          negative=U.add a.negative (if b.truth && n.negative then n.magnitude else 0ul) }
      else zero ()
    else zero ()
  else zero ()

type mathematical_result = { holds:bool; sum:int }
let math_zero () : mathematical_result = { holds=false; sum=0 }
let rec meaning (p:packet) (i:U.t) (x y z:bool)
  : Tot mathematical_result (decreases (U.v i)) =
  if U.lte 32ul i then math_zero () else
  let n = get p i in
  if n.op = 1ul then { (math_zero ()) with holds=true }
  else if n.op = 2ul then
    { (math_zero ()) with holds=(if n.magnitude = 0ul then x else if n.magnitude = 1ul then y else z) }
  else if U.lt n.left i then
    let a = meaning p n.left x y z in
    let coefficient = if n.negative then -(U.v n.magnitude) else U.v n.magnitude in
    if n.op = 3ul then { (math_zero ()) with holds=not a.holds }
    else if (n.op = 6ul || n.op = 7ul || n.op = 8ul) && U.lte n.magnitude 128ul then
      { (math_zero ()) with holds=(if n.op = 6ul then a.sum >= coefficient
                                  else if n.op = 7ul then a.sum <= coefficient
                                  else a.sum = coefficient) }
    else if U.lt n.right i then
      let b = meaning p n.right x y z in
      if n.op = 4ul || n.op = 5ul then
        { (math_zero ()) with holds=(if n.op = 4ul then a.holds && b.holds else a.holds || b.holds) }
      else if n.op = 10ul && U.lte n.magnitude 128ul then
        { holds=false; sum=a.sum + (if b.holds then coefficient else 0) }
      else math_zero ()
    else math_zero ()
  else math_zero ()

let rec lemma_evaluate (p:packet) (i:U.t) (x y z:bool)
  : Lemma (ensures
      (evaluate p i x y z).truth == (meaning p i x y z).holds /\
      U.v (evaluate p i x y z).positive - U.v (evaluate p i x y z).negative ==
        (meaning p i x y z).sum)
    (decreases (U.v i)) =
  if U.lte 32ul i then () else
  let n = get p i in
  if n.op = 1ul || n.op = 2ul then ()
  else if U.lt n.left i then (
    lemma_evaluate p n.left x y z;
    if n.op = 3ul then ()
    else if (n.op = 6ul || n.op = 7ul || n.op = 8ul) && U.lte n.magnitude 128ul then ()
    else if U.lt n.right i then (
      lemma_evaluate p n.right x y z;
      if n.op = 4ul || n.op = 5ul then ()
      else if n.op = 10ul && U.lte n.magnitude 128ul then ()
      else ()))

let checked (p:packet) =
  U.lt p.source 32ul && U.lt p.target 32ul && valid_nodes p 0ul &&
  not (sum_node (get p p.source)) && not (sum_node (get p p.target))
let same (p:packet) (x y z:bool) =
  (evaluate p p.source x y z).truth = (evaluate p p.target x y z).truth
let all_values (f:bool -> bool -> bool -> bool) =
  f false false false && f false false true &&
  f false true false && f false true true &&
  f true false false && f true false true &&
  f true true false && f true true true

#push-options "--fuel 0 --ifuel 0"
let lemma_all_at (f:bool -> bool -> bool -> bool) (x y z:bool)
  : Lemma (requires (all_values f)) (ensures (f x y z)) =
  if x then (
    if y then (if z then () else ())
    else (if z then () else ()))
  else (
    if y then (if z then () else ())
    else (if z then () else ()))

let lemma_same_model (p:packet) (x y z:bool)
  : Lemma (requires (same p x y z)) (ensures
      (meaning p p.source x y z).holds == (meaning p p.target x y z).holds) =
  lemma_evaluate p p.source x y z;
  lemma_evaluate p p.target x y z

let lemma_all_models (p:packet)
  : Lemma (requires (all_values (same p))) (ensures
      forall (x y z:bool). (meaning p p.source x y z).holds ==
                          (meaning p p.target x y z).holds) =
  let outer (x:bool) : Lemma (forall (y z:bool).
      (meaning p p.source x y z).holds == (meaning p p.target x y z).holds) =
    let middle (y:bool) : Lemma (forall (z:bool).
        (meaning p p.source x y z).holds == (meaning p p.target x y z).holds) =
      let inner (z:bool) : Lemma (
          (meaning p p.source x y z).holds == (meaning p p.target x y z).holds) =
        lemma_all_at (same p) x y z;
        lemma_same_model p x y z in
      FStar.Classical.forall_intro inner in
    FStar.Classical.forall_intro middle in
  FStar.Classical.forall_intro outer

let check (p:packet)
  : b:bool{b ==> checked p /\
      (forall (x y z:bool). (meaning p p.source x y z).holds == (meaning p p.target x y z).holds)} =
  if checked p &&
     same p false false false && same p false false true &&
     same p false true false && same p false true true &&
     same p true false false && same p true false true &&
     same p true true false && same p true true true then (
    lemma_all_models p;
    true)
  else false
#pop-options
