module Z3.Arena.FiniteField.Rewriter

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

module U = FStar.UInt32

type modulus = p:U.t{2 <= U.v p /\ U.v p <= 7}
(* Tags: literal, variable, add, multiply, negate, true, false, field equality. *)
type node = { op:U.t; left:U.t; right:U.t; value:U.t; depth:U.t }
type packet = {
  n0:node; n1:node; n2:node; n3:node; n4:node; n5:node; n6:node; n7:node;
  n8:node; n9:node; n10:node; n11:node; n12:node; n13:node; n14:node; n15:node;
  modulus:U.t; source:U.t; target:U.t;
}
let get (p:packet) (i:U.t) : node =
  if i = 0ul then p.n0 else if i = 1ul then p.n1
  else if i = 2ul then p.n2 else if i = 3ul then p.n3
  else if i = 4ul then p.n4 else if i = 5ul then p.n5
  else if i = 6ul then p.n6 else if i = 7ul then p.n7
  else if i = 8ul then p.n8 else if i = 9ul then p.n9
  else if i = 10ul then p.n10 else if i = 11ul then p.n11
  else if i = 12ul then p.n12 else if i = 13ul then p.n13
  else if i = 14ul then p.n14 else p.n15

let boolean (n:node) = n.op = 6ul || n.op = 7ul || n.op = 8ul
let operand (p:packet) (i j depth:U.t) =
  U.lt j i && U.lt (get p j).depth depth && not (boolean (get p j))
let valid_node (p:packet) (i:U.t) =
  let n = get p i in
  U.lte n.depth 8ul &&
  (if n.op = 1ul then U.lt n.value p.modulus
   else if n.op = 2ul then U.lt n.value 3ul
   else if n.op = 6ul || n.op = 7ul then true
   else if n.op = 3ul || n.op = 4ul || n.op = 8ul then
     operand p i n.left n.depth && operand p i n.right n.depth
   else if n.op = 5ul then operand p i n.left n.depth
   else false)
let rec valid_nodes (p:packet) (i:U.t{U.v i <= 16}) : Tot bool
  (decreases (16 - U.v i)) =
  if i = 16ul then true else valid_node p i && valid_nodes p (U.add i 1ul)

let rec evaluate (p:packet) (m:modulus) (i:U.t) (x y z:U.t)
  : Tot (v:U.t{U.v v < U.v m}) (decreases (U.v i)) =
  let n = get p i in
  if n.op = 1ul then U.rem n.value m
  else if n.op = 2ul then U.rem (if n.value = 0ul then x else if n.value = 1ul then y else z) m
  else if n.op = 6ul then 1ul
  else if n.op = 7ul then 0ul
  else if U.lt n.left i then
    let a = evaluate p m n.left x y z in
    if n.op = 5ul then U.rem (U.sub m a) m
    else if U.lt n.right i then
      let b = evaluate p m n.right x y z in
      if n.op = 3ul then U.rem (U.add a b) m
      else if n.op = 4ul then U.rem (U.mul a b) m
      else if n.op = 8ul then (if a = b then 1ul else 0ul)
      else 0ul
    else 0ul
  else 0ul

#push-options "--fuel 0 --ifuel 0"
let rec check_z (p:packet) (m:modulus) (x y:U.t) (z:U.t{U.v z <= U.v m})
  : Tot (b:bool{b ==> (forall (k:U.t). U.v z <= U.v k /\ U.v k < U.v m ==>
      evaluate p m p.source x y k == evaluate p m p.target x y k)})
  (decreases (U.v m - U.v z)) =
  if z = m then true
  else if evaluate p m p.source x y z <> evaluate p m p.target x y z then false
  else if not (check_z p m x y (U.add z 1ul)) then false
  else (
    let point (k:U.t) : Lemma (
        U.v z <= U.v k /\ U.v k < U.v m ==>
        evaluate p m p.source x y k == evaluate p m p.target x y k) =
      if U.v k = U.v z then U.v_inj k z else () in
    FStar.Classical.forall_intro point;
    true)

let rec check_y (p:packet) (m:modulus) (x:U.t) (y:U.t{U.v y <= U.v m})
  : Tot (b:bool{b ==> (forall (j k:U.t). U.v y <= U.v j /\ U.v j < U.v m /\ U.v k < U.v m ==>
      evaluate p m p.source x j k == evaluate p m p.target x j k)})
  (decreases (U.v m - U.v y)) =
  if y = m then true
  else if not (check_z p m x y 0ul) then false
  else if not (check_y p m x (U.add y 1ul)) then false
  else (
    let point (j:U.t) : Lemma (forall (k:U.t).
        U.v y <= U.v j /\ U.v j < U.v m /\ U.v k < U.v m ==>
        evaluate p m p.source x j k == evaluate p m p.target x j k) =
      if U.v j = U.v y then U.v_inj j y else () in
    FStar.Classical.forall_intro point;
    true)

let rec check_x (p:packet) (m:modulus) (x:U.t{U.v x <= U.v m})
  : Tot (b:bool{b ==> (forall (i j k:U.t).
      U.v x <= U.v i /\ U.v i < U.v m /\ U.v j < U.v m /\ U.v k < U.v m ==>
      evaluate p m p.source i j k == evaluate p m p.target i j k)})
  (decreases (U.v m - U.v x)) =
  if x = m then true
  else if not (check_y p m x 0ul) then false
  else if not (check_x p m (U.add x 1ul)) then false
  else (
    let point (i:U.t) : Lemma (forall (j k:U.t).
        U.v x <= U.v i /\ U.v i < U.v m /\ U.v j < U.v m /\ U.v k < U.v m ==>
        evaluate p m p.source i j k == evaluate p m p.target i j k) =
      if U.v i = U.v x then U.v_inj i x else () in
    FStar.Classical.forall_intro point;
    true)
#pop-options

let supported (m:U.t) = m = 2ul || m = 3ul || m = 5ul || m = 7ul
let checked (p:packet) =
  supported p.modulus && U.lt p.source 16ul && U.lt p.target 16ul &&
  valid_nodes p 0ul && boolean (get p p.source) = boolean (get p p.target)
let check (p:packet)
  : b:bool{b ==> checked p /\
      (forall (i j k:U.t). U.v i < U.v p.modulus /\ U.v j < U.v p.modulus /\ U.v k < U.v p.modulus ==>
        evaluate p p.modulus p.source i j k == evaluate p p.modulus p.target i j k)} =
  if checked p then check_x p p.modulus 0ul else false
