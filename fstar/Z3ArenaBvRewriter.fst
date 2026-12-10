module Z3ArenaBvRewriter

#set-options "--smtencoding.nl_arith_repr native --fuel 3 --ifuel 1 --z3rlimit 50"

open Z3ArenaPilot
module U = FStar.UInt32
module I = FStar.Int32
module C = Z3ArenaBvCertificates

type produced = r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/
                      (U.gte r.rule 101ul /\ U.lte r.rule 248ul /\ U.gt r.kind 0ul /\ U.lte r.kind 148ul)}

let bv (n:node) = valid_id n && n.sort_tag = 3ul && U.gt n.width 0ul
let same (a b:node) = bv a && bv b && a.width = b.width
let flag (n:node) (mask:U.t) =
  n.op = 76ul && n.arity = 0ul && n.parameters = 2ul && U.logand n.constant mask <> 0ul
let z (n:node) = flag n 1ul
let one (n:node) = flag n 2ul
let ones (n:node) = flag n 4ul
let minimum (n:node) = flag n 8ul
let maximum (n:node) = flag n 16ul
let parameterized (n:node) (op:U.t) =
  n.op = op && n.arity = 1ul && n.parameters = 1ul && U.lte n.high 2147483647ul
let slice (n:node) =
  n.op = 8ul && n.arity = 1ul && n.parameters = 2ul && U.lte n.low n.high &&
  U.lt n.high 2147483647ul && n.width = U.add (U.sub n.high n.low) 1ul
let add_fits (x y:U.t) = U.lte x (U.sub 4294967295ul y)
let parameter_sum_fits (x y:U.t) =
  U.lte y 2147483647ul && U.lte x (U.sub 2147483647ul y)
let extension_shape (n child:node) =
  (parameterized n 18ul || parameterized n 19ul) && bv child && n.arg0 = child.id &&
  add_fits child.width n.high && n.width = U.add child.width n.high
let application (p:request) =
  valid_id p.source && U.gt p.source.arity 0ul && valid_id p.left && p.source.arg0 = p.left.id &&
  (U.lt p.source.arity 2ul || (valid_id p.right && p.source.arg1 = p.right.id)) &&
  (U.lt p.source.arity 3ul || (valid_id p.third && p.source.arg2 = p.third.id))
let unary_bv (p:request) =
  application p && p.source.arity = 1ul && bv p.source && bv p.left
let binary_bv (p:request) =
  application p && p.source.arity = 2ul && bv p.source && same p.left p.right &&
  p.source.width = p.left.width && p.source.parameters = 0ul
let unary_same (p:request) = unary_bv p && p.source.width = p.left.width && p.source.parameters = 0ul

let emit (kind:U.t{U.gt kind 0ul && U.lte kind 148ul})
         (operand second opcode high low width:U.t) (number:I.t)
  : r:plan{r.kind = kind /\ r.rule = U.add 100ul kind /\ r.operand = operand /\
           r.second = second /\ r.opcode = opcode /\ r.high = high /\ r.low = low /\
           r.width = width /\ r.number = number} =
  let empty = failed () in
  { empty with rule = U.add 100ul kind; kind = kind; operand = operand;
               second = second; opcode = opcode; high = high; low = low; width = width; number = number }

let selected (id:U.t) : r:produced{r.kind = 1ul /\ r.result = id /\ r.operand = id} =
  let r = emit 1ul id 0ul 0ul 0ul 0ul 0ul I.zero in
  { r with result = id }
let constant (w:U.t) (n:I.t) : r:produced{r.kind = 3ul /\ r.width = w /\ r.number = n} =
  emit 3ul 0ul 0ul 0ul 0ul 0ul w n
let boolean (v:bool) : r:produced{r.kind = 4ul /\ r.number = (if v then I.one else I.zero)} =
  emit 4ul 0ul 0ul 0ul 0ul 0ul 0ul (if v then I.one else I.zero)
let unary_plan (op x:U.t) : r:produced{r.kind = 5ul /\ r.opcode = op /\ r.operand = x} =
  emit 5ul x 0ul op 0ul 0ul 0ul I.zero
let binary_plan (op x y:U.t) : r:produced{r.kind = 6ul /\ r.opcode = op /\ r.operand = x /\ r.second = y} =
  emit 6ul x y op 0ul 0ul 0ul I.zero
let extraction (x high low:U.t)
  : r:produced{r.kind = 7ul /\ r.operand = x /\ r.high = high /\ r.low = low} =
  emit 7ul x 0ul 8ul high low 0ul I.zero
let extension (op x count:U.t)
  : r:produced{r.kind = 8ul /\ r.opcode = op /\ r.operand = x /\ r.high = count} =
  emit 8ul x 0ul op count 0ul 0ul I.zero
let recipe (kind:U.t{U.gt kind 0ul && U.lte kind 148ul}) (p:request)
  : r:produced{r.kind = kind /\ r.operand = p.left.id /\ r.second = p.right.id /\
               r.opcode = p.source.op /\ r.high = p.source.high /\ r.low = p.source.low /\
               r.width = p.source.width /\ r.number = I.zero} =
  emit kind p.left.id p.right.id p.source.op p.source.high p.source.low p.source.width I.zero

let arithmetic (p:request) : produced =
  let op = p.source.op in
  if unary_same p && (op = 11ul || op = 13ul) then selected p.left.id
  else if unary_same p && op = 10ul && unary p.left 10ul && valid_id p.factor &&
     p.left.arg0 = p.factor.id && same p.factor p.source then selected p.factor.id
  else if binary_bv p && (op = 11ul || op = 12ul) && z p.right then selected p.left.id
  else if binary_bv p && op = 11ul && z p.left then selected p.right.id
  else if binary_bv p && op = 13ul && one p.right then selected p.left.id
  else if binary_bv p && op = 13ul && one p.left then selected p.right.id
  else if binary_bv p && op = 13ul && (z p.left || z p.right) then constant p.source.width I.zero
  else if binary_bv p && op = 13ul && U.gt p.source.width 1ul && ones p.right then unary_plan 10ul p.left.id
  else if binary_bv p && op = 13ul && U.gt p.source.width 1ul && ones p.left then unary_plan 10ul p.right.id
  else if binary_bv p && op = 12ul && p.left.id = p.right.id then constant p.source.width I.zero
  else if application p && bv p.source && bv p.left && p.source.width = p.left.width &&
          U.gte p.source.arity 2ul && p.source.parameters = 0ul &&
          (op = 11ul || op = 13ul) && p.left.op = op && U.gte p.left.arity 2ul && p.left.parameters = 0ul then
    let r = recipe 100ul p in { r with result = p.source.id }
  else if binary_bv p && op = 12ul then recipe 101ul p
  else if unary_same p && op = 10ul && p.left.op = 11ul && U.gte p.left.arity 2ul && p.left.parameters = 0ul then
    recipe 102ul p
  else failed ()

let bitwise (p:request) : produced =
  let op = p.source.op in
  if unary_same p && (op = 14ul || op = 15ul || op = 16ul) then selected p.left.id
  else if unary_same p && op = 79ul then unary_plan 9ul p.left.id
  else if unary_same p && op = 9ul && unary p.left 9ul && valid_id p.factor &&
     p.left.arg0 = p.factor.id && same p.factor p.source then selected p.factor.id
  else if unary_same p && op = 9ul && z p.left then constant p.source.width (I.int_to_t (-1))
  else if unary_same p && op = 9ul && ones p.left then constant p.source.width I.zero
  else if binary_bv p && (op = 14ul || op = 15ul) && p.left.id = p.right.id then selected p.left.id
  else if binary_bv p && op = 16ul && p.left.id = p.right.id then constant p.source.width I.zero
  else if binary_bv p && op = 14ul && (z p.left || z p.right) then constant p.source.width I.zero
  else if binary_bv p && op = 15ul && (ones p.left || ones p.right) then constant p.source.width (I.int_to_t (-1))
  else if binary_bv p && ((op = 14ul && ones p.right) || ((op = 15ul || op = 16ul) && z p.right)) then selected p.left.id
  else if binary_bv p && ((op = 14ul && ones p.left) || ((op = 15ul || op = 16ul) && z p.left)) then selected p.right.id
  else if binary_bv p && op = 16ul && ones p.right then unary_plan 9ul p.left.id
  else if binary_bv p && op = 16ul && ones p.left then unary_plan 9ul p.right.id
  else if binary_bv p && (op = 14ul || op = 15ul || op = 16ul) &&
          ((unary p.left 9ul && p.left.arg0 = p.right.id) || (unary p.right 9ul && p.right.arg0 = p.left.id)) then
    constant p.source.width (if op = 14ul then I.zero else I.int_to_t (-1))
  else if application p && bv p.source && same p.source p.left && U.gte p.source.arity 2ul &&
          p.source.parameters = 0ul && p.flat && (op = 14ul || op = 15ul || op = 16ul) &&
          p.left.op = op && U.gte p.left.arity 2ul && p.left.parameters = 0ul then
    let r = recipe 100ul p in { r with result = p.source.id }
  else if unary_same p && op = 9ul && p.not_simpl && p.left.op = 17ul && U.gte p.left.arity 2ul then recipe 146ul p
  else if binary_bv p && (op = 77ul || op = 78ul || op = 79ul) then recipe 147ul p
  else failed ()

let structural (p:request) : produced =
  let op = p.source.op in
  if unary_bv p && (op = 18ul || op = 19ul) && p.source.parameters = 1ul &&
     p.source.high = 0ul && p.source.width = p.left.width then selected p.left.id
  else if unary_bv p && (op = 18ul || op = 19ul) && p.source.parameters = 1ul &&
          add_fits p.left.width p.source.high && p.source.width = U.add p.left.width p.source.high &&
          U.lte p.source.width 2147483647ul &&
          parameterized p.left op && extension_shape p.left p.factor &&
          parameter_sum_fits p.source.high p.left.high then extension op p.factor.id (U.add p.source.high p.left.high)
  else if unary_bv p && op = 19ul && p.source.parameters = 1ul && parameterized p.left 18ul &&
          U.lte p.source.width 2147483647ul &&
          U.gt p.left.high 0ul && extension_shape p.left p.factor &&
          parameter_sum_fits p.source.high p.left.high && add_fits p.left.width p.source.high &&
          p.source.width = U.add p.left.width p.source.high then
    extension 18ul p.factor.id (U.add p.source.high p.left.high)
  else if unary_bv p && (op = 18ul || op = 19ul) && p.source.parameters = 1ul &&
          U.lte p.source.high 2147483647ul &&
          U.lte p.source.width 2147483647ul &&
          U.gt p.source.high 0ul && add_fits p.left.width p.source.high &&
          p.source.width = U.add p.left.width p.source.high &&
          (op = 18ul || (p.elim_sign_ext && U.lte p.left.width 2147483647ul)) then recipe 108ul p
  else if unary_bv p && slice p.source && U.lt p.source.high p.left.width &&
          slice p.left && bv p.factor && U.lte p.factor.width 2147483647ul && p.left.arg0 = p.factor.id &&
          parameter_sum_fits p.source.high p.left.low && parameter_sum_fits p.source.low p.left.low &&
          U.lt (U.add p.source.high p.left.low) p.factor.width then
    extraction p.factor.id (U.add p.source.high p.left.low) (U.add p.source.low p.left.low)
  else if unary_bv p && slice p.source && U.lt p.source.high p.left.width &&
          extension_shape p.left p.factor && U.lte p.factor.width 2147483647ul &&
          U.lt p.source.high p.factor.width then
    extraction p.factor.id p.source.high p.source.low
  else if unary_bv p && slice p.source && U.lt p.source.high p.left.width &&
          extension_shape p.left p.factor then recipe 109ul p
  else if unary_bv p && slice p.source && U.lt p.source.high p.left.width &&
          p.left.op = 17ul && U.gte p.left.arity 2ul then recipe 105ul p
  else if unary_bv p && slice p.source && U.lt p.source.high p.left.width && p.left.op = 52ul && p.left.arity = 3ul then recipe 110ul p
  else if unary_bv p && slice p.source && U.lt p.source.high p.left.width && p.extract_prop &&
          ((p.left.op = 14ul || p.left.op = 15ul || p.left.op = 16ul || p.left.op = 9ul) ||
           (p.source.low = 0ul && (p.left.op = 11ul || p.left.op = 13ul || p.left.op = 10ul))) then recipe 111ul p
  else if application p && op = 17ul && bv p.source && p.source.parameters = 0ul &&
          U.lte p.source.width 2147483647ul &&
          U.gte p.source.arity 2ul && p.left.op = 17ul && U.gte p.left.arity 2ul then
    let r = recipe 100ul p in { r with result = p.source.id }
  else if application p && op = 17ul && p.source.arity = 2ul && bv p.source &&
          slice p.left && slice p.right && bv p.factor && U.lte p.factor.width 2147483647ul &&
          p.left.arg0 = p.factor.id &&
          p.right.arg0 = p.factor.id && U.gt p.left.low 0ul && p.right.high = U.sub p.left.low 1ul &&
          U.lt p.left.high p.factor.width &&
          p.source.width = U.add (U.sub p.left.high p.right.low) 1ul then
    extraction p.factor.id p.left.high p.right.low
  else if unary_bv p && op = 27ul && p.source.parameters = 1ul && p.source.high = 1ul && same p.source p.left then selected p.left.id
  else if unary_bv p && op = 27ul && p.source.parameters = 1ul &&
          U.lte p.source.high 2147483647ul &&
          (if p.source.high = 0ul then false
           else U.lte p.left.width (U.div 2147483647ul p.source.high)) &&
          p.source.width = U.mul p.left.width p.source.high then recipe 118ul p
  else failed ()

let comparisons (p:request) : produced =
  let op = p.source.op in
  let comparison = U.gte op 28ul && U.lte op 35ul in
  if application p && p.source.arity = 2ul && p.source.sort_tag = 0ul && p.source.parameters = 0ul &&
     same p.left p.right && comparison then
    let strict = op = 28ul || op = 30ul || op = 32ul || op = 34ul in
    let greater = op = 30ul || op = 31ul || op = 34ul || op = 35ul in
    let signed = U.gte op 32ul in
    let a = if greater then p.right else p.left in
    let b = if greater then p.left else p.right in
    let min_a = if signed then minimum a else z a in
    let min_b = if signed then minimum b else z b in
    let max_a = if signed then maximum a else ones a in
    let max_b = if signed then maximum b else ones b in
    if a.id = b.id then boolean (not strict)
    else if (not strict && (min_a || max_b)) then boolean true
    else if strict && (min_b || max_a) then boolean false
    else if not strict && (min_b || max_a) then emit 113ul a.id b.id 51ul 0ul 0ul 0ul I.zero
    else if strict then emit 112ul b.id a.id (if signed then 33ul else 29ul) 0ul 0ul 0ul I.zero
    else if greater then binary_plan (if signed then 33ul else 29ul) a.id b.id
    else failed ()
  else if application p && op = 51ul && p.source.arity = 2ul && p.source.sort_tag = 0ul &&
          p.source.parameters = 0ul && same p.left p.right then
    if p.left.id = p.right.id then boolean true
    else if unary p.left 10ul && unary p.right 10ul && bv p.factor && bv p.right0 &&
            p.left.arg0 = p.factor.id && p.right.arg0 = p.right0.id then
      emit 113ul p.factor.id p.right0.id 51ul 0ul 0ul 0ul I.zero
    else if p.left.width = 1ul && p.bit2bool && (z p.right || one p.right) then recipe 128ul p
    else if p.right.width = 1ul && p.bit2bool && (z p.left || one p.left) then
      let r = recipe 128ul p in { r with operand = p.right.id; second = p.left.id }
    else if p.split_concat_eq && U.lte p.left.width 2147483647ul &&
            (p.left.op = 17ul || p.right.op = 17ul) then recipe 127ul p
    else failed ()
  else failed ()

let shifts (p:request) : produced =
  let op = p.source.op in
  if binary_bv p && (op = 20ul || op = 21ul || op = 22ul) then
    if z p.right || z p.left then selected p.left.id
    else if p.right.op = 76ul && p.right.value_valid && p.right.parameters = 2ul && p.right.arity = 0ul then
      let amount = p.right.value in
      if U.gte amount p.source.width then
        if op = 22ul then
          if U.lte p.source.width 2147483647ul then recipe 116ul p else failed ()
        else constant p.source.width I.zero
      else if U.gt amount 0ul && U.lte p.source.width 2147483647ul then
        let r = recipe (if op = 20ul then 114ul else if op = 21ul then 115ul else 148ul) p in
        { r with high = amount }
      else failed ()
    else failed ()
  else if unary_bv p && (op = 23ul || op = 24ul) && p.source.parameters = 1ul &&
          U.lte p.source.width 2147483647ul && same p.source p.left then
    let amount = U.rem p.source.high p.source.width in
    if amount = 0ul then selected p.left.id
    else let r = recipe (if op = 23ul then 117ul else 119ul) p in { r with high = amount }
  else if binary_bv p && (op = 25ul || op = 26ul) && p.right.op = 76ul &&
          p.right.value_valid && p.right.parameters = 2ul && p.right.arity = 0ul &&
          U.lte p.source.width 2147483647ul then
    let amount = U.rem p.right.value p.source.width in
    if amount = 0ul then selected p.left.id
    else let r = recipe (if op = 25ul then 117ul else 119ul) p in { r with high = amount }
  else failed ()

let predicates (p:request) : produced =
  let op = p.source.op in
  if application p && op = 46ul && p.source.arity = 1ul && p.source.sort_tag = 0ul &&
     p.source.parameters = 1ul && bv p.left && U.lte p.left.width 2147483647ul && U.lt p.source.high p.left.width then
    if p.left.op = 47ul && U.lt p.source.high p.left.arity then emit 120ul p.left.id 0ul op p.source.high 0ul 0ul I.zero
    else if slice p.left && parameter_sum_fits p.source.high p.left.low && bv p.factor &&
            U.lte p.factor.width 2147483647ul && p.left.arg0 = p.factor.id &&
            U.lt (U.add p.source.high p.left.low) p.factor.width then
      emit 121ul p.factor.id 0ul 46ul (U.add p.source.high p.left.low) 0ul 0ul I.zero
    else if unary p.left 9ul && bv p.factor && p.left.arg0 = p.factor.id then recipe 122ul p
    else if p.left.op = 17ul && U.gte p.left.arity 2ul then recipe 123ul p
    else if p.left.op = 52ul && p.left.arity = 3ul then recipe 124ul p
    else if (p.left.op = 14ul || p.left.op = 15ul || p.left.op = 16ul) && U.gte p.left.arity 2ul then recipe 125ul p
    else failed ()
  else if application p && op = 47ul && bv p.source && p.source.parameters = 0ul then recipe 126ul p
  else if application p && (op = 55ul || op = 56ul || op = 57ul) && bv p.source && p.source.width = 1ul &&
          p.source.parameters = 0ul && bv p.left &&
          ((op = 55ul && p.source.arity = 2ul && same p.left p.right) ||
           (op <> 55ul && p.source.arity = 1ul)) then recipe 129ul p
  else if application p && (op = 74ul || op = 75ul) && p.source.sort_tag = 0ul && p.source.arity = 3ul &&
          p.source.parameters = 0ul && p.left.sort_tag = 0ul && p.right.sort_tag = 0ul && p.third.sort_tag = 0ul then
    let r = recipe (if op = 74ul then 144ul else 145ul) p in { r with third = p.third.id }
  else failed ()

let conversions (p:request) : produced =
  let op = p.source.op in
  if application p && op = 48ul && p.source.arity = 1ul && p.source.parameters = 1ul &&
     bv p.source && p.left.sort_tag = 1ul then
    if (unary p.left 49ul || unary p.left 50ul) && bv p.factor && p.left.arg0 = p.factor.id &&
       U.lte p.factor.width 2147483647ul && U.lte p.source.width 2147483647ul then
      if U.gte p.factor.width p.source.width then extraction p.factor.id (U.sub p.source.width 1ul) 0ul
      else extension (if p.left.op = 50ul then 19ul else 18ul) p.factor.id (U.sub p.source.width p.factor.width)
    else if p.left.parameters = 0ul && U.gt p.left.arity 0ul &&
            (p.left.op = 2ul || p.left.op = 3ul || p.left.op = 80ul || p.left.op = 81ul) then recipe 130ul p
    else failed ()
  else if application p && (op = 49ul || op = 50ul) && p.source.arity = 1ul && p.source.sort_tag = 1ul &&
          p.source.parameters = 0ul && bv p.left then
    if op = 50ul && U.lte p.left.width 2147483647ul then recipe 131ul p
    else if op = 49ul && p.left.op = 17ul && U.gte p.left.arity 2ul then recipe 132ul p
    else failed ()
  else failed ()

let division (p:request) : produced =
  let op = p.source.op in
  if binary_bv p && U.gte op 36ul && U.lte op 45ul then
    let regular = U.lte op 40ul in
    let unsigned = op = 36ul || op = 37ul || op = 41ul || op = 42ul in
    let quotient = op = 36ul || op = 38ul || op = 41ul || op = 43ul in
    if z p.right then
      if regular && not p.hi_div0 then recipe 134ul p
      else if not quotient then selected p.left.id
      else if unsigned then constant p.source.width (I.int_to_t (-1))
      else if U.lte p.source.width 2147483647ul then recipe 137ul p else failed ()
    else if one p.right && (unsigned || U.gt p.source.width 1ul) then
      if quotient then selected p.left.id else constant p.source.width I.zero
    else if not unsigned && ones p.right then
      if quotient then unary_plan 10ul p.left.id else constant p.source.width I.zero
    else if unsigned && flag p.right 32ul && U.gt p.right.power 0ul && U.lt p.right.power p.source.width &&
            (not quotient || U.lte p.source.width 2147483647ul) then
      let r = recipe (if quotient then 115ul else 135ul) p in { r with high = p.right.power }
    else if regular then
      if p.hi_div0 || (p.right.op = 76ul && not (z p.right)) then
        binary_plan (U.add op 5ul) p.left.id p.right.id
      else recipe 133ul p
    else failed ()
  else failed ()

let overflow (p:request) : produced =
  let op = p.source.op in
  if application p && p.source.sort_tag = 0ul && p.source.parameters = 0ul && bv p.left &&
     ((op = 58ul && p.source.arity = 1ul) ||
      (U.gte op 59ul && U.lte op 68ul && p.source.arity = 2ul && same p.left p.right)) then
    if op = 58ul then recipe 138ul p
    else if op = 59ul then recipe 139ul p
    else if op = 60ul then recipe 140ul p
    else if op = 61ul then binary_plan 28ul p.left.id p.right.id
    else if op = 62ul || op = 63ul then
      if U.lte p.left.width 2147483647ul then recipe 142ul p else failed ()
    else if U.lte p.left.width 1073741823ul then recipe 143ul p
    else failed ()
  else failed ()

let candidate (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/
           (r.rule = 4ul /\ r.kind = 1ul /\ check (realize p r) = 4ul) \/
           (U.gte r.rule 101ul /\ U.lte r.rule 248ul /\ U.gt r.kind 0ul /\ U.lte r.kind 148ul)} =
  if classify p = 4ul then
    let r = existing 4ul p.left.id in
    lemma_realize_classify p r;
    r
  else
    let a = arithmetic p in
    if a.kind <> 0ul then a else
    let b = bitwise p in
    if b.kind <> 0ul then b else
    let s = structural p in
    if s.kind <> 0ul then s else
    let c = comparisons p in
    if c.kind <> 0ul then c else
    let h = shifts p in
    if h.kind <> 0ul then h else
    let t = predicates p in
    if t.kind <> 0ul then t else
    let v = conversions p in
    if v.kind <> 0ul then v else
    let d = division p in
    if d.kind <> 0ul then d else overflow p

#push-options "--fuel 0 --ifuel 0 --z3rlimit 200"
let reduce (p:request)
  : r:plan{(r.rule = 0ul /\ r.kind = 0ul) \/
           (r.rule = 4ul /\ r.kind = 1ul /\ check (realize p r) = 4ul) \/
           C.valid p r} =
  let r = candidate p in
  if r.kind = 0ul then failed ()
  else if r.rule = 4ul then (
    assert_norm (not (U.gte 4ul 101ul));
    assert (r.kind = 1ul /\ check (realize p r) = 4ul);
    r)
  else if C.checked p r then (C.checked_sound p r; r)
  else failed ()
#pop-options
