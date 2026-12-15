module Z3.FloatingPoint.Encoding

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

module V = Z3.FloatingPoint.Value
type rational = int & pos

let format (e p:int) : bool = 2 <= e && e <= 8 && 2 <= p && p <= 64

let decode (e p:int) (bits:int) : option V.value =
  if not (format e p) || bits < 0 || bits >= pow2 (e + p) then None
  else
    let unit = pow2 (p - 1) in
    let magnitude = bits % pow2 (e + p - 1) in
    let negative = bits >= pow2 (e + p - 1) in
    let exponent = magnitude / unit in
    let fraction = magnitude % unit in
    if exponent = pow2 e - 1 then
      Some (if fraction = 0 then V.Infinity negative else V.NaN)
    else if magnitude = 0 then Some (V.Zero negative)
    else Some (V.Finite negative magnitude (exponent <> 0))

let encode (e p:int) (v:V.value) : option int =
  if not (format e p) then None
  else
    let sign = if V.sign v then pow2 (e + p - 1) else 0 in
    match v with
    | V.NaN -> None
    | V.Zero _ -> Some sign
    | V.Infinity _ -> Some (sign + (pow2 e - 1) * pow2 (p - 1))
    | V.Finite _ rank normal ->
      if rank < (pow2 e - 1) * pow2 (p - 1) &&
         normal = (rank >= pow2 (p - 1))
      then Some (sign + rank) else None

let rec reduce_twos (fuel:nat) (n:int) (d:pos)
  : Tot rational (decreases fuel) =
  if fuel = 0 || d = 1 || n % 2 <> 0 || d % 2 <> 0 then (n, d)
  else if d / 2 > 0 then reduce_twos (fuel - 1) (n / 2) (d / 2)
  else (n, d)

let ratio (e p:int) (v:V.value) : option rational =
  if not (format e p) then None
  else match v with
  | V.Zero _ -> Some (0, 1)
  | V.Finite negative rank normal ->
    if None? (encode e p v) then None
    else
      let unit = pow2 (p - 1) in
      let exponent = rank / unit in
      let significand = rank % unit + (if normal then unit else 0) in
      let bias = pow2 (e - 1) - 1 in
      let shift = (if exponent = 0 then 1 - bias else exponent - bias) - (p - 1) in
      let n = if negative then -significand else significand in
      if shift >= 0 then Some (n * pow2 shift, 1)
      else Some (reduce_twos 512 n (pow2 (-shift)))
  | _ -> None

let candidate (e p:int) (q:rational) (exponent:nat) : option V.value =
  if not (format e p) || exponent >= pow2 e - 1 then None
  else
    let n, d = q in
    let absolute = if n < 0 then -n else n in
    let unit = pow2 (p - 1) in
    let bias = pow2 (e - 1) - 1 in
    let shift = (if exponent = 0 then 1 - bias else exponent - bias) - (p - 1) in
    let scaled, divisor =
      if shift >= 0 then (absolute, d * pow2 shift)
      else (absolute * pow2 (-shift), d) in
    let significand = scaled / divisor in
    if (if exponent = 0 then 0 < significand && significand < unit
        else unit <= significand && significand < 2 * unit) then
      let rank = exponent * unit + significand - (if exponent = 0 then 0 else unit) in
      if rank > 0 then
        let value = V.Finite (n < 0) rank (exponent <> 0) in
        if ratio e p value = Some q then Some value else None
      else None
    else None

let rec exact_search (fuel:nat) (e p:int) (q:rational) (exponent:nat)
  : Tot (option V.value) (decreases fuel) =
  if fuel = 0 then None
  else match candidate e p q exponent with
  | Some value -> Some value
  | None -> exact_search (fuel - 1) e p q (exponent + 1)

(* Non-exact rounding deliberately has no implementation in this model. *)
let exact (e p:int) (q:rational) : option V.value =
  if not (format e p) then None
  else if q = (0, 1) then Some (V.Zero false)
  else exact_search (pow2 e - 1) e p q 0

let minimum (op:nat) (x y:V.value) : option V.value =
  if op <> 919 && op <> 920 then None
  else if V.is_nan x then Some y
  else if V.is_nan y then Some x
  else if V.is_zero x && V.is_zero y && V.sign x <> V.sign y then None
  else if op = 919 then Some (if V.less y x then y else x)
  else Some (if V.less x y then y else x)

val lemma_candidate (e p:int) (q:rational) (exponent:nat)
  : Lemma (match candidate e p q exponent with
           | Some value -> ratio e p value == Some q
           | None -> True)
val lemma_exact (e p:int) (q:rational)
  : Lemma (match exact e p q with
           | Some value -> ratio e p value == Some q
           | None -> True)
