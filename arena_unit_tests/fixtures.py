"""Concrete (source, expected) fixtures, indexed by the report's rule rows.

Expected terms are normalized separately, allowing the documented multi-step
routes. Construction witnesses retain raw inputs that native ASTs already lower;
ordinary positive rewrite fixtures must change their source and return a proof.
"""

BOOL = """
(declare-const p Bool)(declare-const q Bool)(declare-const c Bool)
(declare-const x Int)(declare-const y Int)(declare-const z Int)
"""
ARITH = BOOL + """
(declare-const u Int)(declare-const v Int)(declare-const w Int)(declare-const e Int)
(declare-const r Real)(declare-const s Real)(declare-const t Real)
"""
BV = BOOL + """
(declare-const a (_ BitVec 8))(declare-const b (_ BitVec 8))
(declare-const d (_ BitVec 8))(declare-const h (_ BitVec 4))
(declare-const l (_ BitVec 4))(declare-const k (_ BitVec 4))
"""

CASES = {}
UNSUPPORTED = {}


def case(row, source, expected, *, prelude=BOOL, options="", engine=None, exact=False):
    assert row not in CASES and row not in UNSUPPORTED, row
    CASES[row] = dict(source=source, expected=expected, prelude=prelude,
                      options=options, engine=engine, exact=exact)


def block(first, data, *, prelude=BOOL, options=""):
    for offset, line in enumerate(data.strip().splitlines()):
        source, expected = line.strip().split(" => ")
        case(first + offset, source, expected, prelude=prelude, options=options)


block(1, """
(not (not p)) => p
(not true) => false
(not false) => true
(and p true) => p
(and p false) => false
(and p p) => p
(or p false) => p
(or p true) => true
(or p p) => p
(and p true q p) => (and p q)
(or p false q (not p)) => true
(and p) => p
(and p (and q c)) => (and p q c)
(or q p c) => (or p q c)
(and p q) => (not (or (not p) (not q)))
(and (not p) (not q)) => (not (or p q))
(and p (or p q)) => p
(and (and p q) (not (and p q))) => false
(or p (= p q)) => (or p (not q))
(xor p p) => false
(xor p false) => p
(xor p true) => (not p)
(xor p q) => (not (= p q))
(xor p) => p
(xor p q c) => (xor p (xor q c))
(=> p p) => true
(=> false p) => true
(=> p true) => true
(=> true p) => p
(=> p q) => (or (not p) q)
(ite true p q) => p
(ite false p q) => q
(ite c p p) => p
(ite true x y) => x
(ite c x x) => x
(ite (not c) x y) => (ite c y x)
(ite c (ite c x y) z) => (ite c x z)
(ite p x (ite q x y)) => (ite (or p q) x y)
(ite p (ite q x y) x) => (ite (and p (not q)) y x)
(ite c (ite p x y) (ite q x y)) => (ite (or (and c p) (and (not c) q)) x y)
(ite c true false) => c
(ite c true p) => (or c p)
(ite c c p) => (or c p)
(ite c p (not p)) => (= c p)
(ite c p q) => (or (and c p) (and (not c) q))
(ite (not p) (ite q x y) y) => (ite (or p (not q)) y x)
(= x x) => true
(= p false) => (not p)
(= (not p) (not q)) => (= p q)
(= (not p) q) => (not (= p q))
(= (= p q) (= (not p) q)) => false
(= q p) => (= p q)
(= 2 3) => false
""")
case(54, "(= A B)", "false", prelude="(declare-sort U 0)(declare-const A U)(declare-const B U)")
block(55, """
(= (ite c 1 2) 1) => c
(= (ite c 1 x) 2) => (and (not c) (= x 2))
(= (ite c 1 (ite p 2 3)) 4) => false
(= (ite c 1 2) (ite p 1 3)) => (and (or c p) (or p (not c)) (or c (not p)))
(distinct x y x) => false
(distinct p q c) => false
(distinct x y) => (not (= x y))
(distinct 1 2 3) => true
""")
case(63, "(distinct A B)", "true", prelude="(declare-sort U 0)(declare-const A U)(declare-const B U)")
case(64, "(distinct x y z)", "(and (not (= x y)) (not (= x z)) (not (= y z)))", options="blast_distinct:true")
for row in (14,):
    # The row tests reordering an otherwise unchanged disjunction, which arena2 skips by
    # default since N8.7 (arena2_sort_changed_only).
    CASES[row]["options"] = "sort_disjunctions:true arena2_sort_changed_only:false"
for row in (15, 16):
    CASES[row]["options"] = "elim_and:true"
CASES[19]["options"] = "local_ctx:true"
CASES[45]["options"] = "elim_ite:true"
CASES[52]["options"] = "sort_eq:true"
for row in (54, 63):
    CASES[row]["options"] = "fixture_model_values:true"

for first, integer in ((65, True), (66, False)):
    variable = "x" if integer else "r"
    zero = "0" if integer else "0.0"
    one = "1" if integer else "1.0"
    for delta, source, expected in (
        (0, f"(+ {variable} {zero})", variable),
        (2, f"(* {variable} {zero})", zero),
        (4, f"(* {variable} {one})", variable),
        (6, f"(- {variable} {zero})", variable),
        (9, f"(- (- {variable}))", variable),
    ):
        case(first + delta, source, expected, prelude=ARITH)
case(73, "(- 0)", "0", prelude=ARITH)
case(76, "(- x x)", "0", prelude=ARITH)
case(77, "(+ x (- x))", "0", prelude=ARITH)
block(78, """
(+ 7 9) => 16
(+ 7.0 9.0) => 16.0
(- 7 9) => (- 2)
(- 7.0 9.0) => (- 2.0)
(* 7 9) => 63
(* 7.0 9.0) => 63.0
(- 7) => (- 7)
(* 2 (+ x y)) => (+ (* 2 x) (* 2 y))
(* 2.0 (+ r s)) => (+ (* 2.0 r) (* 2.0 s))
(< (* 2 x) 5) => (<= x 2)
(+ (/ 1.0 2.0) (/ 1.0 3.0) (/ 1.0 6.0)) => 1.0
(* (/ 1.0 2.0) (/ 2.0 3.0) (/ 3.0 4.0)) => (/ 1.0 4.0)
(- (/ 1.0 2.0) (/ 1.0 3.0)) => (/ 1.0 6.0)
(- (/ 1.0 2.0)) => (/ (- 1.0) 2.0)
(+ 2147483647 1) => 2147483648
(+ 0 x 0 y 0) => (+ x y)
(* 1 x 1 y 1) => (* x y)
(+ x (+ y z)) => (+ x y z)
(* x (* y z)) => (* x y z)
(* 2 (* 3 x)) => (* 6 x)
(+ (* 2 x) (* 3 x) (* (- 1) y) y) => (* 5 x)
(- x y z) => (+ x (* (- 1) y) (* (- 1) z))
(- x) => (* (- 1) x)
(* y x) => (* x y)
(+ 1 x) => (+ x 1)
(+ z x y) => (+ x y z)
(* (/ 1.0 2.0) (+ r s)) => (+ (* (/ 1.0 2.0) r) (* (/ 1.0 2.0) s))
(* x (+ u v)) => (+ (* x u) (* x v))
(* r (+ s t)) => (+ (* r s) (* r t))
(* (+ x y) (+ u v)) => (+ (* x u) (* x v) (* y u) (* y v))
(+ (* x u) (* x v)) => (* x (+ u v))
(+ (* r s) (* r t)) => (* r (+ s t))
(+ (* x u w) (* x v w) (* x y w)) => (* x w (+ u v y))
(+ (* x u) (* x v) w) => (+ (* x (+ u v)) w)
(* r r r) => (^ r 3.0)
(* (^ r 2.0) (^ r 3.0)) => (^ r 5.0)
(* (^ x e) (^ y e)) => (^ (* x y) e)
(* (^ 2 x) (^ 2 y)) => (ite (or (< x 0) (< y 0)) 0 (^ 2 (+ x y)))
(+ (ite c (+ x y) (+ x z)) w) => (+ (ite c y z) x w)
(+ (ite c (+ r s) (+ r t)) 1.0) => (+ 1.0 (ite c s t) r)
(+ (^ 2.0 (/ 1.0 2.0)) 1.0) => (+ 1.0 (^ 2.0 (/ 1.0 2.0)))
(* (^ 2.0 (/ 1.0 2.0)) (^ 2.0 (/ 1.0 2.0))) => 2.0
""", prelude=ARITH)
for row in (105, 106, 107):
    CASES[row]["options"] = "som:true"
for row in (108, 109, 110, 111):
    CASES[row]["options"] = "hoist_mul:true som:false"
for row in (112, 113):
    CASES[row]["options"] = "mul_to_power:true expand_power:false"
for row in (116, 117):
    CASES[row]["options"] = "hoist_ite:true"
for row in (102, 103):
    CASES[row]["options"] = "sort_sums:true"

block(120, """
(< (/ 1.0 2.0) (/ 2.0 3.0)) => true
(<= (+ (* 2 x) y) (+ (* 2 x) 3)) => (<= y 3)
(<= (+ x 1) (+ x 2)) => true
(<= (+ x 1) (+ y 2)) => (<= (+ x (* (- 1) y)) 1)
(<= (* (- 2) x) 5) => (>= x (- 2))
(<= (* 3 x) 8) => (<= x 2)
(< (* (- 2) x) 5) => (>= x (- 2))
(= (* 2 x) 5) => false
(<= (+ (* 4 x) (* 6 y)) 7) => (<= (+ (* 2 x) (* 3 y)) 3)
(= (+ (* 4 x) (* 6 y)) 7) => false
(= x y) => (and (<= x y) (>= x y))
(< (+ r 0.0) 1.0) => (< r 1.0)
(< x y) => (not (<= y x))
(< (mod x 5) 5) => true
(>= (* x x) 0) => true
(>= (^ 2.0 r) 0.0) => true
(>= (* x (+ x 1)) 0) => true
(<= (str.len text) (- 1)) => false
(>= (* x x y y) 0) => true
(< (+ (* x x) (* y y)) (- 1)) => false
(>= (+ (* x x) (* y y)) (- 1)) => true
(> (+ (* r r) (* s s)) (- 1.0)) => true
(= (+ (* x x) (* y y)) (- 1)) => false
(<= (+ (* x x) (* y y)) 0) => (and (= x 0) (= y 0))
(= (+ (* x x) (* y y)) 0) => (and (= x 0) (= y 0))
(= (* x y) 0) => (or (= x 0) (= y 0))
(= (^ x 5) 0) => (= x 0)
(>= (^ x 11) 0) => (>= x 0)
(>= (* (^ x 11) y) 0) => (>= (* x y) 0)
(= (+ (* x y) (* x z)) 0) => (or (= x 0) (= (+ y z) 0))
(<= (+ (* x y) (* x z)) 0) => (or (= x 0) (= (+ y z) 0) (not (= (>= x 0) (>= (+ y z) 0))))
(<= (to_real x) (to_real y)) => (<= x y)
(= (ite c 1.0 r) 2.0) => (and (not c) (= r 2.0))
(= (ite c 1 x) 2) => (and (not c) (= x 2))
(= (ite c 1 (ite p 2 x)) 3) => (and (not c) (not p) (= x 3))
(= (ite c x y) 3) => (ite c (= x 3) (= y 3))
(<= (to_int r) 2) => (< r 3.0)
(= (to_int r) 2) => (and (<= 2.0 r) (< r 3.0))
(<= (* (- 1) x) 3) => (>= x (- 3))
(= (mod (* 3 x) 5) 1) => (= (mod x 5) 2)
(= (mod (* 3 x) (- 5)) 1) => (= (mod x (- 5)) 2)
(= (mod (+ (* 3 x) (* 3 y)) 5) 1) => (= (mod (+ x y) 5) 2)
(< (^ 2.0 (/ 1.0 2.0)) 2.0) => true
(/ 3.0 2.0) => 1.5
(div (- 7) 3) => (- 3)
(mod (- 7) 3) => 2
(rem (- 7) (- 3)) => (- 2)
(/ r 2.0) => (* 0.5 r)
(div x (- 1)) => (- x)
(mod x (- 1)) => 0
(rem x 1) => 0
(rem (+ x y) (- 1)) => 0
(div x x) => (ite (= x 0) (div 0 0) 1)
(mod x x) => (ite (= x 0) (mod 0 0) 0)
(mod (mod x 5) 5) => (mod x 5)
(mod (mod x y) y) => (ite (= y 0) (mod (mod x 0) 0) (mod x y))
(div (+ x 7) 3) => (+ 2 (div (+ x 1) 3))
(div (+ (* 6 x) y) 3) => (+ (* 2 x) (div y 3))
(div (+ (* 6 x) y) (- 3)) => (+ (* (- 2) x) (div y (- 3)))
(div (* 6 x) 9) => (div (* 2 x) 3)
(div (+ (* 6 x) 12) 9) => (div (+ (* 2 x) 4) 3)
(div (* x y) x) => (ite (= x 0) (div (* x y) 0) y)
(mod (+ (* 7 x) 8) 5) => (mod (+ (* 2 x) 3) 5)
(mod (+ (* 7 x) 8) (- 5)) => (mod (+ (* 2 x) 3) (- 5))
(mod (+ (mod x 5) y) 5) => (mod (+ x y) 5)
(mod (+ (mod x (- 5)) y) (- 5)) => (mod (+ x y) (- 5))
(mod (+ x y (* 3 y)) y) => (mod x y)
(mod (* 2 x) 6) => (* 2 (mod x 3))
(mod x (* (- 1) y)) => (mod x y)
(mod x (ite c 3 5)) => (ite c (mod x 3) (mod x 5))
(rem x (- 3)) => (- (mod x (- 3)))
(rem (+ x y) 3) => (mod (+ x y) 3)
(rem x y) => (ite (>= y 0) (mod x y) (- (mod x y)))
(rem x 0) => (mod x 0)
(arena_divisible3 x) => (= (mod x 3) 0)
(div x) => x
(div x 2 3) => (div (div x 2) 3)
(/ (^ 2.0 (/ 1.0 2.0)) 2.0) => (* 0.5 (^ 2.0 (/ 1.0 2.0)))
(/ 2.0 (^ 2.0 (/ 1.0 2.0))) => (^ 2.0 (/ 1.0 2.0))
(/ (^ 8.0 (/ 1.0 2.0)) (^ 2.0 (/ 1.0 2.0))) => 2.0
(to_real 3) => 3.0
(to_real r) => r
(to_real (+ x y)) => (+ (to_real x) (to_real y))
(to_real (* x y)) => (* (to_real x) (to_real y))
(to_int x) => x
(to_int (- 3.5)) => (- 4)
(to_int (to_real x)) => x
(to_int (* (to_real x) (to_real y))) => (* x y)
(to_int (+ (to_real x) r)) => (+ x (to_int r))
(to_int (- (to_real x) (to_real y))) => (- x y)
(is_int 1.5) => false
(is_int (to_real x)) => true
(is_int (* (- (to_real x)) (to_real y))) => true
(is_int r) => (= (to_real (to_int r)) r)
(abs x) => (ite (>= x 0) x (- x))
(abs (- 7)) => 7
(^ 1 e) => 1
(^ 2 5) => 32
(^ 2 (- 3)) => 0
(^ 0 e) => (ite (= e 0) 1 0)
(^ (- 1) e) => (ite (= (mod e 2) 0) 1 (- 1))
(^ (^ x (- 2)) (- 3)) => (^ x (- 6))
(^ x 3) => (* x x x)
(^ x 4) => (* x x x x)
(^ x 4) => (* x x x x)
(^ r 1.0) => r
(^ 0.0 r) => (ite (= r 0.0) 1.0 0.0)
(^ 2.0 (- 3.0)) => (/ 1.0 8.0)
(^ 2.0 (- 1.0)) => 0.5
(^ (- 2.0) (/ 1.0 2.0)) => 0.0
(^ (- (^ 2.0 (/ 1.0 2.0))) (/ 1.0 2.0)) => 0.0
(^ r (- 2.0)) => (ite (= r 0.0) 0.0 (^ (/ 1.0 r) 2.0))
(^ (^ r 2.0) 3.0) => (^ r 6.0)
(^ (^ r 2.0) (- 3.0)) => (^ r (- 6.0))
(^ r 3.0) => (* r r r)
(^ (+ r s) 3.0) => (* (+ r s) (+ r s) (+ r s))
(^ r (/ 3.0 2.0)) => (^ (^ r (/ 1.0 2.0)) 3.0)
(^ 4.0 (/ 1.0 2.0)) => 2.0
(^ 2.0 (/ 1.0 2.0)) => (root-obj (+ (^ x 2) (- 2)) 2)
(^ (root-obj (+ (^ x 2) (- 2)) 2) 2.0) => 2.0
""", prelude=ARITH)
CASES[137]["prelude"] += "(declare-const text String)"
for row in (123, 158):
    CASES[row]["options"] = "arith_lhs:true"
CASES[128]["options"] = "gcd_rounding:true"
CASES[129]["options"] = "gcd_rounding:true"
CASES[130]["options"] = "eq2ineq:true"
for row in (151,):
    CASES[row]["options"] = "elim_to_real:true"
for row in (155,):
    CASES[row]["options"] = "pull_cheap_ite:true"
for row in (192, 193):
    CASES[row]["options"] = "elim_rem:true"
for row in (202, 203):
    CASES[row]["options"] = "push_to_real:true"
for row in (222, 234):
    CASES[row]["options"] = "expand_power:true"
CASES[223]["options"] = "mul_to_power:false"
CASES[224]["options"] = "mul_to_power:true"
CASES[228]["options"] = "max_degree:0"
CASES[235]["options"] = "som:true"
CASES[195]["engine"] = "legacy-arith-local"
# Arena sign factoring is opt-in; preserve this fixture's legacy proof and options.
CASES[150]["engine"] = "legacy"
CASES[224]["engine"] = "legacy-arith-local"
CASES[224]["exact"] = True
CASES[115].update(engine="legacy-arith-local", exact=True,
                  expected="(ite (and (not (or (= 2 1) (= 2 -1))) (or (< x 0) (< y 0))) 0 (^ 2 (+ x y)))")
CASES[155].update(engine="legacy-local", exact=True)
CASES[196].update(engine="arena-construction", exact=True)

block(240, """
(sin 0.0) => 0.0
(asin 0.0) => 0.0
(acos 0.0) => (* 0.5 pi)
(sin (asin 0.5)) => 0.5
(cos (acos 0.5)) => 0.5
(sin (acos 0.0)) => 1.0
(tan (atan r)) => r
(sin (* 0.5 pi)) => 1.0
(tan (* 2.0 pi)) => 0.0
(sin (* (/ 1.0 6.0) pi)) => 0.5
(tan (* 0.25 pi)) => 1.0
(sin (+ r (* 2.0 pi))) => (sin r)
(sin (+ r (* 0.5 pi))) => (cos r)
(tan (+ r pi)) => (tan r)
(tan r) => (/ (sin r) (cos r))
(cos (* pi 2.0)) => 1.0
(asin 1.0) => (* 0.5 pi)
(acos (- 1.0)) => pi
(atan 1.0) => (* 0.25 pi)
(asin (* (- 1.0) r)) => (* (- 1.0) (asin r))
(atan (* (- 1.0) r)) => (* (- 1.0) (atan r))
(sinh (asinh r)) => r
(cosh (acosh 2.0)) => 2.0
(tanh (atanh 0.5)) => 0.5
(sinh (* (- 1.0) r)) => (* (- 1.0) (sinh r))
(cosh (* (- 1.0) r)) => (cosh r)
(cosh 0.0) => 1.0
(acosh 1.0) => 0.0
(exp 0.0) => 1.0
(log 1.0) => 0.0
(log (exp r)) => r
(arena_band8 259 5) => 1
(arena_band8 x 0) => 0
(arena_band8 x 15) => (mod x 16)
(arena_shl8 3 2) => 12
(arena_shl8 x 2) => (mod (* 4 x) 256)
(arena_shl8 0 x) => 0
(arena_lshr8 16 2) => 4
(arena_lshr8 x 0) => (mod x 256)
(arena_ashr8 240 2) => 252
""", prelude=ARITH)
CASES[254]["options"] = "expand_tan:true"
CASES[275].update(expected="(mod (* x 4) 256)", exact=True)
CASES[278]["exact"] = True
COMPLEX = ARITH + "(declare-const C Complex)(declare-const D Complex)"
block(280, """
(+ (complex.make r s) (complex.make t 1.0)) => (complex.make (+ r t) (+ s 1.0))
(- (complex.make r s)) => (complex.make (- r) (- s))
(* (complex.make r s) (complex.make t 1.0)) => (complex.make (- (* r t) s) (+ r (* s t)))
(/ (complex.make r s) (complex.make t 1.0)) => (complex.make (/ (+ (* r t) s) (+ (* t t) 1.0)) (/ (- (* s t) r) (+ (* t t) 1.0)))
(= (complex.make r s) (complex.make t 1.0)) => (and (= r t) (= s 1.0))
(complex.real (complex.make r s)) => r
(complex.real (ite c C D)) => (ite c (complex.real C) (complex.real D))
""", prelude=COMPLEX)
