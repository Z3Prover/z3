# Arithmetic rewriter rule inventory

Sections 1-7 compare the historical working-tree snapshot inspected on 2026-12-06.
Section 8 tracks the subsequent implementation and benchmark campaign; historical
line ranges and source fingerprints below refer to the original snapshot.

**Summary:** the arena implementation covers rational polynomial normalization and a useful subset of arithmetic predicates, division, conversions, powers and transcendental identities. It is not a rule-complete replacement for the established AST rewriter. The legacy implementation has substantial additional rules; the arena also has several additional cases and different normalization policies. Sharing an operator dispatch case does not imply sharing all its rules.

## Subsequent native/certified expansion

`sum` now factors common factor multisets from a pair of summands when no
factor is common to the entire sum, preserving the remaining summands. This
is gated by `hoist_mul` and disabled under `som`, like whole-sum factoring.
Zero-bound inequalities on positive integral powers above two now reduce to
the base for odd exponents and to its square for even exponents. Native tests
cover repeated shared factors, an unfactored residual constant, disabled
hoisting, and both exponent parities.

`glue/arena/arith/Z3.Arena.Arith.Rewriter.fst` additionally supplies generated, semantically proved
cancellation, bounded literal arithmetic, and scalar-distribution recipes.
`theories/arith/Z3.Arith.RewriteDispatch.fst` checks arithmetic proof leaves independently,
including native-fallback polynomial factoring and integer GCD impossibility,
and descends through bounded matching application contexts. Its Pulse tests
include wrong constants, a wrong distribution factor, and an off-by-one
integer bound. See [ArenaCertified.md](ArenaCertified.md) for executable
certification versus proof-certificate coverage and the remaining boundaries.

After the master merge, the focused checker uses sort-indexed integer
semantics and is integrated into `Z3.Proof.Checker` for closed expressions.
Its eight positive/three negative Pulse fixtures still pass. The retired
wrapper's broader Real/product-sign acceptance is not asserted for this port;
master's typed Real checker routes are separate. Generated producer coverage
and the native inventory are unchanged by this checker migration.

## Scope and source references

The inventory includes rules in the two requested modules and the polynomial rules inherited by the legacy module. It distinguishes direct rewrite implementation from equivalent results obtained after revisiting generated expressions. It does not count traversal, undo, proof journaling or plugins as arithmetic rules. Boolean simplification in another module is not attributed to either arithmetic module.

Reference abbreviations used throughout:

| Reference | Source |
|---|---|
| A | `src\ast\arena\arith_rewriter.cpp` |
| AH | `src\ast\arena\arith_rewriter.h` |
| L | `src\ast\rewriter\arith_rewriter.cpp` |
| LH | `src\ast\rewriter\arith_rewriter.h` |
| P | `src\ast\rewriter\poly_rewriter_def.h` |
| PH | `src\ast\rewriter\poly_rewriter.h` |
| AP | `src\params\arith_rewriter_params.hpp` |
| PP | `src\params\poly_rewriter_params.hpp` |
| B | `src\ast\arena\rewrite_builder.cpp` |
| D | `src\ast\arith_decl_plugin.cpp` |
| T | `src\ast\rewriter\th_rewriter.cpp` |
| R | `src\ast\arena\rewrite_arena.cpp` |

For example, `A:263-340` denotes that inclusive line range in the arena implementation. These are working-tree citations, not default-branch claims.

Snapshot fingerprints (SHA-256):

| Source | SHA-256 |
|---|---|
| A | `AABE2159D88E10C57A1FE6EF10375CE93E2DB21B02FFCFBA362ECFCA5B7AEF1D` |
| L | `7CDEF99B81B8D68D68E4B6A6B6216BEB4101B7E6F20CAF9BD7A92D8ECD7827BF` |
| P | `7C1C043B26335C5198904F3EBFD20249FB14B6C344436E9FCA0F4E8160C77347` |

**Reading the tables:** "both" means that both contain the stated rule or a corresponding multi-step implementation, not that their full guard sets or output normal forms match. "Only" means absent from the other arithmetic implementation, not impossible for some other Z3 component to derive. The formulas are schematic; coefficients are rational and integer-specific cases are identified explicitly. This is a source inventory, not a semantic certification of every branch.

## 1. Operator-level coverage

This table accounts for the arithmetic operator kinds, including those that are merely preserved. Equality has basic family ID and enters through a separate arithmetic equality hook.

| Operator/domain | Arena | Legacy | Detail/evidence |
|---|---|---|---|
| `OP_ADD`, `OP_MUL`, `OP_SUB`, `OP_UMINUS`, Int/Real | Implemented | Implemented | Shared polynomial core; different flattening, distribution and ordering policies. A:10-201,438-447; L:1195-1329; P:150-430,530-709. |
| `OP_LE`, `OP_GE`, Int/Real | Implemented subset | Implemented, more rules | Arena normalizes a difference; legacy also analyzes bounds, signs, powers, ITEs and conversions. A:203-261; L:247-969. |
| `OP_LT`, `OP_GT`, Int/Real | Direct comparison/rounding | Lowered to negated `<=` | Both handle strict predicates, but select different normal forms. A:203-261; L:924-935. |
| Basic-family `OP_EQ`, Int/Real operands | `reduce_eq` hook | `mk_eq_core` | Shared rational cases; substantial legacy-only predicate rules. AH:30; L:942-969. |
| `OP_DIV`, Real | Rational divisor cases | Same core plus algebraic evaluation | Symbolic real self-division is not a special rule in either module. A:263-340; L:1331-1450. |
| `OP_IDIV`, Int | Implemented subset; broader coefficient extraction | Implemented; factor cancellation | Neither active implementation merges arbitrary nested integer divisions. A:263-340; L:1462-1622. |
| `OP_MOD`, Int | Implemented subset | Implemented, more rules | Major differences in symbolic modulus handling and residue normalization. A:283-319; L:1624-1763. |
| `OP_REM`, Int | Implemented | Implemented with narrower numeral-divisor guards | Both use divisor-sign-dependent `mod`; see shared and arena-only rows. A:270-280,320-331; L:1787-1831. |
| `OP_IDIVIDES` | Lowered to `mod = 0` | Same | A:456-462; L:1453-1459. |
| `OP_TO_REAL` | Implemented | Implemented | Rational evaluation, Real identity and optional push through addition/multiplication. A:463-472; L:2285-2309. |
| `OP_TO_INT` | Numerals and `to_real` cancellation | More conversion/polynomial rules | A:473-477; L:2228-2283. |
| `OP_IS_INT` | Numerals and `to_real` | Also compound integrality and generic lowering | A:478-482; L:2311-2354. |
| `OP_ABS` | Numeral folding and ITE lowering | ITE lowering | Numeral results agree after legacy-generated predicates/branches simplify. A:483-490; L:2356-2364. |
| `OP_POWER`, Real | Implemented subset | Implemented, more rules | Arena lacks rational roots, symbolic negative-exponent lowering and several power combinations. A:342-380; L:2057-2226. |
| `OP_POWER`, Int (`**`) | Dispatch present, but no correct Int-specific result construction | Int-specific rules implemented | Arena helper chooses Real result sort; do not mark this as Int-power parity. A:342-380; L:1982-2056; D:220-222. |
| `OP_SIN`, `OP_COS`, `OP_TAN` | Basic constants/inverse identities | Same subset plus additional angles/periodicity | A:382-428; L:2461-2700. |
| `OP_ASIN`, `OP_ACOS`, `OP_ATAN` | A few numeral cases | More exact values and sign rules | A:385-398; L:2702-2843. |
| `OP_SINH`, `OP_COSH`, `OP_TANH` | Zero values; `sinh(asinh(x))` | Inverse/sign identities; no explicit zero-value rules | Overlap is not identical. A:385-404; L:2845-2892. |
| `OP_ASINH`, `OP_ACOSH`, `OP_ATANH` | Limited numeral cases | No dispatch | Arena-only operator coverage, not general simplification. A:385-398,493; L:59-102. |
| `OP_EXP`, `OP_LOG` | Limited identities | No dispatch | Arena-only `exp(0)`, `log(1)`, `log(exp(x))`. A:385-404,494; L:59-102. |
| `OP_ARITH_BAND`, `OP_ARITH_SHL`, `OP_ARITH_ASHR`, `OP_ARITH_LSHR` | No dispatch | Implemented | These are width-indexed arithmetic-family integer operations, not the separate BV rewriter's operations. A:430-496; L:97-100,1851-1979. |
| Complex-domain `+`, `-`, unary `-`, `*`, `/`, equality | Not implemented | Real/imaginary decomposition | A arithmetic normalization rejects non-Int/Real sorts; complex division is also not explicitly implemented. A:203-205,263-340,438-440; L:59-62,111-174,942-952. |
| `OP_REAL_PART`, `OP_IMAG_PART` | No dispatch | Constructor projection and ITE distribution | A:430-496; L:111-136. |
| `OP_COMPLEX` constructor itself | Preserved | Preserved | Legacy's complex dispatcher explicitly declines constructor rewriting. A:430-496; L:120-122. |
| `OP_NUM`, `OP_IRRATIONAL_ALGEBRAIC_NUM` as leaves | Preserved | Preserved | Rational leaves are consumed by other rules in both; algebraic leaves are evaluated with surrounding operations only in legacy. A:430-496; B:20-25; L:66-67,1144-1329. |
| `OP_PI`, `OP_E` as leaves | Preserved | Preserved | `pi` participates in trig patterns; neither module replaces the constants themselves. A:410-426; L:2368-2700. |
| `OP_DIV0`, `OP_IDIV0`, `OP_MOD0`, `OP_NEG_ROOT`, `OP_U_ASIN`, `OP_U_ACOS`, `OP_ATAN2` | No dispatch | No dispatch | Preserved, not missing rules counted as implemented. A:430-496; L:59-102. |

## 2. Rules implemented by both

### 2.1 Rational polynomial rules

| ID | Rule family / schematic example | Arena evidence | Legacy evidence and qualifications |
|---|---|---|---|
| B01 | Fold rational sums/products; remove additive zero and multiplicative one; annihilate multiplication by zero; collapse singleton results. | A:10-95,137-201 | P:50-58,81-148,209-298,530-668; PH:136-160. |
| B02 | Flatten nested sums/products and combine nested coefficients: `c*(d*x) -> (c*d)*x`. | A:16-43,164-179 | P:150-207,253-268,399-430; general flattening is controlled by `flat` in legacy. |
| B03 | Combine equal monomials and cancel coefficients: `a*t + b*t -> (a+b)*t`; `t + (-t) -> 0`. | A:48-63,68-95 | P:530-668; arena compares factor lists structurally, legacy identifies normalized power products. |
| B04 | Normalize subtraction and unary minus into signed polynomials: `x-y -> x+(-1)*y`. | A:16-27,441-446 | P:670-709; unary minus of a sum can require generated multiplication/addition revisiting in legacy. |
| B05 | Sort factors and optionally sort summands. | A:48,92-93,180 | P:314-354,494-528,530-668; the comparators and resulting order differ. |
| B06 | Distribute products containing sums under `som`, subject to `som_blowup`. | A:137-162 | P:357-396; different admission tests and parameter interactions, discussed below. |
| B07 | Factor shared nonnumeral factors from a sum under `hoist_mul`, when not using `som`. | A:97-134 | P:905-979; common-all-summands cases overlap, but legacy also factors subsets of summands. |
| B08 | Compress repeated multiplication into powers under `mul_to_power`, disabled by `expand_power`. | A:181-197 | P:81-133; legacy additionally recognizes existing positive integral powers. Integer result construction differs. |

### 2.2 Predicates

| ID | Rule family / schematic example | Arena evidence | Legacy evidence and qualifications |
|---|---|---|---|
| B09 | Evaluate rational comparisons/equalities and comparisons whose nonconstant terms cancel. | A:207-224 | L:763-814; P:711-888. |
| B10 | Cancel matching terms across predicate sides; collect constants. | A:211-224 | L:769-778; P:711-888. Legacy need not move all unrelated terms to the left. |
| B11 | Normalize a single nonzero coefficient against a numeral, reversing inequalities for a negative coefficient: `-2*x <= 5 -> x >= -5/2`. | A:225-236 | L:247-281. |
| B12 | Round integer bounds and reject a nonintegral equality bound: `2*x = 5 -> false`; `2*x <= 5 -> x <= 2`. | A:237-252 | L:266-278,817-843. Strict predicates use a different lowering strategy. |
| B13 | Divide integer predicate coefficients by a GCD, rounding bounds or detecting impossible equality, under `gcd_rounding`. | A:242-251 | L:176-244,817-843; legacy restricts this pass to at most one nonzero constant occurrence across the sides. |
| B14 | Expand equality into two inequalities under `eq2ineq`. | A:254-258 | L:954-960. Arena folds/normalizes first; legacy selects this expansion before its normal equality processing. |

### 2.3 Division and remainder

| ID | Rule family / schematic example | Arena evidence | Legacy evidence and qualifications |
|---|---|---|---|
| B15 | Evaluate rational real division and integer `div`, `mod`, `rem` with numeral operands and a nonzero divisor. `rem` sign follows the divisor. | A:267-273 | L:1393-1402,1466-1471,1631-1634,1791-1801. |
| B16 | Replace division by a nonzero rational constant by reciprocal multiplication. | A:275-279 | L:1403-1410. |
| B17 | Integer division by `1` or `-1`; modulo by `1` or `-1`. | A:280-287 | L:1472-1479,1636-1639. |
| B18 | Preserve division/modulo/remainder with numeral zero divisor rather than assign an arbitrary value. | A:267 | L:1396-1398,1480-1482,1624-1763,1787-1831; `elim_rem` can still lower a zero-divisor `rem` in legacy. |
| B19 | Guard integer self-division/self-modulo with the unspecified zero case: `div(x,x) -> ite(x=0,div(0,0),1)`. | A:332-339 | L:1483-1492,1641-1649. Arena uses structural equality of terms. |
| B20 | Modulo idempotence for a nonzero numeral modulus: `mod(mod(x,k),k) -> mod(x,k)`. | A:288-291 | L:1651-1657. Symbolic-modulus idempotence is legacy-only. |
| B21 | Remove divisible positive numeral offsets from integer division by a positive numeral: `div(x+7,3) -> 2+div(x+1,3)`. | A:292-319 | L:1493-1514. Arena generalizes extraction to monomial coefficients and negative divisors. |
| B22 | Reduce coefficients/constants under modulo with a positive numeral modulus. | A:292-319 | L:1673-1700. Legacy may use symmetric negative residues rather than arena's nonnegative residues. |
| B23 | Lower `rem(x,k)` to signed `mod(x,k)` for a nonzero numeral divisor, where legacy's numerator guards allow it. | A:320-324 | L:1806-1819; legacy declines this branch for addition/multiplication numerators. |
| B24 | Lower symbolic `rem(x,y)` to a divisor-sign ITE under `elim_rem`. | A:320-331 | L:1821-1829. |
| B25 | Lower indexed divisibility to `mod(x,k) = 0`. | A:456-462 | L:1453-1459. |

### 2.4 Conversions, absolute value and Real powers

| ID | Rule family / schematic example | Arena evidence | Legacy evidence and qualifications |
|---|---|---|---|
| B26 | Fold `to_real` on numerals, preserve Real identity, and optionally distribute `to_real` over addition/multiplication. | A:463-472 | L:2285-2309; `push_to_real` defaults to true in both. |
| B27 | Fold `to_int` on rational numerals using floor and cancel `to_int(to_real(x))`. | A:473-477 | L:2228-2248; legacy has a conversion-mode guard. |
| B28 | Fold `is_int` on rationals and prove `is_int(to_real(x))`. | A:478-482 | L:2311-2323. |
| B29 | Lower symbolic `abs(x)` to `ite(x>=0,x,-x)`. | A:483-490 | L:2356-2364. |
| B30 | Real powers: `1^y -> 1`, `x^0 -> 1`, `x^1 -> x`, and `0^y -> ite(y=0,1,0)`. | A:346-357 | L:2057-2098. These are not a claim about the arena's Int-power support. |
| B31 | Fold rational Real base with bounded integral exponent, including negative exponents for a nonzero base. | A:359-365 | L:2100-2118. Legacy has an additional `-1` exponent fallback beyond the degree bound. |
| B32 | Return zero for a negative rational Real base and a rational exponent with even denominator. | A:352 | L:2085-2091; legacy additionally handles algebraic base/exponent cases. |
| B33 | Expand bounded positive integral Real powers into multiplication under `expand_power`. | A:366-370 | L:2159-2171; legacy can also expand under `som`. |
| B34 | Flatten nested Real powers with a positive integral inner exponent and a positive integral outer exponent: `(x^m)^n -> x^(m*n)`. | A:371-378 | L:2121-2129; legacy also accepts a negative integral outer exponent. |

### 2.5 Trigonometric/hyperbolic overlap

| ID | Rule family / schematic example | Arena evidence | Legacy evidence and qualifications |
|---|---|---|---|
| B35 | `sin(0)=0`, `cos(0)=1`, `tan(0)=0`, `asin(0)=0`, `atan(0)=0`, `acos(0)=pi/2`, `acos(1)=0`. | A:385-398 | L:2533-2537,2592-2596,2649-2653,2707-2711,2762-2776,2803-2807. |
| B36 | `sin(asin(c))=c`, `cos(acos(c))=c` for a numeral `c` in `[-1,1]`. | A:400-403 | L:2518-2522,2582-2586. |
| B37 | `tan(atan(x))=x`, `sinh(asinh(x))=x`. | A:404 | L:2641-2646,2847-2852. |
| B38 | Evaluate `sin(k*pi)`/`cos(k*pi)` for integral/half-integral `k`; evaluate `tan(k*pi)=0` for integral `k`. | A:410-426 | L:2461-2482,2539-2543,2599-2605,2656-2671. Arena also recognizes reversed binary numeral/pi factors directly. |
| B39 | Expand tangent to `sin(x)/cos(x)` under `expand_tan`. | A:405-409 | L:2689-2698. Arena checks this option before its pi-multiple evaluation; legacy checks it after specialized tangent rules. |

## 3. Rules implemented only by the legacy module

These are additional rules or extensions of the shared families, not a second count of the shared cases.

| ID | Legacy-only rule / extension | Guard or example | Evidence; arena limitation |
|---|---|---|---|
| L01 | Evaluate irrational algebraic arithmetic and comparisons. | Mixed rational/algebraic sums/products, algebraic division and algebraic comparisons under `algebraic_number_evaluator`; degree caps apply in selected evaluators. | L:1144-1379,795-808; arena numeral recognition accepts only `OP_NUM` (B:20-25). Algebraic terms remain opaque in A. |
| L02 | Scalar distribution without `som`. | `2*(x+y) -> 2*x+2*y` in the single-nonnumeral-factor path, even when `som=false`. | P:247-298; A:137-162 only distributes products of sums when `som=true`. Unary-minus normalization is separately shared. |
| L03 | Factor subsets of a sum under `hoist_mul`. | `x*y+x*z+w -> x*(y+z)+w`, with suitable normalized input. | P:905-979; A:101-132 requires a factor common to every collected monomial. |
| L04 | Hoist common summands out of ITE branches during addition normalization. | Under `hoist_ite`, an ITE arising in a normalized sum can become `x+ite(c,y,z)` instead of `ite(c,x+y,x+z)`, including nested ITEs and uniqueness checks. This is not direct arithmetic dispatch on a root `OP_ITE`. | P:625-630,659-664,982-1087; no corresponding A branch. |
| L05 | Combine existing positive integral powers during power-product construction. | Under `mul_to_power`, recognize the bodies/exponents of `x^m` factors rather than treating each power as an opaque factor. | P:61-72,81-133; A:181-197 only groups structurally equal factors. |
| L06 | Integer power-product combination, with integer negative-exponent conventions. | `x**y * z**y -> (x*z)**y`; common-base powers use a unit/negative-exponent guard. | L:1246-1283; no A counterpart. |
| L07 | Modulo range reasoning in comparisons/equalities. | `mod(x,k)>=0`, `mod(x,k)<=abs(k)-1`; reject out-of-range equality/bounds for nonzero numeral `k`. | L:283-319; A:203-261 treats a symbolic modulo expression as an opaque monomial. |
| L08 | Nonnegativity reasoning for products/powers and string lengths. | Even powers, paired factors, positive-base powers, sequence lengths; integer consecutive factors `x*(x+1)>=0`. | L:324-410,414-425; no A sign-analysis helper. |
| L09 | Separate sign-definite sums/products from a constant bound, or decompose zero-bound cases. | Detect impossible inequalities; split suitable sign-definite sums into inequalities and zero products into factor equalities. | L:427-498; no A counterpart beyond exact monomial cancellation. |
| L10 | Reduce powers in predicates against zero. | Equality reduces integral exponents greater than one to their bases; inequalities reduce integral exponents greater than two to a base or square according to parity. | L:557-626,767-769; no A predicate-power rule. |
| L11 | Factor nonlinear predicates at zero. | A shared nonlinear factor yields zero-factor alternatives and sign-equivalence/disagreement conditions. | L:629-760,916; A has sum factoring, not this predicate decomposition. |
| L12 | Eliminate integer-to-real coercions from whole predicates. | Under `elim_to_real`, turn eligible Real polynomials built from integral numerals/`to_real` into Int predicates. | L:501-555,779-785; A never reads `elim_to_real`. |
| L13 | Push comparisons/equalities through ITEs. | Numeral branch versus numeral bound; otherwise a single-reference ITE argument. | L:845-875; A comparison has no ITE-specific analysis. |
| L14 | Eliminate floor from comparisons/equalities against a numeral. | `to_int(r)<=k -> r<k+1`; equality becomes `k<=r && r<k+1`. | L:877-895; A treats symbolic `to_int(r)` as an opaque term. |
| L15 | Choose a positive-leading polynomial predicate orientation. | Under `arith_lhs` or applicable `arith_ineq_lhs`, negate a negative-leading polynomial and invert the inequality. | L:896-903,1121-1141; A only reverses direction when isolating a single coefficient. |
| L16 | Solve/simplify modular equalities using invertible coefficients. | `(k*u mod p)=l`, with `0<=l<p` and `gcd(k,p)=1`; also cost-decreasing inverse scaling of coefficients in a sum. | L:1004-1082,966-968; A has no modular-inverse equality pass. |
| L17 | Cancel common factors/GCDs in integer division, retaining sign and zero-divisor guards. | `div(a*b,a*c)` and shared numerical factors; protects underspecified division at zero. | L:1516-1523,1537-1622; A:263-340 lacks symbolic factor cancellation. |
| L18 | Idempotence with a symbolic modulus. | `mod(mod(x,y),y)` becomes an ITE preserving the `y=0` case. | L:1659-1669; A:288-291 requires a nonzero numeral modulus. |
| L19 | Remove nested same-modulus terms inside sums/products under modulo. | Strip `mod(t,k)` factors/summands when the outer modulus is the same positive numeral and a change is found. | L:1673-1700; A's coefficient collector does not strip these opaque factors. |
| L20 | Remove symbolic-modulus multiples from a sum. | `mod(a+c*y,y) -> mod(a,y)` for numeral `c`; also drop a summand equal to `y`. | L:1702-1738; A's coefficient reduction requires a numeral divisor. |
| L21 | Factor a positive coefficient out of modulo when it divides the positive modulus. | `mod(c*x,k) -> c*mod(x,k/c)`, `c>0`, with `k` divisible by `c`. | L:1741-1748; A does not change the modulus this way. |
| L22 | Normalize a syntactically negative symbolic modulus. | `mod(x,-y) -> mod(x,y)` for a leading `-1` multiplication. | L:1751-1754; A has no symbolic-modulus normalization branch. |
| L23 | Distribute modulo over an ITE modulus. | `mod(x,ite(c,y,z)) -> ite(c,mod(x,y),mod(x,z))`. | L:1756-1761; no A counterpart. |
| L24 | Width-indexed arithmetic bitwise/shift rules. | Numeral evaluation modulo `2^width`, zero cases, low-bit masks, constant-left-shift lowering and logical-right-shift-by-zero identity. | L:1851-1979; A has no arithmetic-family `OP_ARITH_*` dispatch. This is not BV-plugin coverage. |
| L25 | Int-specific powers. | Int identities/evaluation; negative exponents yield zero except at `+/-1`; symbolic parity at `-1`; guarded nested powers; bounded expansion, including small exponents without `expand_power`. | L:1982-2056; A:342-380 lacks Int result-sort handling and these guards. |
| L26 | Exact rational roots and algebraic power/root evaluation. | Rational exponents with bounded numerator/denominator; e.g. `4^(1/2)=2`; optionally manufacture/evaluate irrational algebraic roots. | L:2173-2226; A only folds integral exponents and its negative-base/even-denominator zero case. |
| L27 | Symbolic negative Real exponents. | `x^(-1) -> ite(x=0,0,1/x)`; other negative numeral exponents use reciprocal powers with a zero guard. | L:2132-2150; A only evaluates bounded integral exponents when the base is a numeral. |
| L28 | Decompose a nonintegral Real exponent with numerator other than one. | `x^(p/q) -> (x^(1/q))^p` after earlier special cases. | L:2152-2157; no A counterpart. |
| L29 | Extend nested Real-power folding to a negative integral outer exponent. | Positive integral inner exponent, nonzero integral outer exponent. | L:2121-2129; A:371-378 requires a positive outer exponent. |
| L30 | Power expansion enabled by `som`, and an unconditional numeric reciprocal fallback. | Real powers may expand under `som` for arithmetic-family bases; `c^(-1)` is folded even beyond the degree cap. | L:2115-2118,2159-2171; A requires `expand_power` for symbolic-base expansion and bounds numeric integral exponents. |
| L31 | Identity `to_int` on Int arguments and extraction of integral subpolynomials from `to_int`. | `to_int(x:Int)->x`; lift integral addends out of a floor; remove coercions in fully integral products. | L:2228-2283; A only folds numeral floors/cancels a direct `to_real`. |
| L32 | Prove compound integrality; lower unresolved `is_int`. | Recursively recognize integral numerals/`to_real` under `+`, `*`, subtraction and unary minus; otherwise `is_int(r) -> to_real(to_int(r))=r`. | L:2325-2353; A:478-482 has no recursive or general case. |
| L33 | More exact trigonometric angles. | Sine/cosine at sixths, quarters, thirds and twelfths of pi, using rational values or radical expressions; corresponding defined tangent values. | L:2483-2512,2656-2672; A:410-426 only knows integral/half-integral sine/cosine phases and integral tangent phases. |
| L34 | Trigonometric periodicity and phase shifts. | Remove `2*n*pi` offsets; convert quarter-turn sine/cosine offsets; remove integral-pi tangent offsets; handle offsets involving integer `to_real` terms. | L:2379-2451,2545-2574,2608-2634,2675-2687; A has no offset recognition. |
| L35 | `sin(acos(c))` for in-range numeral `c`. | Produce `(1-c*c)^(1/2)`, with `-1<=c<=1`. | L:2524-2531; no A counterpart. The empty legacy `cos(asin(x))` block is not a rule. |
| L36 | Additional inverse-trig constants and sign rules. | `asin(+/-1)`, `asin(+/-1/2)`; `acos(-1)`, `acos(+/-1/2)`; `atan(+/-1)`; negative-factor normalization for `asin`/`atan`, including selected numeral out-of-range cases. | L:2702-2843; A only has the B35 cases. |
| L37 | Additional hyperbolic inverse/sign identities. | `cosh(acosh(c))=c`, `c>=1`; `tanh(atanh(c))=c`, `-1<c<1`; odd `sinh`/`tanh`, even `cosh`. | L:2853-2892; A has no such guards/sign rewrites. |
| L38 | Complex decomposition. | Decompose complex `+`, subtraction, unary minus, multiplication/division and equality; project constructor components and distribute projections over ITEs. | L:111-174,942-952; no A complex rules. |

### Implemented legacy entry points/helpers that are not active rewrite rules

| Item | Implementation | Reachability qualification |
|---|---|---|
| Redundant lower-bound conjunction reduction | `mk_and_core`, L:971-995, retains the strongest matching numeral lower bound on the same term. | The `th_rewriter` call is under `if (false && k == OP_AND)` at T:199-203. It is a legacy-only public implementation, but not active in that normal dispatch path. The arena driver has no equivalent hook. |
| Range computation for numeral/modulo/integer-division terms | `get_range`, L:1766-1784. | The file contains only its definition and recursive self-call, not a use by an active rule. Do not count it as extra implemented bound simplification. |
| Polynomial `gcd_test` | P:457-491; declared publicly in PH. | A helper separate from the active `gcd_rounding` rule. It is not called by the arithmetic module's predicate dispatch in this comparison. |
| Real-division coefficient extraction and nested integer-division merging | L:1414-1448 and L:1525-1529. | Both blocks are inside `#if 0`; they must not be reported as active legacy rules. |

## 4. Rules/cases implemented only by the arena module

Some rows are genuine additional semantic cases; others are a broader guard set or a direct fast path within a shared family. These distinctions matter for porting.

| ID | Arena-only case | Qualification / evidence |
|---|---|---|
| A01 | `exp(0)=1`, `log(1)=0`, `log(exp(x))=x`. | A:385-404. L:59-102 has no `OP_EXP`/`OP_LOG` dispatch. No general exponential/logarithm expansion is implemented in A. |
| A02 | `asinh(0)=0`, `atanh(0)=0`, `acosh(1)=0`. | A:385-398; L:59-102 has no inverse-hyperbolic operator dispatch. A does not rewrite `acosh(0)`. |
| A03 | Direct `sinh(0)=0`, `cosh(0)=1`, `tanh(0)=0`. | A:385-396; L:2845-2892 implements inverse/sign identities but contains no zero-evaluation branch for these operators. |
| A04 | Extract integer quotients from nonconstant monomial coefficients, not just positive numeral offsets. | A:292-319, e.g. `div(7*x+1,3) -> 2*x+div(x+1,3)` after revisiting. L:1493-1514 only pulls eligible positive numeral addends through this path; its separate factor-cancellation rules do not cover the arbitrary coefficient-extraction rule. |
| A05 | Apply constant-divisor polynomial reduction with a negative divisor. | A:292-319 handles nonzero numeral `y` without a positivity guard; legacy's matching add/mul coefficient-reduction paths require a positive divisor (L:1493,1674). Numeral-only evaluation remains shared. |
| A06 | Lower `rem` with a nonzero numeral divisor when its numerator is an addition/multiplication; directly fold symbolic `rem(x,-1)` to zero. | A:284-286,320-324; L:1802-1819 has only the positive-unit direct case and rejects add/mul numerators in its nonzero-divisor branch. Setting legacy `elim_rem` does not bypass that earlier rejection. |
| A07 | Directly match reversed binary pi/numeral factors. | A:410-416 recognizes both `k*pi` and `pi*k`; L:2368-2375 recognizes only numeral-first `k*pi`. Legacy polynomial normalization can canonicalize the reversed form first, so this is a local matcher difference, not necessarily an end-to-end gap. |
| A08 | Direct rational absolute-value evaluation. | A:483-485; L:2356-2364 always produces an ITE. Legacy obtains the same numeral result after revisiting generated predicates/branches. This is a fast path, not unique semantic coverage. |
| A09 | Explicit left-associative lowering for more than two division-kind arguments. | A:448-454 constructs nested binary applications; L:75-81 only has unary `/`/`div` identity plus binary cases. This is a syntactic dispatch difference: normal AST/parser construction may already lower left-associative division; `mod`/`rem` are normally binary. Do not infer additional valid n-ary `mod`/`rem` semantics from this generic branch. |

## 5. Shared operators with intentionally different policies or incomplete parity

### Predicate normalization

Arena comparison always collects `lhs-rhs`, keeps the nonconstant polynomial on the left and a numeral bound on the right (A:211-261). Thus ordinary `x<=y` can become `x-y<=0`, even without a normalization flag. Legacy cancellation moves all unrelated monomials only when `arith_lhs` or the applicable `arith_ineq_lhs` flag requests it (L:767; P:711-888). Its equality entry additionally checks whether either operand is already an arithmetic-family term or `arith_lhs` is enabled (L:961-965).

Strict predicates are another normal-form difference: arena rounds Int `<`/`>` into nonstrict predicates and keeps Real strict predicates directly (A:237-241). Legacy first constructs a Boolean negation of `<=` (L:924-935). These are equivalent rule families, not identical output shapes or identical single-step rules.

### Polynomial normalization and expansion

Arena recursively flattens arithmetic terms irrespective of `flat`; legacy has flat/nonflat paths. Legacy scalar distribution can run without `som`; arena product-of-sums distribution cannot. Under `hoist_mul`, arena computes the common factor intersection of all collected terms, whereas legacy can factor pairs/subsets.

Both `som_blowup` implementations relate generated monomial count to the input factor count. Arena prechecks each Cartesian-product stage against `max(1,args.size())*som_blowup` (A:137-162). Legacy enumerates terms and checks the accumulated sum against `som_blowup*orig_size` before another emission (P:357-396). Do not assume identical boundary behavior. Legacy disables `som` when `flat=false`; arena does not.

### Modulo normal forms

Arena coefficient reduction uses Euclidean nonnegative residues `c-div(c,k)*k` (A:297-302). Legacy uses `symmod` for eligible coefficients (L:998-1002,1688-1691), potentially retaining a smaller-magnitude negative coefficient. For example, a coefficient represented as `-1` modulo `3` need not be rewritten the same way as arena's residue `2`. This is a normalization-policy difference, not an absent modulo-reduction family.

### Integer power is a concrete parity hazard

The current declaration plugin has an Int-result `** : Int x Int -> Int` and a Real-result `^ : Real x Real -> Real` (D:220-222). Legacy distinguishes these inside `mk_power_core` (L:1987-2056).

Arena's `power` instead unconditionally selects `b.arith.mk_real()` (A:345). Its numeral result and exponent-one coercion branches therefore construct Real candidates even for Int powers. For example, the numeral branch for an Int `**(2,3)` constructs Real `8`, not Int `8`. Such a candidate conflicts with `replace`'s same-sort requirement (R:774-782). The zero-base symbolic branch can also mix an Int exponent with a Real zero in the generated equality. This conclusion follows from the source; no runtime reproduction was performed for this report.

The `mul_to_power` arena path separately routes integer repeated factors through `to_real`, Real power and `to_int` (A:181-197), whereas the current legacy helper can preserve an Int power directly (L:1842-1848). Therefore an `OP_POWER` switch case must not be used as evidence of Int-power parity.

## 6. Parameter inventory

Defaults below are local/default values; the legacy typed parameter accessors also consult module-global settings, whereas arena reads the supplied plugin parameter reference directly.

| Parameter | Legacy | Arena | Parity implication |
|---|---|---|---|
| `sort_sums` (false) | Used | Used | Different comparators/constant ordering; not identical serialization. |
| `som` (false) | Used; disabled with `flat=false`, disables `hoist_mul`, can trigger power expansion | Used for product-of-sums expansion; suppresses arena `hoist_mul` | Same broad purpose, different interactions. |
| `som_blowup` (10) | Used | Used | Admission boundary/implementation differs. |
| `hoist_mul` (false) | Pair/subset factoring | Global common-factor intersection | Partial overlap. |
| `mul_to_power` (false) | Used; understands existing positive integral powers | Used; groups identical factors | Partial overlap and different Int-power construction. |
| `expand_power` (false) | Used; additional expansion via `som` and small Int exponents | Used for bounded symbolic-base positive integral expansion | Legacy has additional triggering cases. |
| `max_degree` (64) | Power and selected algebraic evaluators | Bounded integral-power evaluation/expansion | Arena has no algebraic evaluator. |
| `expand_tan` (false) | Used after specialized tangent cases | Used before arena pi-multiple cases | Same expansion, different precedence. |
| `gcd_rounding` (false) | Used | Used | Different predicate preprocessing/guards. |
| `push_to_real` (true) | Used | Used | Shared addition/multiplication distribution. |
| `eq2ineq` (false) | Used before regular equality processing | Used after polynomial normalization/constant folding | Different precedence. |
| `elim_rem` (false) | Used in fallback branch | Used for symbolic-divisor lowering | Arena has broader unconditional numeral-divisor lowering; see A06. |
| `flat` (true in legacy) | Used by inherited polynomial paths | Not read by arena arithmetic plugin | Arena arithmetic always flattens its recognized sums/products. |
| `hoist_ite` (false) | Used | Not read | Legacy-only ITE summand hoisting. |
| `arith_lhs` (false) | Used | Not read | Arena already normalizes predicates to a numeral RHS. |
| `arith_ineq_lhs` (false) | Used; also influences monomial ordering | Not read | Arena ignores the flag and uses its own comparison/order policy. |
| `elim_to_real` (false) | Used | Not read | Legacy-only whole-predicate coercion elimination. |
| `algebraic_number_evaluator` (true) | Used | Not read | Legacy-only algebraic evaluation. |

Parameter definitions: AP:17-32, PP:17-22. Legacy consumption: L:32-47, P:31-41. Arena consumption: A:92-197,242-254,320,359-366,405,466. Legacy global fallback is defined by the getter macros in `src\util\params.h:90-94`; arena uses ordinary `params_ref::get_bool/get_uint` calls on its plugin holder.

## 7. Maintenance checklist

When either arithmetic implementation changes:

1. Update operator coverage, then the relevant B/L/A rule rows; retain guards and distinguish direct rules from multi-step equivalence.
2. Inspect inherited polynomial helpers and parameter definitions, not only arithmetic switch statements.
3. Keep dormant code and unused helpers separate from active rewrite coverage.
4. Update source ranges and snapshot hashes. Add differential semantic/output tests when implementing a missing rule; operator-presence tests alone are insufficient.

No implementation changes, builds or solver runs were made for this documentation-only comparison. In particular, the report identifies gaps and potential parity hazards without silently changing either module.

## 8. Arithmetic porting and benchmark campaign (2026-12-08)

### Plan and reproducibility

1. Audit L01-L38 against the current native plugin and legacy arithmetic and
   polynomial rewriters; prioritize missing default QF_LIA/QF_NIA rules, while
   retaining guards for zero divisors, integer rounding and powers.
2. Obtain the checksum-pinned SMT-LIB 2025 non-incremental QF_LIA/QF_NIA archives
   from Zenodo record `16740866`. Stream an index and extract a deterministic
   family-balanced sample of at most 200 files per logic, restricted to inputs
   of at most 256 KiB. Preserve archive checksums and selected-file SHA-256s.
3. Run `arena-simplify`, `simplify`, and both cross-simplification orders in
   isolated workers. Save sizes, timings, operator inventories, normal forms
   and four equivalence obligations. Report errors/timeouts/unknown separately;
   an unverified run is not successful validation.
4. Mine local size-decreasing legacy reductions on arena output, rank missing
   shapes and inspect representative examples. Implement useful native rules
   through the arithmetic plugin dispatched by `arena_rewriter.cpp`, not an
   AST-based fallback during reduction. Add semantic, proof and edge-case tests.
5. Rebuild and rerun the identical hashed sample; join by path and verify hashes,
   report all regressions as well as improvements, and distinguish structural
   changes from timing evidence. Keep unresolved candidates in this section.

Helpers: `scripts\arena_arith_corpus.py` downloads, verifies and samples archives;
`scripts\arena_bench.py --manifest ... --jobs ...` runs the pinned sample;
`scripts\arena_arith_mine.py` summarizes runs, mines local legacy improvements
and joins before/after results without silently dropping unmatched inputs.

### Ported rules and remaining parity

Rules remain in `src\ast\arena\arith_rewriter.cpp`, the native arithmetic plugin
registered by `arena_rewriter.cpp`. No call to the AST arithmetic rewriter was
introduced during reduction. The original L identifiers remain historical
inventory identifiers, not claims that these rows are still entirely absent.

| Original IDs | Implemented in this campaign | Remaining limitation |
|---|---|---|
| L02 | Distribute a nonunit rational scalar over a sum without requiring `som`. Additionally, render coefficients and factors as one flat product (an arena-local construction optimization). | General product-of-sums expansion still uses its existing budget/parameter. |
| L05 | Under `mul_to_power`, merge positive integral powers with matching bases and preserve Int powers as Int. | Symbolic exponents/common-exponent products (L06) remain unported. `som`/`expand_power` take precedence over compression to avoid rewrite cycles. |
| L07 | Modulo bounds/equality rejection for every nonzero numeral modulus, including negative moduli and strict Int bounds. | No range assumption for a zero or symbolic modulus. |
| L08-L10 | Paired factors, positive-base/even positive-integral powers, consecutive Int factors; sign-definite sums, zero products and zero positive powers. | Sequence-length sign facts and general parity-based inequality degree reduction remain. Consecutive-factor reasoning is deliberately Int-only. |
| L11 | Factor a common nonlinear factor out of a zero equality into zero-factor alternatives. | Sign-sensitive nonlinear inequality factoring remains. |
| L12 | `elim_to_real` lowers integral-coefficient predicates with recursively integral factors; round the resulting Int bound correctly. | General denominator clearing is not added. |
| L13-L15 | Numeric-branch ITE comparisons/equalities, floor versus numeral predicates, positive-leading predicate orientation under the existing flags. | Nested value-ITE alternatives are not expanded, following the measured LIA growth regression. General single-reference ITE distribution is not copied: AST reference counts are not an arena use metric. |
| L16 | Invert a coprime coefficient in a single nonconstant modular monomial, including a constant offset. | Cost-decreasing inverse scaling across multiple monomials remains. |
| L17 | Cancel a positive numeric GCD across an Int numerator polynomial and a nonzero numeral divisor. | Symbolic common-factor cancellation, with its sign and undefined-zero guards, remains. |
| L18-L23 | Guarded symbolic modulo idempotence; strip nested same-modulus terms under constant modulo; remove symbolic-modulus multiples; factor positive coefficients dividing a positive modulus; normalize `-y`; distribute over an ITE modulus. | No unguarded zero-divisor identity is introduced. Symbolic idempotence retains `mod(mod(x,0),0)` in the zero branch. |
| L25 | Correct Int-power result sorts, numeral/zero/unit/parity/negative-exponent rules, guarded nested powers and bounded expansion. | Compression suppresses default small-power expansion to prevent oscillation. |
| L27, L30 | Guarded symbolic negative Real exponents using a reciprocal base, `som` expansion on eligible bases, and the numeric reciprocal fallback. | Direct negative-outer nested-power folding (L29) remains a possible optimization; equivalent guarded reciprocal forms are available. |
| L31-L32 | Integral subpolynomials can leave `to_int`; recognize compound integrality and lower unresolved `is_int` to its floor equality. | No new algebraic evaluator or root-integrality analysis. |

Still separate work: L01 algebraic arithmetic, L03 subset factoring, L04 ITE
summand hoisting, L06 symbolic integer-power products, L24 indexed arithmetic
bitwise/shift operators, L26/L28 algebraic/rational roots and exponent splitting,
L29 direct negative-outer nested Real powers, and L33-L38 extended
trigonometric/hyperbolic/complex rules. These are not claimed as ported merely
because a related dispatch case exists.

### Mined candidates and implementation priorities

Mining the 60 highest-gap baseline snapshots, after canonicalizing only parsed
negative numerals and simplifying immediate children for attribution, finds:

| Candidate | Observed local occurrences | Disposition |
|---|---:|---|
| `x*y - x = 0 -> x=0 or y=1` and other common-factor zero equalities | 154 | Implemented (L11); first observed in VeryMax/AProVE. |
| Equality of a numeric ITE with a numeral | 65 (`32 + 31 + 2` ranked forms) | Implemented for non-nested alternatives (L13); nested alternatives remain deliberately guarded. Prevalent in RTCL and calypto. |
| `ite(not(c),a,b) -> ite(c,b,a)` | 139 in the leading shape, plus 29 numeral/variable cases | Potential Basic-plugin follow-up, not attributed to arithmetic coverage. |
| Repeated-condition ITE branch pruning | 65 in the leading ITE shape | Potential Basic-plugin follow-up; requires arena-local structural comparison, not AST reconstruction. |
| Merge nested ITEs with a repeated value by combining conditions | 18 for the leading addition-valued shape, 9 multiplication-valued | Potential Basic-plugin follow-up; benchmark sharing/cost effects before enabling. |

Local occurrence counts overlap and are **not additive DAG savings**. An ITE
with arithmetic-valued branches is not itself an arithmetic-theory rule. The
miner avoids attributing a parent's entire change to a local rule when only its
children changed, and avoids treating SMT-LIB's parsed `(- n)` numeral syntax
as a missing arithmetic normalization rule.

Final-output mining of the 60 highest-gap snapshots leaves these actionable
shapes. Frequencies are observations in the bounded traversal, not a census of
the whole corpus; baseline/final snapshot rankings can differ.

| Priority | Candidate and final local occurrences | Implementation plan |
|---|---|---|
| P1 | `ite(c,ite(d,t,e),e) -> ite(and(c,d),t,e)`: 48 in the leading RTCL shape | Add shared-value ITE merging in the Basic plugin; compare arena-local DAG cost before accepting. Keep it independent of arithmetic-valued branch sorts. |
| P1 | `ite(c,t,ite(d,t,e)) -> ite(or(c,d),t,e)`: 18 addition-valued, 10 variable-valued, 9 multiplication-valued, 3 ITE-valued cases | Match repeated arena representatives, emit one condition combination, and test shared/multi-use branches with rollback, proofs and hash-consing on/off. |
| P2 | Nested numeric ITE predicates: 2 equality-to-conjunction, 1 equality-to-condition, 1 inequality-to-disjunction | Replace the conservative nested-value-ITE exclusion only with a bounded cost-aware candidate. For example, `(= (ite c 0 (ite d 1 2)) 2) -> (and (not c) (not d))`. Reject alternatives that increase the shared decision DAG. |
| P2 | Remaining negated-condition orientation: 3 in two leading final shapes | Port the Basic-plugin orientation, then rerun the identical sample to check interactions with shared-value merging. |
| P3 | L03/L04/L06/L16/L17 and advanced root/algebraic rules | Implement the remaining inventory incrementally, driven by operator counts and positive gaps on a larger sample; require explicit zero/sign/Int-sort guards and differential semantic tests. Do not equate dispatch coverage with parity. |

For every follow-up, first retain a minimized SMT2 witness and expected
normalization, then implement the native match/build rule, run semantic/proof
regressions and repeat this same manifest. A local reduction is only a candidate:
it must survive whole-DAG sharing measurements and the existing rewrite flags.

### Corpus and reproducible commands

Source: [SMT-LIB 2025 non-incremental benchmarks, Zenodo record 16740866](https://zenodo.org/records/16740866).
Archives and extracted samples are retained in `C:\smtlib-benchmarks`.

| Logic | Archive bytes | Published archive MD5 | Total inputs | Eligible <=256 KiB | Selected / families |
|---|---:|---|---:|---:|---:|
| QF_LIA | 687,461,035 | `6b78b5c578394cf7a72b22087279f34f` | 13,306 | 10,293 | 200 / 31 |
| QF_NIA | 191,228,625 | `6a3ae3b7eb10688070c44922ccd940aa` | 25,452 | 23,241 | 200 / 15 |

The downloader verifies archive size/checksum, uses bounded range downloads and
streams extraction without `extractall`. Sampling round-robins over families
after deterministic SHA-256 ordering with seed `arena-arith-2026-12-08`.
All 400 selected contents have distinct SHA-256s. All eligible families are
represented; one additional LIA family has no input below the size cap. This
is a family-balanced, size-capped sample, not a population-weighted estimate
or coverage of large-input behavior. Python 3.14+ is needed for the downloader's
standard-library Zstandard decompression.

Run from the checkout root in PowerShell:

```powershell
python scripts\arena_arith_corpus.py --root C:\smtlib-benchmarks --limit 200 --max-bytes 262144
python scripts\arena_bench.py --build build\arena-arith-baseline --manifest C:\smtlib-benchmarks\arena-arith-sample.json --jobs 4 --canonical-checks --timeout 5 --verify-timeout 5 --output build\arena-pilot\arena-arith-before-canonical.jsonl --emit-gaps build\arena-pilot\arena-arith-before-canonical-gaps
python scripts\arena_bench.py --manifest C:\smtlib-benchmarks\arena-arith-sample.json --jobs 4 --canonical-checks --timeout 5 --verify-timeout 5 --output build\arena-pilot\arena-arith-final.jsonl --emit-gaps build\arena-pilot\arena-arith-final-gaps
python scripts\arena_arith_mine.py build\arena-pilot\arena-arith-before-canonical.jsonl --after build\arena-pilot\arena-arith-final.jsonl --output build\arena-pilot\arena-arith-final-report.json
python scripts\arena_arith_mine.py build\arena-pilot\arena-arith-final.jsonl --mine 60 --output build\arena-pilot\arena-arith-final-mining.json
```

The baseline DLL/bindings were preserved **before** arithmetic edits in
`build\arena-arith-baseline`; rerunning a newly built library does not recreate
that baseline. Both comparisons use default rewrite flags, without lookahead
or hash-consing. Each input runs in an isolated worker; records identify input
and DLL hashes. The manifest is verified before execution. Use the manifest,
not recursive traversal of the sample directory, because unrelated/stale
downloaded inputs can coexist there.

`--canonical-checks` applies bounded legacy arithmetic canonicalization
(`arith_lhs`, `sort_sums`, `som`) to each XOR equivalence obligation, then a
timeout-bounded solver check. This affects validation only, not the measured
rewriter output. A timeout/cancellation remains unverified, and the runner
exits 1 for any unverified obligation. Both reported corpus commands therefore
exit 1 despite completing all 400 inputs without tactic errors or crashes.

### Measured structural results

Counts below are unique **exported AST DAG nodes across each goal's assertions**,
summed across inputs, not arena allocation counts. `legacy(arena)` and
`arena(legacy)` denote a second simplification pass, not solver execution.

| Metric | QF_LIA before | QF_LIA after | QF_NIA before | QF_NIA after |
|---|---:|---:|---:|---:|
| Inputs completed | 200 | 200 | 200 | 200 |
| Input nodes | 576,455 | 576,455 | 260,892 | 260,892 |
| Arena nodes | 485,964 | 485,847 | 269,500 | 263,879 |
| Legacy nodes | 466,705 | 466,705 | 254,928 | 254,928 |
| `legacy(arena)` nodes | 492,155 | 492,079 | 269,367 | 269,337 |
| `arena(legacy)` nodes | 513,414 | 513,421 | 274,843 | 270,667 |
| Inputs with positive legacy-after-arena size gap | 12 | 12 | 32 | 7 |
| Sum of positive legacy gap nodes | 178 | 59 | 831 | 79 |
| Inputs with all four equivalence checks proved | 186 | 184 | 200 | 200 |

Net arena reductions are **117 LIA nodes (0.024%)** and **5,621 NIA nodes
(2.086%)**. Positive remaining gap volume decreases **66.85%** and **90.49%**,
respectively. This does not establish legacy parity: final arena outputs still
exceed standalone legacy node totals, and NIA arena output is larger than its
input total. A second simplifier can increase DAG size through a different
normal form/sharing pattern; only positive gaps are counted as mining leads.

LIA has 2 improved, 7 larger and 191 unchanged outputs; NIA has 136 improved,
13 larger and 51 unchanged outputs. The joined report includes **every**
regression's file, before/after counts and added nodes. Representative changes:

| Input relative to the sample directory | Before -> after | Note |
|---|---:|---|
| `QF_NIA\AProVE\aproveSMT4509663316934202337.smt2` | 3,410 -> 2,743 | Largest NIA gain: 667 nodes. |
| `QF_NIA\20170427-VeryMax\ITS\From_T2__rlft3.t2__p9054_terminationG_0.smt2` | 1,351 -> 1,197 | Mined zero-factor equality rules contribute. |
| `QF_LIA\RTCL\b04_tf_20\ckt_PROP0_tf_20.smt2` | 919 -> 804 | Numeric-ITE predicates; whole-input equivalence remains timeout-limited. |
| `QF_LIA\RTCL\b04_tf_15\ckt_PROP0_tf_15.smt2` | 674 -> 594 | Same qualification. |
| `QF_NIA\AProVE\aproveSMT8883391353143430248.smt2` | 112 -> 123 | Largest NIA growth: 11 nodes. |
| `QF_LIA\nec-smt\large\checkpass_pwd\prp-13-42.smt2` | 10,650 -> 10,662 | Six LIA regressions add 12 nodes each; one adds 6. |

The initial numeric-ITE implementation grew the LIA total to 488,680 nodes.
Inspection showed that expanding comparisons through nested value-ITE chains
lost decision-DAG sharing. The final implementation declines that case, lowering
the total to 485,847. Residual small growth is retained explicitly rather than
hidden by reporting only successful candidates; cost-aware ITE handling is the
highest-priority follow-up.

### Timing, verification and fingerprints

Single-pass tactic timings, milliseconds, on this shared Windows ARM64 machine:

| Timing | QF_LIA before | QF_LIA after | QF_NIA before | QF_NIA after |
|---|---:|---:|---:|---:|
| Arena total | 13,771.846 | 14,080.636 | 10,530.241 | 10,053.997 |
| Arena median | 13.130 | 15.340 | 2.437 | 2.585 |
| Legacy total | 500.528 | 489.027 | 126.521 | 147.727 |
| Legacy median | 0.519 | 0.492 | 0.288 | 0.329 |

These are not repeated/pinned-core measurements; concurrent validation and
machine load introduce noise. There is **no robust rewrite-speedup or
end-to-end solve-time claim**. Arena rewriting remains substantially slower
than legacy. The measured timer surrounds tactic construction/application;
input parsing and equivalence checking are outside it.

All 400 final inputs completed with no tactic errors, crashes or counterexamples.
All **800 NIA obligations** proved equivalent (200 inputs x four checks). For
LIA, **184/200 inputs** passed all four checks; **16** retained at least one
5-second solver timeout. The final LIA per-obligation success counts are
186 arena, 194 legacy, 184 legacy-after-arena and 192 arena-after-legacy.
Six of these inputs time out even for standalone legacy output. Baseline LIA
has 14 unresolved inputs; final has 16. The exact obligation status/reason is
retained in JSONL. Timeout-limited size measurements are observations, **not
whole-input equivalence certificates**.

Final validation: 151/151 regular C++ unit tests, 12 Python harness/tactic tests,
and 20 exported native proof checks pass. Arithmetic regressions run with
proofs and hash-consing independently enabled/disabled, including zero moduli,
negative divisors, integer rounding, fractional Real powers, multiprecision
exponents, sort preservation and expansion/compression termination. Build,
helper syntax checks, `git diff --check`, CLI version/help/basic SMT solving and
checkout Python solving smoke tests pass. No new extracted F* certificates
are claimed for these native rules.

SHA-256 provenance (the build's Git version alone does not identify uncommitted
arithmetic edits):

```text
baseline libz3.dll: 611460faf7b2b34bad638ba3e2e92003782ce74e93ca5391527462a466bfdcc9
final libz3.dll:    404d7c55655babd4ac66b06455807c7ae2b5cb6bf0f4ac013fdee87753099305
arith_rewriter.cpp: e6e85e9fb3a5b8a6cb0b3c5006e17c0c76c72aa75ee423609fa3aa642a2d2fd0
sample manifest:    ac5798cdcadf3d5cba3f6bf199f807765b06fdee6f7f2e58e65f4e808476edbc
```

Detailed evidence is retained under `build\arena-pilot`: before/final JSONL,
normal-form gap snapshots, `arena-arith-baseline-mining.json`,
`arena-arith-final-mining.json`, `arena-arith-final-report.json`, and validation
logs. The raw before/final records and manifest are the authoritative join keys;
timings from intermediate binaries are not mixed into the final tables.

## 9. Basic/ITE follow-up measurements

The follow-up adds guarded common-value ITE merges:
`ite(c,ite(d,t,e),e) -> ite(and(c,d),t,e)` and
`ite(c,t,ite(d,t,e)) -> ite(or(c,d),t,e)`. It also rechecks identical
branches after same-condition pruning, simplifies complementary Boolean branches,
and detects flattened-junction complement coverage. Negated-condition orientation
and same-condition pruning were already present; some mined orientation leads
were artifacts of legacy-normalizing children before classifying a pattern.

Merges respect `ite_extra_rules`, `elim_ite`, explicit retained roots and shared
inner ITEs; the conjunction merge is disabled by `elim_and`. Conditions must
contain no ITE or quantifier and have at most 64 distinct nodes. This guard matters:
an initial implementation added 13,167 LIA nodes through interactions with nested
state-machine value ITEs. The final guarded implementation removes those large
regressions while preserving useful merges.

On the identical 200 QF_LIA plus 200 QF_NIA manifest from section 8:

| Metric | LIA before | LIA after | NIA before | NIA after |
|---|---:|---:|---:|---:|
| Arena nodes | 485,847 | 483,403 | 263,879 | 263,784 |
| Positive legacy-after-arena gaps | 12 | 10 | 7 | 3 |
| Sum of positive gap nodes | 59 | 38 | 79 | 11 |
| Inputs with all four equivalence checks proved | 184 | 184 | 200 | 200 |

The net additional reductions are **2,444 LIA nodes and 95 NIA nodes**.
LIA has 10 improved inputs and one one-node increase; NIA has four improved
inputs and no increases. Examples: RTCL `b04_tf_20` falls from 804 to 579 nodes;
NIA calypto `problem-006546.cvc.1.smt2` falls from 244 to 180. All 400 tactic
applications completed without errors or counterexamples; 16 LIA inputs retain
timeout-limited equivalence checks. These are size observations, not an
end-to-end performance claim or certificates for timeout-limited inputs.

Evidence: `build\arena-pilot\arena-basic-final.jsonl`,
`arena-basic-report.json`, `arena-basic-mining.json` and the gap snapshots.
The measured DLL SHA-256 is
`7e04218c571cc06ffb2f8c979df89eb6a14e1c4ef56b2d2087f0b0c0a209bfff`;
later assertion-tracking edits are not part of this benchmark fingerprint.
The pre-commit validation passes 151 native modules, 13 Python tests and 20
arena proof checks. Residual mining still identifies nested numeric-ITE predicate
opportunities; unrestricted distribution remains deferred because of DAG growth.

Membership-only traversal sets use `arena::node_set`: one `uint_set` of row
indices per node kind. Arena handles pack the kind into their high three bits,
so using an unpartitioned bitset keyed by the raw handle causes sparse,
very large allocations. Valued canonical-ID maps remain maps.
