"""Concrete witnesses for matrix rows 549..581 and 1000..1145.

Registration is deliberately explicit: row numbers are global table-row numbers,
not offsets within a theory.  No engine overrides: the matrix selects the engine.
``exact`` records witnesses whose retained output shape matters.  Operations
outside the SMT-LIB vocabulary use fixture_native dispatch to native_theories.h;
their true/true transport terms are replaced, not accepted as rewrite witnesses.
"""

from fixtures import case, block, BOOL, ARITH, BV, CASES, UNSUPPORTED


def register():
    arrays = ARITH + """
    (declare-const aa (Array Int Int))(declare-const ab (Array Int Int))
    (declare-const sa (Array Int Bool))(declare-const sb (Array Int Bool))
    (declare-fun af (Int) Int)(declare-fun ag (Int Int) Int)
    (define-fun first-index () Int 1)
    """

    def array(row, source, expected, **kw):
        case(row, source, expected, prelude=arrays, **kw)

    array(549, "(select (store aa x y) x)", "y")
    array(550, "(select (store aa 1 x) 2)", "(select aa 2)")
    array(551, "(select (store (store aa 1 x) 2 y) 3)", "(select aa 3)")
    array(552, "(select (store aa x z) y)",
          "(ite (= x y) z (select aa y))", options="blast_select_store:true")
    # The outer base store is private while the source is rewritten.  The +0
    # in the expected term avoids sharing that AST at parse time, and vanishes
    # only when expected is subsequently normalized.  aa itself remains shared.
    array(553, "(select (store (store aa x z) y w) u)",
          "(ite (= y u) w (select (store aa (+ x 0) z) u))",
          options="expand_select_store:true blast_select_store:false")
    array(554, "(select ((as const (Array Int Int)) x) y)", "x")
    array(555, "(select ((_ map af) aa) x)", "(af (select aa x))")
    array(556, "(select (_ as-array af) x)", "(af x)")
    array(557, "(select (ite p aa ab) x)",
          "(ite p (select aa x) (select ab x))", options="expand_select_ite:true")
    array(558, "(store (store aa x y) x z)", "(store aa x z)")
    array(559, "(store (store aa 2 y) 1 x)", "(store (store aa 1 x) 2 y)",
          options="sort_store:true", exact=True)
    array(560, "(store (store (store aa 1 x) 2 y) 1 z)",
          "(store (store aa 2 y) 1 z)", options="sort_store:false")
    array(561, "(store ((as const (Array Int Int)) x) y x)",
          "((as const (Array Int Int)) x)")
    array(562, "(store aa x (select aa x))", "aa")
    array(563, "((_ map af) ((as const (Array Int Int)) x))",
          "((as const (Array Int Int)) (af x))")
    array(564, "((_ map ag) (store aa x y) ((as const (Array Int Int)) z))",
          "(store ((_ map ag) aa ((as const (Array Int Int)) z)) x (ag y z))")
    array(565, "((_ map af) (lambda ((i Int)) (+ i 1)))",
          "(lambda ((i Int)) (af (+ 1 i)))", exact=True)
    array(566, "((_ map not) ((_ map not) sa))", "sa")
    array(567, "((_ map and) sa ((_ map and) sa sb))", "((_ map and) sa sb)")
    array(568, "((_ map and) sa ((_ map not) sa))",
          "((as const (Array Int Bool)) false)")
    array(569, "((_ map and) sa ((_ map not) ((_ map and) sa sb)))",
          "((_ map and) sa ((_ map not) sb))")
    array(570, "(union sa)", "sa")
    array(571, "(union sa sb)", "((_ map or) sa sb)", exact=True)
    array(572, "(setminus sa sb)", "((_ map and) sa ((_ map not) sb))")
    # Legacy uses difference=empty; arena uses intersection=left.  Each side
    # below is normalized by the matrix-selected engine, never an override.
    array(573, "(subset sa sb)", "(= ((_ map and) sa sb) sa)")
    array(574, "(= ((as const (Array Int Int)) x) ((as const (Array Int Int)) y))",
          "(= x y)")
    array(575, "(= (store aa x y) aa)", "(= (select aa x) y)")
    array(576, "(= (store aa 1 x) (store aa 1 y))", "(= x y)",
          options="expand_store_eq:true")
    array(577, "(= (store ((as const (Array Int Int)) x) 0 z) ((as const (Array Int Int)) y))",
          "(and (= y z) (= y x))")
    array(578, "(= ((as const (Array Int Int)) x) (lambda ((i Int)) (af i)))",
          "(forall ((i Int)) (! (= (af i) x) :skolemid generated))", exact=True)
    array(579, "(= (lambda ((i Int)) (af i)) (lambda ((i Int)) (+ i 1)))",
          "(forall ((i Int)) (! (= (af i) (+ 1 i)) :skolemid generated))", exact=True)
    # expand_store invents *integer-symbol* binder names (symbol(0)), which
    # SMT-LIB cannot spell.  These two exact shape oracles require the harness
    # to ignore alpha-renaming of bound declaration names, not quantifier kind,
    # sorts, de Bruijn indices or bodies.  Do not mark the rules unsupported:
    # their source ASTs and guards are constructible.
    case(580, "(= (store ((as const (Array U Int)) x) ui y) ((as const (Array U Int)) z))",
         "(forall ((i U)) (! (= (ite (= i ui) y x) z) :skolemid generated))",
         prelude=BOOL + "(declare-sort U 0)(declare-const ui U)", exact=True)
    array(581, "(= (store (store (store aa 0 x) 1 y) 2 z) ab)",
          "(= (lambda ((i Int)) (ite (= i 2) z (ite (= i 1) y (ite (= i 0) x (select aa i))))) ab)",
          options="expand_nested_stores:true expand_store_eq:false", exact=True)

    # Tiny IEEE format keeps bit encodings and overflow thresholds reviewable:
    # ebits=3, sbits=4, max finite=15, nearest overflow at magnitude 15.5.
    fp = ARITH + """
    (declare-const fx (_ FloatingPoint 3 4))
    (declare-const fy (_ FloatingPoint 3 4))
    (declare-const rm RoundingMode)
    (define-fun first-float () (_ FloatingPoint 3 4) fx)
    """
    one = "(fp #b0 #b011 #b000)"
    two = "(fp #b0 #b100 #b000)"
    three = "(fp #b0 #b100 #b100)"
    four = "(fp #b0 #b101 #b000)"
    pzero, nzero = "(_ +zero 3 4)", "(_ -zero 3 4)"
    nan, inf = "(_ NaN 3 4)", "(_ +oo 3 4)"

    def floating(row, source, expected, **kw):
        case(row, source, expected, prelude=fp, **kw)

    # Arena's literal reader accepts native OP_FPA_NUM and special values, not
    # an unreduced (fp sign exponent significand) application.  Use genuine
    # parser-constructible special literals, rather than a legacy preprocessing
    # pass that could consume the operation we intend to exercise.
    floating(1000, f"(fp.add RNE {inf} {inf})", inf)
    floating(1001, f"(fp.sub RNE {inf} {inf})", nan)
    floating(1002, f"(fp.mul RNE {inf} {inf})", inf)
    floating(1003, f"(fp.div RNE {inf} {inf})", nan)
    floating(1004, f"(fp.fma RNE {pzero} {pzero} {inf})", inf)
    floating(1005, f"(fp.sqrt RNE {pzero})", pzero)
    floating(1006, f"(fp.roundToIntegral RNE {nzero})", nzero)
    floating(1007, f"(fp.rem {inf} {pzero})", nan)
    floating(1008, f"(fp.neg {pzero})", nzero)
    floating(1009, "(fp.neg (fp.neg fx))", "fx")
    floating(1010, "(fp.abs (fp.abs fx))", "(fp.abs fx)")
    floating(1011, f"(fp.eq {pzero} {nzero})", "true")
    floating(1012, f"(fp.lt {nan} fx)", "false")
    floating(1013, f"(fp.eq {nan} fx)", "false")
    floating(1014, "(fp.lt fx fx)", "false")
    floating(1015, f"(fp.isNormal {inf})", "false")
    floating(1016, f"(= {pzero} {nzero})", "false")
    floating(1017, "(= RNE RTZ)", "false")
    floating(1018, "(fp.add rm fy fx)", "(fp.add rm fx fy)", exact=True)
    floating(1019, "(fp.sub rm fx fy)", "(fp.add rm fx (fp.neg fy))", exact=True)
    floating(1020, f"(fp.min {one} {two})", one)
    floating(1021, f"(fp.max {nan} fx)", "fx")
    floating(1022, f"(fp.fma RNE {pzero} fx {nan})", nan)
    floating(1023, f"(fp.fma RNE {pzero} {one} fx)", f"(fp.add RNE {pzero} fx)")
    floating(1024, f"(fp.fma RNE {pzero} fx {one})",
             f"(ite (not (or (fp.isNaN fx) (fp.isInfinite fx))) {one} {nan})")
    floating(1025, f"(fp.fma RNE {pzero} fx fy)",
             f"(ite (not (or (fp.isNaN fx) (fp.isInfinite fx))) (fp.add RNE (ite (fp.isNegative fx) {nzero} {pzero}) fy) {nan})")
    floating(1026, f"(fp.lt fx {inf})", f"(and (not (= fx {inf})) (not (= fx {nan})))")
    floating(1027, "(fp.gt fx fy)", "(fp.lt fy fx)", exact=True)
    floating(1028, "(fp.isNaN ((_ to_fp 3 4) RNE r))", "false")
    floating(1029, "(fp.isInfinite ((_ to_fp 3 4) RNE (to_real x)))",
             "(or (>= x 16) (<= x (- 16)))")
    floating(1030, "(fp.isNormal ((_ to_fp 3 4) RNE (to_real x)))",
             "(and (not (= x 0)) (not (or (>= x 16) (<= x (- 16)))))")
    floating(1031, f"(fp.isInfinite (ite p {inf} {one}))", "p")
    floating(1032, "((_ to_fp 3 4) #b0011000)", one)
    floating(1033, "((_ to_fp 3 4) RNE #b1110)", "(fp #b1 #b100 #b000)")
    floating(1034, "((_ to_fp 3 4) RNE 1.0 1)", two)
    floating(1035, one, "((_ to_fp 3 4) RNE 1.0)")
    # Native OP_FPA_BV2RM(#b001) = roundNearestTiesToAway (legacy).
    case(1036, "true", "true", prelude="", options="fixture_native:1036")
    floating(1037, f"((_ fp.to_sbv 8) RTZ {two})", "#x02")
    floating(1038, f"((_ fp.to_ubv 8) RNE {nan})", "#x00", options="hi_fp_unspecified:true")
    floating(1039, f"(fp.to_ieee_bv {one})", "#b0011000")
    floating(1040, f"(fp.to_ieee_bv {nan})", "#b0111001", options="hi_fp_unspecified:true")
    floating(1041, f"(fp.to_real {three})", "3.0")
    floating(1042, f"(fp.to_real {inf})", "0.0", options="hi_fp_unspecified:true")
    # Native BVWRAP(fp(b[6:6],b[5:3],b[2:0])) = b : BV7 (legacy).
    case(1043, "true", "true", prelude="", options="fixture_native:1043")

    sets = ARITH + """
    (declare-const fs (FiniteSet Int))(declare-const ft (FiniteSet Int))
    (declare-const sf (Array Int Int))(declare-const pred (Array Int Bool))
    """
    empty = "(as set.empty (FiniteSet Int))"

    def finite_set(row, source, expected, **kw):
        case(row, source, expected, prelude=sets, **kw)

    finite_set(1044, "(set.union fs fs)", "fs")
    finite_set(1045, f"(set.union fs {empty})", "fs")
    finite_set(1046, f"(set.intersect fs {empty})", empty)
    finite_set(1047, "(set.union fs (set.intersect fs ft))", "fs")
    finite_set(1048, "(set.intersect (set.range 1 5) (set.range 3 8))", "(set.range 3 5)")
    finite_set(1049, "(set.difference fs fs)", empty)
    finite_set(1050, f"(set.difference fs {empty})", "fs")
    finite_set(1051, "(set.subset fs fs)", "true")
    finite_set(1052, f"(set.subset fs {empty})", f"(= fs {empty})")
    finite_set(1053, "(set.subset fs ft)", "(= (set.intersect fs ft) fs)")
    finite_set(1054, f"(set.in x {empty})", "false")
    finite_set(1055, "(set.in x (set.singleton y))", "(= x y)")
    finite_set(1056, "(set.in x (set.range y z))", "(and (<= y x) (<= x z))")
    finite_set(1057, "(set.in x (set.union fs ft))", "(or (set.in x fs) (set.in x ft))")
    finite_set(1058, "(set.in x (set.intersect fs ft))", "(and (set.in x fs) (set.in x ft))")
    finite_set(1059, "(set.in x (set.difference fs ft))", "(and (set.in x fs) (not (set.in x ft)))")
    finite_set(1060, "(set.size (set.singleton x))", "1")
    finite_set(1061, "(set.size (set.range x y))", "(ite (<= x y) (+ (- y x) 1) 0)")
    finite_set(1062, "(set.map sf (set.singleton x))", "(set.singleton (select sf x))")
    finite_set(1063, "(set.map sf (set.union fs ft))", "(set.union (set.map sf fs) (set.map sf ft))")
    finite_set(1064, f"(set.filter pred {empty})", empty)
    finite_set(1065, "(set.filter pred (set.singleton x))", f"(ite (select pred x) (set.singleton x) {empty})")
    finite_set(1066, "(set.filter pred (set.difference fs ft))", "(set.difference (set.filter pred fs) (set.filter pred ft))")
    finite_set(1067, f"(= {empty} (set.singleton x))", "false")
    finite_set(1068, "(= (set.singleton x) (set.singleton y))", "(= x y)")
    finite_set(1069, "(= (set.union (set.singleton 1) (set.union (set.singleton 2) (set.singleton 1))) (set.union (set.singleton 2) (set.singleton 1)))", "true")
    finite_set(1070, "(= (set.intersect (set.union (set.singleton 1) (set.singleton 2)) (set.union (set.singleton 2) (set.singleton 3))) (set.singleton 2))", "true")
    finite_set(1071, f"(= (set.filter (lambda ((i Int)) (> i x)) {empty}) {empty})", "true")
    finite_set(1072, "(= (set.filter (lambda ((i Int)) p) fs) fs)", f"(or (= fs {empty}) p)")
    finite_set(1073, f"(= (set.filter (lambda ((i Int)) (and (>= i x) (<= i x))) fs) {empty})", "(not (set.in x fs))")
    case(1074, "(= (set.filter (lambda ((i Stamp)) (= (stamp-value i) x)) stamps) (as set.empty (FiniteSet Stamp)))",
         "(not (set.in (stamp x) stamps))", prelude=BOOL + """
         (declare-datatypes ((Stamp 0)) (((stamp (stamp-value Int)))))
         (declare-const stamps (FiniteSet Stamp))
         """)
    finite_set(1075, f"(= (set.filter (lambda ((i Int)) (= (set.filter (lambda ((j Int)) (<= j i)) fs) fs)) fs) {empty})", f"(= fs {empty})")
    finite_set(1076, "(= (set.filter (lambda ((i Int)) (=> p (> i x))) fs) fs)",
               "(or (not p) (= (set.filter (lambda ((i Int)) (> i x)) fs) fs))")
    finite_set(1077, "(= (set.filter (lambda ((i Int)) (or p (> i x))) fs) fs)",
               "(or p (= (set.filter (lambda ((i Int)) (> i x)) fs) fs))")

    field = BOOL + """
    (define-sort F () (_ FiniteField 7))
    (declare-const fa F)(declare-const fb F)(declare-const fc F)
    (define-fun first-field () F fa)
    """
    block(1078, """
    (ff.add (as ff5 F) (as ff4 F)) => (as ff2 F)
    (ff.add fa (ff.add fb fc)) => (ff.add fa fb fc)
    (ff.mul fa (as ff1 F)) => fa
    (ff.mul fa (as ff0 F)) => (as ff0 F)
    (ff.neg (ff.neg fa)) => fa
    (ff.neg fa) => (ff.mul (as ff6 F) fa)
    (ff.mul fb fa) => (ff.mul fa fb)
    (ff.add (ff.mul (as ff2 F) fa) (ff.mul (as ff3 F) fa)) => (ff.mul (as ff5 F) fa)
    (ff.add (ff.mul (as ff2 F) (ff.add fa fb)) fc) => (ff.add (ff.mul (as ff2 F) fa) (ff.mul (as ff2 F) fb) fc)
    (ff.bitsum (as ff1 F) (as ff0 F) (as ff1 F)) => (as ff5 F)
    (= (as ff2 F) (as ff3 F)) => false
    (= (ff.add fa (as ff1 F)) (ff.add fa (as ff2 F))) => false
    (= (ff.add (ff.mul (as ff2 F) fa) (as ff3 F)) (as ff0 F)) => (= fa (as ff2 F))
    (= (ff.add fa fb) fc) => (= fc (ff.add fa fb))
    """, prelude=field)

    block(1092, """
    ((_ pbge 3 2 2) true p) => p
    ((_ pbge 2 0 2 3) p false q) => q
    ((_ pbge 6 2 3) p q) => false
    ((_ pbeq 0 3) p) => (not p)
    ((_ pbge 5 2 2 3) true p q) => ((_ pbge 3 2 3) p q)
    ((_ pble 1 1 1) p q) => ((_ pbge 1 1 1) (not p) (not q))
    ((_ pbge 2 3 2) (not p) q) => ((_ pbge -1 -3 2) p q)
    ((_ pbge 2 1 1 1) p p q) => p
    ((_ pbge 0 -2 1) p q) => (not p)
    ((_ pbge 1.5 0.5 1.0 1.0) p q c) => ((_ pbge 3 1 2 2) p q c)
    ((_ pbge 2 5 1) p q) => p
    ((_ pbge 6 2 4) p q) => (and p q)
    ((_ pbge 3 2 2 2) p q c) => ((_ at-least 2) p q c)
    ((_ pbge 3 3 3 3) p q c) => (or p q c)
    ((_ pbge 3 3 1 1) p q c) => p
    ((_ pbeq 0 2 3) p q) => (not (or p q))
    ((_ pbeq 5 2 3) p q) => (and p q)
    ((_ at-least 1) p q c) => (or p q c)
    ((_ at-least 3) p q c) => (and p q c)
    ((_ pbge 4 3 2 1) p q c) => (and p (or q c))
    ((_ pbge 3 3 2 1) p q c) => (or p (and q c))
    """)

    datatypes = BOOL + """
    (declare-datatypes ((Pair 0)) (((pair (left Int) (right Int)))))
    (declare-datatypes ((Choice 0)) (((some (payload Int)) (none))))
    (declare-const pair-value Pair)(declare-const choice Choice)
    """
    block(1113, """
    (is-some choice) => ((_ is some) choice)
    ((_ is pair) pair-value) => true
    ((_ is some) ((_ update-field payload) choice x)) => ((_ is some) choice)
    ((_ is some) none) => false
    (left (pair x y)) => x
    (left ((_ update-field left) pair-value x)) => x
    (right ((_ update-field left) pair-value x)) => (right pair-value)
    ((_ update-field left) (pair x y) z) => (pair z y)
    ((_ update-field payload) none x) => none
    (= (some x) none) => false
    (= (pair x y) (pair y z)) => (and (= x y) (= y z))
    """, prelude=datatypes)
    # Native finite-domain literals: 1 < 2 = true, domain size four.
    case(1124, "true", "true", prelude="", options="fixture_native:1124")
    # Native finite-domain symbolic ordering: x < x = false.
    case(1125, "true", "true", prelude="", options="fixture_native:1125")
    # Native finite-domain lower bound: 0 < x = not(0 = x), arena-only.
    case(1126, "true", "true", prelude="", options="fixture_native:1126")

    case(1127, "(inc 4)", "5", prelude="(define-fun-rec inc ((i Int)) Int (+ i 1))")
    case(1128, "(inc x)", "(+ x 1)", prelude=BOOL + "(define-fun-rec inc ((i Int)) Int (+ i 1))")
    case(1129, "(countdown 3)", "3", prelude="""
         (define-fun-rec countdown ((i Int)) Int
           (ite (<= i 0) 0 (+ 1 (countdown (- i 1)))))
         """, options="max_recfun_unfoldings:32")
    lists = BOOL + """
    (declare-datatypes ((Chain 0)) (((end) (link (head Int) (tail Chain)))))
    (declare-const tail-value Chain)
    (define-fun-rec length ((xs Chain)) Int
       (ite ((_ is end) xs) 0 (+ 1 (length (tail xs)))))
    """
    case(1130, "(length (link x tail-value))", "(+ 1 (length tail-value))", prelude=lists)
    case(1131, "(bounded 3)", "(forall ((j Int)) (<= j 3))", prelude="""
         (define-fun-rec bounded ((i Int)) Bool (forall ((j Int)) (<= j i)))
         """, exact=True)
    case(1132, "answer", "42", prelude="(define-fun-rec answer () Int 42)")

    binders = BOOL + """
    (declare-fun bp (Int) Bool)(declare-fun bq (Int) Bool)
    (declare-fun br (Int Int) Bool)(declare-const ba (Array Int Int))
    (declare-sort U 0)(declare-const ux U)
    (declare-fun up (U) Bool)(declare-fun ur (U U) Bool)(declare-fun next (U) U)
    """

    def binder(row, source, expected, **kw):
        case(row, source, expected, prelude=binders, **kw)

    binder(1133, "(forall ((i Int) (j Int) (k Int)) (br i k))",
           "(forall ((i Int) (k Int)) (br i k))", exact=True)
    binder(1134, "(forall ((i Int)) p)", "p")
    binder(1135, "(lambda ((i Int)) x)", "((as const (Array Int Int)) x)", exact=True)
    binder(1136, "(lambda ((i Int)) (select ba i))", "ba")
    binder(1137, "(select (lambda ((i Int)) (forall ((j Int)) (br i j))) x)",
           "(forall ((j Int)) (br x j))", exact=True)
    binder(1138, "(forall ((i Int)) (forall ((j Int)) (br i j)))",
           "(forall ((i Int) (j Int)) (br i j))", exact=True)
    binder(1139, "(forall ((b Bool)) (and b p))", "false")
    binder(1140, "(forall ((i Int)) (and (bp i) (bq i)))",
           "(and (forall ((i Int)) (bp i)) (forall ((i Int)) (bq i)))",
           options="push_quantifiers:true", exact=True)
    binder(1141, "(forall ((i Int)) (not (or (bp i) (bq i))))",
           "(and (forall ((i Int)) (not (bp i))) (forall ((i Int)) (not (bq i))))",
           options="push_quantifiers:true", exact=True)
    # An uninterpreted element sort keeps DER equalities syntactically exposed;
    # arithmetic normalization can otherwise turn i=x into i-x=0 first.
    binder(1142, "(exists ((i U)) (and (= i ux) (up i)))", "(up ux)", options="enable_der:true")
    binder(1143, "(forall ((i U)) (or (not (= i ux)) (up i)))", "(up ux)", options="enable_der:true")
    binder(1144, "(exists ((b Bool)) (and (= b p) b))", "p", options="enable_der:true")
    binder(1145, "(exists ((i U) (j U)) (and (= i (next j)) (= j ux) (ur i j)))",
           "(ur (next ux) ux)", options="enable_der:true")
