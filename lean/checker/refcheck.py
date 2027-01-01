############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Reference checker in Python for the verified Lean checker's certificates.
############################################
"""Reference implementation of the Lean checker's algorithm (lean/Z3Checker), in Python.

It is the specification the Lean code follows step for step, and the oracle its tests compare
against; it is not part of the trusted base. usage: refcheck.py CERTIFICATE

Literal keys. Every literal (a node and a polarity) has a canonical key with the same truth
value under every assignment of the Int, Real and Bool variables and every interpretation of
the uninterpreted functions:
    ("le", LIN)        LIN <= 0, LIN = (((var, coef), ...), const) with integer coefficients
    ("lt", LIN)        LIN < 0, only for a LIN that is not integer-valued
    ("eq", LIN, POS)   LIN = 0 (POS) or LIN != 0, first coefficient positive
    ("b", NODE, POS)   a Bool variable or its negation
    ("const", VALUE)   a literal without variables
    ("and", KEYS) / ("or", KEYS)   flattened, no constants among KEYS, at least two KEYS
The variable of integer node n is 2n, of real node n 2n + 1, so a LIN whose variables are all
even is integer-valued; its strict inequalities are tightened (t < 0 is t + 1 <= 0), and it is
divided by the gcd of its coefficients, the constant rounded up (3x - 3y - 2 <= 0 is
x - y <= 0; 2x + 6y - 5 = 0 is the constant false). A term's
linear form is a pair (LIN, DEN): the value LIN / DEN, with DEN a positive integer; comparisons
clear the denominators. An application of an uninterpreted function (node kinds fi, fr) is a
variable too, of its own node: the keys do not relate it to its arguments. The congruence step
(`c`, congruence_ok) does, and the array step (`w`, store_ok) relates a read of a written array
to the value written and to the array below, for a pair of function numbers that an asserted
node `arr SEL STO` says are the select and the store of arrays.

Integer division by a numeral K that is not 0 (node kinds `div A K` and `mod A K D`: SMT-LIB's
Euclidean div and mod, Lean's `/` and `%` on Int), of a term A with an integer-valued linear
form. The quotient is a variable of its own node n, with the definition K * n <= A and
A <= K * n + |K| - 1 (the key defs[n], which a `d` step checks a clause against). The remainder
is the linear form A - K * D when D is the node `div A K`; it needs no definition, its bounds
are the quotient's. Any other div or mod node is an integer variable without a definition.

A product of terms (node kind `prod A B..`, two or more factors) is an integer variable of its
own node too when every factor has an integer-valued linear form; the keys do not relate it to
its factors. The product step (`m`, product_ok) does: an equality P = 0 that is a premise,
multiplied by a term T, is the equality P * T = 0, each term of P times T a product node that
the step names. A product with a factor that is not integer-valued is refused, with the whole
certificate: the checker's theorem is about rational values of the Real terms, which is enough
for linear constraints only (u * u = 2 has a real solution and no rational one).
"""
import math
import re
import sys
from fractions import Fraction


def lin_add(a, b, scale=1):
    coefs = dict(a[0])
    for v, c in b[0]:
        coefs[v] = coefs.get(v, 0) + scale * c
    return tuple(sorted((v, c) for v, c in coefs.items() if c)), a[1] + scale * b[1]


def lin_neg(a):
    return tuple((v, -c) for v, c in a[0]), -a[1]


def lin_add_const(a, k):
    return a[0], a[1] + k


def lin_scale(a, k):
    return lin_add(((), 0), a, k)


def lin_is_int(t):
    """Integer-valued: every variable is an integer one (Lean: Lin.isInt)."""
    return all(v % 2 == 0 for v, _ in t[0])


def frac_is_int(f):
    """An integer-valued term: denominator 1, integer variables only (Lean: Frac.isInt)."""
    return f[1] == 1 and lin_is_int(f[0])


def frac_add(a, b, scale=1):
    """(LIN, DEN) + scale * (LIN, DEN) (Lean: Frac.add)."""
    (la, da), (lb, db) = a, b
    if da == db:
        return lin_add(la, lb, scale), da
    return lin_add(lin_scale(la, db), lb, scale * da), da * db


def frac_diff(a, b):
    """A form whose sign is that of a - b: the denominators cleared (Lean: Frac.diff)."""
    (la, da), (lb, db) = a, b
    return lin_add(lin_scale(la, db), lb, -da)


def lin_reduce(t):
    """t divided by the gcd of its coefficients and constant (Lean: Lin.reduce)."""
    g = 0
    for _, c in t[0]:
        g = math.gcd(g, c)
    g = math.gcd(g, t[1])
    if g <= 1:
        return t
    return tuple((v, c // g) for v, c in t[0]), t[1] // g


def lin_int_content(t):
    """The gcd of the coefficients of an integer-valued form when it is at least 2, else None
    (Lean: Lin.intContent)."""
    g = 0
    for _, c in t[0]:
        g = math.gcd(g, c)
    return g if g > 1 and lin_is_int(t) else None


def lin_tighten(t):
    """An integer-valued g * s + c as s + ceil(c / g): over the integers the two are <= 0
    together (3x - 3y - 2 <= 0 is x - y <= 0). Any other form is kept (Lean: Lin.tighten)."""
    g = lin_int_content(t)
    if g is None:
        return t
    return tuple((v, c // g) for v, c in t[0]), -((-t[1]) // g)


def norm_le(t):
    """Key tuple of t <= 0; an integer-valued t divided by the gcd of its coefficients."""
    if not t[0]:
        return ("const", t[1] <= 0)
    return ("le", lin_reduce(lin_tighten(t)))


def norm_lt(t):
    """Key tuple of t < 0: tightened to t + 1 <= 0 when t is integer-valued."""
    if not t[0]:
        return ("const", t[1] < 0)
    if lin_is_int(t):
        return ("le", lin_reduce(lin_tighten(lin_add_const(t, 1))))
    return ("lt", lin_reduce(t))


def norm_eq(t, positive):
    """Key tuple of t = 0 (t != 0): false (true) when t is integer-valued and the gcd of its
    coefficients does not divide its constant (Lean: Lin.noIntRoot)."""
    if not t[0]:
        return ("const", (t[1] == 0) == positive)
    g = lin_int_content(t)
    if g is not None and t[1] % g != 0:
        return ("const", not positive)
    if t[0][0][1] < 0:
        t = lin_neg(t)
    return ("eq", lin_reduce(t), positive)


# Numeric applications (the kinds supported by congruence and array rules).
APPLICATIONS = ("fi", "fr")
# All applications: a function number, then argument nodes.
APPLICATION_NODES = APPLICATIONS + ("fb",)
# The integer quotient and remainder of a node by an integer numeral: `div A K`, and `mod A K D`
# with D the node `div A K`.
DIVISIONS = ("div", "mod")
# A node id and a divisor as Z3Checker.parse reads them (Lean's String.toNat?, String.toInt?):
# digits, `_` between digits, `-` before an integer; no `+`.
NATURAL = re.compile(r"[0-9]+(_[0-9]+)*")
INTEGER = re.compile(r"-?[0-9]+(_[0-9]+)*")


def natural(word):
    if not NATURAL.fullmatch(word):
        raise ValueError("not a natural number: " + word)
    return int(word)


# The formula nodes whose value is (0, truth value) whatever is below them: every formula kind
# but ite, which has the value of a branch, and nothing says that a branch is a formula
# (Lean: Z3Checker.Node.isProp).
PROPOSITIONS = ("bv", "fb", "T", "F", "!", "&", "|", "=>", "<=>", "xor", "<=", "<", ">=", ">", "=", "distinct")


def ite_spelling(nodes, n):
    """Canonical spelling up to a guard swap and one double negation of a formula per branch
    (Lean: iteSpelling). Matching truth keys alone would not preserve a branch's full value."""
    kind, args = nodes[n]
    if kind != "ite":
        return None
    c, a, b = args
    if not (c < n and a < n and b < n):
        return None

    def branch(i):
        kind, args = nodes[i]
        if kind == "!":
            j, = args
            if j < i and nodes[j][0] == "!":
                p, = nodes[j][1]
                if p < j and nodes[p][0] in PROPOSITIONS:
                    return p
        return i

    guard, operands = nodes[c]
    if guard == "!":
        p, = operands
        if p >= c:
            return None
        c, a, b = p, b, a
    return c, branch(a), branch(b)


def propositions_equal(nodes, keys, truths, x, y):
    """Whether the nodes x and y are formulas with one truth value when the keys with the ids
    `truths` are true: they have one key, or both keys are true (the constant, or one of
    `truths`), or the complements of both are (Lean: Z3Checker.propsEq, keyTrue)."""
    if nodes[x][0] not in PROPOSITIONS or nodes[y][0] not in PROPOSITIONS:
        return False
    kx, ky = keys.pos[x], keys.pos[y]

    def true(k):
        return keys.kn[k] == ("const", True) or k in truths
    return kx == ky or (true(kx) and true(ky)) or (true(keys.kneg[kx]) and true(keys.kneg[ky]))


def congruence_ok(nodes, keys, premises, lit, truths=()):
    """Whether the literal is the conclusion of a congruence from the premises (key tuples, with
    the key ids `truths`): the positive literal of a node (= A B), A and B applications of one
    function number, both fi or both fr, with as many arguments; each pair of arguments is one
    node twice, or two terms with linear forms that are equal as they stand or by a premise (the
    key of their equality is true or one of the premises), or two formulas with one truth value
    (propositions_equal) (Lean: Z3Checker.congrLit, argsEq)."""
    e = lit - 1
    if lit <= 0 or e >= len(nodes) or nodes[e][0] != "=" or len(nodes[e][1]) != 2:
        return False
    a, b = nodes[e][1]
    if not (a < e and b < e):
        return False
    (ka, xa), (kb, xb) = nodes[a], nodes[b]
    if ka not in APPLICATIONS or kb != ka or not xa or not xb or xa[0] != xb[0]:
        return False
    return arguments_equal(nodes, keys, premises, truths, a, b, xa[1:], xb[1:])


def arguments_equal(nodes, keys, premises, truths, na, nb, xs, ys):
    """Whether the arguments xs of the application at node na and ys of the one at node nb are
    equal pairwise when the premises hold: as many, each below its application, and each pair one
    node twice, two terms with linear forms whose equality is true or a premise, two formulas
    with one truth value, or two ites with one spelling (Lean: Z3Checker.argsEq)."""
    if len(xs) != len(ys):
        return False
    for x, y in zip(xs, ys):
        if not (x < na and y < nb):
            return False  # an argument is below its application
        if x == y:
            continue
        if keys.lins[x] is None or keys.lins[y] is None:
            spelling = ite_spelling(nodes, x)
            if propositions_equal(nodes, keys, truths, x, y) or (
                    spelling is not None and spelling == ite_spelling(nodes, y)):
                continue
            return False
        key = norm_eq(frac_diff(keys.lins[x], keys.lins[y]), True)
        if key != ("const", True) and key not in premises:
            return False
    return True


def arguments_differ(keys, premises, na, nb, xs, ys):
    """Whether the arguments xs (of the node na) and ys (of nb) differ at some position when
    the premises hold: two terms with linear forms whose disequality is true (two numerals, x
    and x + 1) or a premise (Lean: Z3Checker.argsDiff)."""
    for x, y in zip(xs, ys):
        if x < na and y < nb and keys.lins[x] is not None and keys.lins[y] is not None:
            key = norm_eq(frac_diff(keys.lins[x], keys.lins[y]), False)
            if key == ("const", True) or key in premises:
                return True
    return False


def read_of_store(nodes, select, store, x):
    """The parts of a read of a written array at node x, or None: x is `select [s, js..]`,
    Int-valued or not, with s below it, and s is the Int-valued `store [a, is.., v]`. Returns
    (whether x is Int-valued, s, js, a, is, v) (Lean: Z3Checker.readOfStore)."""
    kind, xs = nodes[x]
    if kind not in APPLICATIONS or len(xs) < 2 or xs[0] != select or not xs[1] < x:
        return None
    skind, ys = nodes[xs[1]]
    if skind != "fi" or len(ys) < 3 or ys[0] != store:
        return None
    return kind == "fi", xs[1], xs[2:], ys[1], ys[2:-1], ys[-1]


def read_ok(nodes, keys, premises, truths, select, store, e, x, y):
    """Whether the sides x and y of the equality node e are equal by a read-over-write axiom
    of the function numbers select and store when the premises hold: x is a read of a written
    array, `select [s, js..]` with s = `store [a, is.., v]`, and either js are the indices is
    and y is the value v (integer-valued under an Int-valued read, which is rounded down), or y
    is `select [a, js..]`, Int-valued as x is, and is and js differ at some position
    (Lean: Z3Checker.readOk)."""
    parts = read_of_store(nodes, select, store, x)
    if parts is None:
        return False
    is_int, s, js, a, indices, v = parts
    if arguments_equal(nodes, keys, premises, truths, s, x, indices, js) \
            and arguments_equal(nodes, keys, premises, truths, e, s, (y,), (v,)) \
            and (not is_int or (keys.lins[y] is not None and frac_is_int(keys.lins[y]))):
        return True
    kind, zs = nodes[y]
    return kind in APPLICATIONS and len(zs) >= 2 and zs[0] == select and (kind == "fi") == is_int \
        and arguments_equal(nodes, keys, premises, truths, y, s, zs[1:2], (a,)) \
        and arguments_equal(nodes, keys, premises, truths, y, x, zs[2:], js) \
        and arguments_differ(keys, premises, s, x, indices, js)


def store_ok(nodes, keys, premises, truths, select, store, lit):
    """Whether the literal is an instance of a read-over-write axiom of the function numbers
    select and store under the premises (key tuples, with the key ids `truths`): the positive
    literal of a node (= A B) whose sides, in either order, are a read of a written array and
    what an axiom says it is (Lean: Z3Checker.storeLit)."""
    e = lit - 1
    if lit <= 0 or e >= len(nodes) or nodes[e][0] != "=" or len(nodes[e][1]) != 2:
        return False
    a, b = nodes[e][1]
    return a < e and b < e and (read_ok(nodes, keys, premises, truths, select, store, e, a, b)
                                or read_ok(nodes, keys, premises, truths, select, store, e, b, a))


def factors(nodes, n):
    """The factors of the term node n: the arguments of a product node, each below it; of any
    other node, the node itself (Lean: Z3Checker.factors)."""
    kind, args = nodes[n]
    return list(args) if kind == "prod" and all(a < n for a in args) else [n]


def product_ok(nodes, keys, premises, clause, t, products):
    """Whether the clause (the key tuples of its literals) has the equality P * T = 0 for a
    premise P = 0 (key tuples `premises`), T the term node t with an integer linear form:
    `products` names, for each term c * a of P in order, the node of a * T, whose factors are
    those of the integer-valued term node a and those of T, in any order; the constant of P is
    multiplied by the linear form of T (Lean: Z3Checker.prodOk, prodLin)."""
    if not t < len(keys.lins) or keys.lins[t] is None or keys.lins[t][1] != 1:
        return False
    for p in premises:
        if p[0] != "eq" or not p[2] or len(p[1][0]) != len(products):
            continue
        total = lin_scale(keys.lins[t][0], p[1][1])
        for (v, c), w in zip(p[1][0], products):
            a = v // 2
            if v % 2 or not (a < len(keys.lins) and w < len(keys.lins)) or keys.lins[w] is None \
                    or keys.lins[w][1] != 1 or keys.lins[a] is None or not frac_is_int(keys.lins[a]) \
                    or sorted(factors(nodes, w)) != sorted(factors(nodes, a) + factors(nodes, t)):
                break
            total = lin_add(total, keys.lins[w][0], c)
        else:
            if norm_eq(total, True) in clause:
                return True
    return False


def children(kind, args):
    """The child nodes among a node's arguments: not a name, a numeral or a function number."""
    if kind in ("iv", "rv", "bv", "k", "arr"):
        return ()
    if kind in DIVISIONS:
        return (args[0],) + tuple(args[2:])
    return args[1:] if kind == "*" or kind in APPLICATION_NODES else args


# Nested and/or keys with at most this many members are spliced into their parent (Lean:
# Z3Checker.spliceMax).
SPLICE_MAX = 256
# Conjunctions are entered in the index of conjuncts while it holds at most this many times the
# size of the key table (Lean: Z3Checker.indexFactor).
INDEX_FACTOR = 4


class Keys:
    """Hash-consed keys: kn[i] is a key tuple whose "and"/"or" members are key ids; kneg[i] is
    the id of its complement. Node n's positive key id is pos[n] (Lean: Z3Checker.infos)."""

    def __init__(self, nodes):
        self.nodes = nodes
        self.kn, self.kidx, self.kneg = [], {}, []
        self.lins, self.pos, self.defs = [], [], []
        self.conjunct_index = {}  # per conjunction key; a key never changes once interned
        self.conjunct_entries = 0  # the entries of all of them
        self.size = 0              # the keys and the members of and/or keys (Lean: Tab.size)
        self.real_products = 0     # the product nodes with a factor that is not integer-valued
        self.extend()

    def intern(self, t):
        i = self.kidx.get(t)
        if i is not None:
            return i
        i = len(self.kn)
        self.kn.append(t); self.kidx[t] = i; self.kneg.append(None)
        nt = self.neg_tuple(t)
        j = self.kidx.get(nt)
        members = 1 + len(t[1]) if t[0] in ("and", "or") else 1
        self.size += members
        if j is None:
            j = len(self.kn)
            self.kn.append(nt); self.kidx[nt] = j; self.kneg.append(i)
            self.size += members
        elif self.kneg[j] is None:
            self.kneg[j] = i
        self.kneg[i] = j
        return i

    def neg_tuple(self, t):
        tag = t[0]
        if tag == "le":
            return norm_lt(lin_neg(t[1]))
        if tag == "lt":
            return norm_le(lin_neg(t[1]))
        if tag in ("eq", "b", "atom"):
            return (tag, t[1], not t[2])
        if tag == "const":
            return ("const", not t[1])
        return ("or" if tag == "and" else "and", tuple(self.kneg[c] for c in t[1]))

    def flatten(self, is_and, ids):
        out = []
        for i in ids:
            t = self.kn[i]
            if t[0] == "const":
                if t[1] == is_and:
                    continue
                return self.intern(("const", not is_and))
            if t[0] == ("and" if is_and else "or") and len(t[1]) <= SPLICE_MAX:
                out.extend(t[1])
            else:
                out.append(i)
        if not out:
            return self.intern(("const", is_and))
        if len(out) == 1:
            return out[0]
        return self.intern(("and" if is_and else "or", tuple(out)))

    def extend(self):
        """Compute lins and positive keys of the nodes not done yet, in order."""
        I, F = self.intern, self.flatten
        while len(self.pos) < len(self.nodes):
            n = len(self.pos)
            kind, args = self.nodes[n]
            # a child not below n reads as (0, false), as in the Lean semantics
            lin = lambda a: self.lins[a] if a < n else (((), 0), 1)
            key = lambda a: self.pos[a] if a < n else I(("const", False))
            neg = lambda a: self.kneg[key(a)]
            L, K, D = None, None, None
            if kind in ("iv", "rv", "fi", "fr"):
                L, K = ((((2 * n + (kind in ("rv", "fr")), 1),), 0), 1), I(("atom", n, True))
            elif kind == "k":
                q = Fraction(args[0])
                L, K = (((), q.numerator), q.denominator), I(("atom", n, True))
            elif kind in ("+", "-", "~", "*"):
                K = I(("atom", n, True))
                subs = [lin(a) for a in (args[1:] if kind == "*" else args)]
                if all(x is not None for x in subs):
                    if kind == "+":
                        L = (((), 0), 1)
                        for x in subs:
                            L = frac_add(L, x)
                    elif kind == "-":
                        L = subs[0] if subs else None
                        for x in subs[1:]:
                            L = frac_add(L, x, -1)
                    elif kind == "~":
                        L = (lin_neg(subs[0][0]), subs[0][1])
                    else:
                        q = Fraction(args[0])
                        L = (lin_scale(subs[0][0], q.numerator), subs[0][1] * q.denominator)
            elif kind in DIVISIONS:
                # an integer variable of its own (Lean: Z3Checker.divInfo, modLin)
                a, k = args[0], args[1]
                L, K = ((((2 * n, 1),), 0), 1), I(("atom", n, True))
                la = lin(a)
                if k != 0 and la is not None and frac_is_int(la):
                    if kind == "div":
                        # the quotient q of a by k: k * q <= a and a <= k * q + |k| - 1
                        scaled = (lin_scale(L[0], k), 1)
                        above = (lin_add_const(scaled[0], abs(k) - 1), 1)
                        D = F(True, [I(norm_le(frac_diff(scaled, la))), I(norm_le(frac_diff(la, above)))])
                    elif a < args[2] < n and self.nodes[args[2]] == ("div", (a, k)):
                        # the remainder of a by k is a - k * q, q the quotient node
                        L = frac_add(la, (lin_scale((((2 * args[2], 1),), 0), k), 1), -1)
            elif kind == "prod":
                # a product of integer-valued terms: an integer variable of its own. With any
                # other factor it is no term of the checker's (Lean: Z3Checker.productsInt)
                K = I(("atom", n, True))
                subs = [lin(a) for a in args]
                if all(x is not None and frac_is_int(x) for x in subs):
                    L = ((((2 * n, 1),), 0), 1)
                else:
                    self.real_products += 1
            elif kind == "bv":
                K = I(("b", n, True))
            elif kind == "fb":
                K = I(("atom", n, True))
            elif kind == "arr":
                # the function numbers args are the select and the store of arrays: a formula
                # about the interpretation, an atom of its own (Lean: Node.arr, ReadOverWrite)
                K = I(("atom", n, True))
            elif kind == "T":
                K = I(("const", True))
            elif kind == "F":
                K = I(("const", False))
            elif kind == "!":
                K = neg(args[0])
            elif kind == "&":
                K = F(True, [key(a) for a in args])
            elif kind == "|":
                K = F(False, [key(a) for a in args])
            elif kind == "=>":
                K = F(False, [neg(args[0]), key(args[1])])
            elif kind == "<=>":
                a, b = args
                K = F(True, [F(False, [neg(a), key(b)]), F(False, [key(a), neg(b)])])
            elif kind == "xor":
                a, b = args
                K = F(True, [F(False, [key(a), key(b)]), F(False, [neg(a), neg(b)])])
            elif kind == "ite":
                c, a, b = args
                K = F(True, [F(False, [neg(c), key(a)]), F(False, [key(c), key(b)])])
                la, lb = lin(a), lin(b)
                if la is not None and lb is not None:
                    # an arithmetic ite: a variable of its own, valued by the term; its definition
                    # (c -> ite = a) and (not c -> ite = b) is the key D (Lean: Info.defn)
                    L = ((((2 * n + (not (frac_is_int(la) and frac_is_int(lb))), 1),), 0), 1)
                    D = F(True, [F(False, [neg(c), I(norm_eq(frac_diff(L, la), True))]),
                                 F(False, [key(c), I(norm_eq(frac_diff(L, lb), True))])])
            elif kind in ("<=", "<", ">=", ">", "="):
                la, lb = lin(args[0]), lin(args[1])
                if la is None or lb is None:
                    K = I(("atom", n, True))
                else:
                    d = frac_diff(la, lb)
                    if kind == "<=":
                        K = I(norm_le(d))
                    elif kind == "<":
                        K = I(norm_lt(d))
                    elif kind == ">=":
                        K = I(norm_le(lin_neg(d)))
                    elif kind == ">":
                        K = I(norm_lt(lin_neg(d)))
                    else:
                        K = I(norm_eq(d, True))
            elif kind == "distinct":
                ls = [lin(a) for a in args]
                if len(args) == 2:
                    K = I(("atom", n, True)) if None in ls else I(norm_eq(frac_diff(ls[0], ls[1]), False))
                elif None in ls:
                    K = I(("atom", n, True))
                else:
                    K = F(True, [I(norm_eq(frac_diff(ls[i], ls[j]), False))
                                 for i in range(len(ls)) for j in range(i + 1, len(ls))])
            else:
                raise ValueError("unknown node kind %s" % kind)
            self.lins.append(L)
            self.pos.append(K)
            self.defs.append(I(("const", True)) if D is None else D)

    def lin(self, n):
        """The linear form of term node n, or None."""
        self.extend()
        return self.lins[n]

    def key(self, n, positive):
        self.extend()
        k = self.pos[n]
        return k if positive else self.kneg[k]

    def lit_key(self, lit):
        return self.key(abs(lit) - 1, lit > 0)

    def neg(self, k):
        return self.kneg[k]

    def target(self, keys):
        """The key ids of a clause, with the members of its disjunctions (Lean: Z3Checker.target)."""
        out = set(keys)
        for k in keys:
            if self.kn[k][0] == "or":
                out.update(self.kn[k][1])
        return out

    def implies(self, k, target):
        """Whether key k implies the disjunction of the key ids in target (a set). A conjunction
        is first looked up in the index of its conjuncts (Lean: Z3Checker.viaConjunct), then
        walked: the walk costs the position of the conjunct that implies the target."""
        memo = {}
        def go(x):
            r = memo.get(x)
            if r is not None:
                return r
            t = self.kn[x]
            if t[0] == "and":
                r = any(go(c) for c in t[1]) or x in target
            elif t[0] == "or":
                r = all(go(c) for c in t[1]) or x in target
            elif t == ("const", False):
                r = True
            else:
                r = x in target
            memo[x] = r
            return r
        if self.kn[k][0] == "and":
            # the conjuncts that are a target key or a disjunction with one, fewest first
            index = self.conjuncts(k) or {}
            for members in sorted((index[t] for t in target if t in index), key=len):
                for m in members:
                    if m in target or go(m):
                        return True
        return go(k)

    def conjuncts(self, k):
        """The conjuncts of conjunction k, through nested conjunctions, by key id: a conjunct is
        entered under its own id and, a disjunction, under each of its members (Lean:
        Z3Checker.indexConjuncts; there the index is a hint, and every conjunct it gives is
        checked to be one by the way that leads from it up to k). Keys share members: a key is
        entered once, however many ways lead to it through nested conjunctions, so one index
        has at most `size` entries and one. None, and `implies` walks, once the indexes together
        hold more than INDEX_FACTOR times `size` entries (Lean: Z3Checker.conjunctIndex):
        conjunctions over one shared conjunction would each enter it again."""
        index = self.conjunct_index.get(k)
        if index is None:
            if self.conjunct_entries > INDEX_FACTOR * self.size:
                return None
            index, stack, seen, entries = {k: [k]}, [k], set(), 1
            while stack:
                for m in self.kn[stack.pop()][1]:
                    if m in seen:
                        continue
                    seen.add(m)
                    index.setdefault(m, []).append(m)
                    entries += 1
                    t = self.kn[m]
                    if t[0] == "or":
                        for d in t[1]:
                            index.setdefault(d, []).append(m)
                        entries += len(t[1])
                    elif t[0] == "and":
                        stack.append(m)
            self.conjunct_index[k] = index
            self.conjunct_entries += entries
        return index

    def complemented(self, k, flat):
        n = self.kneg[k]
        t = self.kn[n]
        if t[0] == "or":
            return all(m in flat for m in t[1])
        return n in flat

    def valid(self, keys, fuel=4):
        """Tautology of the disjunction of key ids, splitting the smallest conjunction, at most
        fuel levels deep (Lean: Z3Checker.valid)."""
        if fuel == 0:
            return False
        flat = []
        for k in keys:
            t = self.kn[k]
            if t[0] == "or":
                flat.extend(t[1])
            else:
                flat.append(k)
        fs = set(flat)
        if self.kidx.get(("const", True)) in fs or any(self.complemented(k, fs) for k in flat):
            return True
        best = None
        for k in flat:
            t = self.kn[k]
            if t[0] == "and" and (best is None or len(t[1]) < len(self.kn[best][1])):
                best = k
        if best is None:
            return False
        rest = list(flat)
        rest.remove(best)
        return all(self.valid([m] + rest, fuel - 1) for m in self.kn[best][1])

    def leaves(self, n):
        """The variable and application nodes under node n (for indexing assertions)."""
        out, stack, seen = set(), [n], set()
        while stack:
            m = stack.pop()
            if m in seen:
                continue
            seen.add(m)
            kind, args = self.nodes[m]
            if kind in ("iv", "rv", "bv") or kind in APPLICATION_NODES:
                out.add(m)
            stack.extend(children(kind, args))
        return out


def farkas_ok(premises, coeffs):
    """Do the coefficients sum the premises (le: t <= 0, lt: t < 0, eq: t = 0, const) to a
    contradiction: no variable left and a positive constant, or zero with a strict premise?"""
    if len(coeffs) != len(premises):
        return False
    total, strict = ((), 0), False
    for p, c in zip(premises, coeffs):
        if p[0] == "const":
            if c != 0:
                if p[1]:
                    return False
                return True  # a false premise
            continue
        if p[0] not in ("le", "lt", "eq"):
            return False  # no linear premise: an atom, a Boolean variable, a conjunction (Lean: farkasGo)
        if p[0] in ("le", "lt") and c < 0:
            return False
        if p[0] == "lt" and c > 0:
            strict = True
        if p[0] == "eq" and not p[2]:
            return False
        total = lin_add(total, p[1], c)
    return not total[0] and (total[1] > 0 or (total[1] == 0 and strict))


# The ` ; `-separated sections of a step line by its kind (Lean: Z3Checker.parse); `o` and `x`
# lines end in free text.
SECTIONS = {"a": 1, "d": 1, "t": 1, "c": 1, "w": 1, "f": 2, "r": 2, "m": 2, "s": 3}


class Steps(dict):
    """The steps of a certificate counted by (kind, accepted). refused: why none of them is
    accepted whatever it is, or None."""
    refused = None


def check(text):
    """(whether the empty clause is derived, the steps: a Steps) of a certificate text."""
    lines = text.splitlines()
    if lines[0] != "z3cert 1":
        raise ValueError("not a z3cert 1 certificate")
    nodes, assertions, clauses, functions = [], [], {}, {}
    keys = Keys(nodes)
    stats, empty, steps = Steps(), False, {}
    for line in lines[1:]:
        if not line:
            continue
        head, rest = line.split(" ", 1) if " " in line else (line, "")
        if head not in ("n", "A"):
            steps[head] = steps.get(head, 0) + 1
        if empty and head != "n":
            continue  # the empty clause is derived: only the nodes are still read (a product)
        if head == "n":
            parts = rest.split()
            i, kind = int(parts[0]), parts[1]
            if kind in APPLICATION_NODES:  # the function's name follows ` ; `; a variable's name is free text
                sections = rest.split(" ; ")
                parts = sections[0].split()
                # one function number, one name, all the text after the first ` ; ` (Lean: Z3Checker.parse)
                name = " ; ".join(" ".join(s.split()) for s in sections[1:])
            if i != len(nodes):
                raise ValueError("nodes out of order")
            if kind in ("iv", "rv", "bv"):
                args = (parts[2],)
            elif kind in DIVISIONS:
                # As Z3Checker.parse reads the line: the words before ` ; `, node ids without a sign
                # and an integer divisor without `+`. A divisor 0 is not a node: SMT-LIB leaves
                # (div x 0) open.
                words = rest.split(" ; ")[0].split()[2:]
                if len(words) != (2 if kind == "div" else 3) or not INTEGER.fullmatch(words[1]) \
                        or int(words[1]) == 0 or not all(NATURAL.fullmatch(w) for w in words[:1] + words[2:]):
                    raise ValueError("%s: a node, a divisor that is not 0%s" % (kind, ", a node" * (kind == "mod")))
                args = tuple(int(w) for w in words)
            elif kind in ("k",):
                args = (Fraction(parts[2]),)
            elif kind == "*":
                args = (Fraction(parts[2]), natural(parts[3]))
            else:
                words = parts[2:]
                if kind == "arr" and (len(words) != 2 or not all(NATURAL.fullmatch(w) for w in words)):
                    raise ValueError("arr: two arguments")
                if kind == "prod" and (len(words) < 2 or not all(NATURAL.fullmatch(w) for w in words)):
                    raise ValueError("prod: two or more factors")
                args = tuple(natural(w) for w in words)
            if kind in APPLICATION_NODES:
                if not args:
                    raise ValueError("%s: a function symbol" % kind)
                f = args[0]
                if (old_name := functions.setdefault(f, name)) != name:
                    raise ValueError("function %s has the names %s and %s" % (parts[2], old_name, name))
            nodes.append((kind, args))
            continue
        if head == "A":
            assertions.append(int(rest))
            continue
        sections = [s.split() for s in rest.split(" ; ")]
        if len(sections) != SECTIONS.get(head, len(sections)):
            raise ValueError("unknown step: " + line)  # as Z3Checker.parse: `t 1 -3 ; note` is not a step
        first = [int(x) for x in sections[0]] if head != "x" else [int(x) for x in sections[0]]
        cid = first[0]
        if head in ("a", "d", "w"):
            idx, lits = first[1], first[2:]
        else:
            lits = first[1:]
        ok = False
        if head == "o":
            ok = True  # an obligation: a hypothesis of the final theorem
        elif head == "a":
            ok = keys.implies(keys.key(assertions[idx], True), keys.target([keys.lit_key(l) for l in lits]))
        elif head == "d":
            keys.extend()
            ok = idx < len(nodes) and keys.implies(keys.defs[idx], keys.target([keys.lit_key(l) for l in lits]))
        elif head == "t":
            ok = keys.valid([keys.lit_key(l) for l in lits])
        elif head == "f":
            premises = [keys.kn[keys.neg(keys.lit_key(l))] for l in lits]
            ok = farkas_ok(premises, [int(c) for c in sections[1]])
        elif head == "s":
            premises = [keys.kn[keys.neg(keys.lit_key(l))] for l in lits]
            split = [i for i, p in enumerate(premises) if p[0] == "eq" and not p[2]]
            if len(split) == 1:
                i, t = split[0], premises[split[0]][1]
                below = list(premises); below[i] = norm_lt(t)            # t < 0
                above = list(premises); above[i] = norm_lt(lin_neg(t))   # t > 0
                ok = farkas_ok(below, [int(c) for c in sections[1]]) and farkas_ok(above, [int(c) for c in sections[2]])
        elif head == "c":
            truths = [keys.neg(keys.lit_key(l)) for l in lits]
            ok = any(congruence_ok(nodes, keys, [keys.kn[k] for k in truths], l, truths) for l in lits)
        elif head == "w":
            # the assertion idx is a node `arr SELECT STORE`: the clause is an axiom of that pair
            named = nodes[assertions[idx]] if 0 <= idx < len(assertions) and assertions[idx] < len(nodes) else None
            if named is not None and named[0] == "arr":
                truths = [keys.neg(keys.lit_key(l)) for l in lits]
                premises = [keys.kn[k] for k in truths]
                ok = any(store_ok(nodes, keys, premises, truths, named[1][0], named[1][1], l) for l in lits)
        elif head == "m":
            # a product step: the term node, then the product node of each term of the premise
            if not sections[1] or not all(NATURAL.fullmatch(x) for x in sections[1]):
                raise ValueError("product step without a term: " + line)  # as Z3Checker.parse
            named = [int(x) for x in sections[1]]
            if all(n < len(nodes) for n in named):
                keys.extend()
                literals = [keys.lit_key(l) for l in lits]
                ok = product_ok(nodes, keys, [keys.kn[keys.neg(k)] for k in literals],
                                [keys.kn[k] for k in literals], named[0], named[1:])
        elif head == "r":
            value = {}
            for l in lits:
                value[-l], value[l] = True, False
            ok = False
            for h in (int(x) for x in sections[1]):
                c = clauses.get(h)
                if c is None:
                    break
                open_lits = [l for l in c if value.get(l) is not False]
                if any(value.get(l) is True for l in c):
                    break
                if not open_lits:
                    ok = True
                    break
                if len(open_lits) != 1:
                    break
                value[open_lits[0]], value[-open_lits[0]] = True, False
        stats[(head, ok)] = stats.get((head, ok), 0) + 1
        if ok:
            clauses[cid] = lits
            if not lits:
                empty = True
    keys.extend()
    if keys.real_products:
        # a product with a factor that is not integer-valued: nothing of the certificate is
        # accepted. As Z3Checker.check counts: no step is looked at, all of them failed
        stats = Steps({(head, False): count for head, count in steps.items()})
        stats.refused = "a product with a factor that is not integer-valued"
        return False, stats
    return empty, stats


def main():
    import time
    t = time.time()
    empty, stats = check(open(sys.argv[1]).read())
    print("checked in %.1fs: empty clause %s; steps %s%s" % (time.time() - t, "derived" if empty else "NOT derived",
                                                               dict(sorted(stats.items())),
                                                               "; refused: " + stats.refused if stats.refused else ""))
    return empty


if __name__ == "__main__":
    # keys nest deeply (long binary chains); recurse on a big stack
    import threading
    sys.setrecursionlimit(1000000)
    threading.stack_size(1 << 29)
    result = []
    worker = threading.Thread(target=lambda: result.append(main()))
    worker.start()
    worker.join()
    sys.exit(0 if result and result[0] else 1)
