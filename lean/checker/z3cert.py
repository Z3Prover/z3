############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Normalizer: a Z3 clause log -> a certificate for the verified Lean checker.
############################################
"""Turn a Z3 clause log into a certificate for the verified Lean checker (lean/Z3Checker).

This program is not trusted: the checker verifies every step it writes. It reads the input
assertions (SMT-LIB, through the z3 Python API) and the sat.smt clause log (preferably trimmed),
and writes one line-based text certificate:

    z3cert 1
    n ID KIND ARG...          a node of the shared term/formula graph (see NODE KINDS)
    A NODE                    an input assertion, in order
    a ID ASSERTION LIT...     an input clause: the assertion implies the clause
    d ID NODE LIT...          a definitional clause of the arithmetic ite NODE (c ? a : b): its
                              definition (c -> ite = a) and (not c -> ite = b) implies the clause
    t ID LIT...               a tautology (Tseitin gate clauses, small Boolean lemmas)
    f ID LIT... ; C...        a linear-arithmetic lemma: the premises (the complements of the
                              literals) times the coefficients C sum to a contradiction
    s ID LIT... ; C... ; C... the same, split on the one premise that is a disequality t != 0:
                              the first vector refutes t < 0, the second t > 0 (over the
                              integers, t <= -1 and t >= 1)
    r ID LIT... ; HINT...     reverse unit propagation, the clauses HINT in propagation order
    o ID LIT... ; REASON      an obligation: the checker takes the clause as a hypothesis, and the
                              final theorem assumes that the assertions imply it
    x ID LIT... ; REASON      a step the normalizer could not justify (the checker rejects it)

A literal of node n is n + 1 (true) or -(n + 1) (false). Clause ids are those of earlier steps.

NODE KINDS: iv NAME, rv NAME, bv NAME, fi F A.. ; NAME, fr F A.. ; NAME, k Q, + A.., - A.., ~ A,
* Q A, T, F, ! A, & A.., | A.., => A B, <=> A B, xor A B, ite C A B, <= A B, < A B, >= A B, > A B,
= A B, distinct A..
(iv, rv: an integer or real variable; Q: a rational constant, written P or P/Q; fi, fr: the
application of the uninterpreted function number F, Int- or Real-valued, to the nodes A.., with
the function's name after ` ; ` for the reader. The checker gives an application a value that
depends on F and on the values of A.. only; one number F is one name and signature.)
"""
import argparse
import math
import sys
import time
from fractions import Fraction

import z3

import refcheck


class Graph:
    """Hash-consed nodes shared by the input and the log."""

    def __init__(self):
        self.nodes, self.index, self.sorts = [], {}, []
        self.functions, self.function_index = [], {}

    def node(self, kind, args, sort):
        key = (kind, tuple(args))
        found = self.index.get(key)
        if found is not None:
            return found
        self.nodes.append(key)
        self.sorts.append(sort)
        self.index[key] = len(self.nodes) - 1
        return len(self.nodes) - 1

    def application(self, name, params, sort, args):
        """Node of an uninterpreted function applied to the nodes args: kind fi or fr, the number
        of the function (one per name and signature), then args. It stays an application in the
        certificate, so that the checker's theorem is about the function."""
        if sort not in ("Int", "Real"):
            raise ValueError("unsupported sort of the function %s: %s" % (name, sort))
        for param in params:
            if not isinstance(param, str) or param not in VAR_KIND:
                raise ValueError("unsupported sort of an argument of %s: %s" % (name, param))
        if len(args) != len(params):
            raise ValueError("%s takes %d arguments, not %d" % (name, len(params), len(args)))
        signature = (name, tuple(params), sort)
        if signature not in self.function_index:
            self.function_index[signature] = len(self.functions)
            self.functions.append(name)
        return self.node("fi" if sort == "Int" else "fr", [self.function_index[signature]] + list(args), sort)


_Z3_KINDS = {
    z3.Z3_OP_TRUE: "T", z3.Z3_OP_FALSE: "F", z3.Z3_OP_NOT: "!", z3.Z3_OP_AND: "&", z3.Z3_OP_OR: "|",
    z3.Z3_OP_IMPLIES: "=>", z3.Z3_OP_XOR: "xor", z3.Z3_OP_ITE: "ite", z3.Z3_OP_LE: "<=", z3.Z3_OP_LT: "<",
    z3.Z3_OP_GE: ">=", z3.Z3_OP_GT: ">", z3.Z3_OP_EQ: "=", z3.Z3_OP_DISTINCT: "distinct", z3.Z3_OP_ADD: "+",
    z3.Z3_OP_SUB: "-", z3.Z3_OP_UMINUS: "~", z3.Z3_OP_IFF: "<=>",
}


def from_z3(graph, expr, memo):
    """Node of a z3 expression, iteratively (inputs nest deeply)."""
    stack = [(expr, False)]
    while stack:
        e, expanded = stack.pop()
        key = e.get_id()
        if key in memo:
            continue
        children = e.children()
        if not expanded:
            stack.append((e, True))
            stack.extend((c, False) for c in children if c.get_id() not in memo)
            continue
        sort = "Bool" if z3.is_bool(e) else ("Real" if z3.is_real(e) else "Int")
        if z3.is_int_value(e):
            memo[key] = graph.node("k", [Fraction(e.as_long())], sort)
        elif z3.is_rational_value(e):
            memo[key] = graph.node("k", [Fraction(e.numerator_as_long(), e.denominator_as_long())], sort)
        elif z3.is_const(e) and e.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            if not (z3.is_bool(e) or z3.is_int(e) or z3.is_real(e)):
                raise ValueError("unsupported sort: %s" % e.sort())
            memo[key] = graph.node(VAR_KIND[sort], [e.decl().name()], sort)
        elif e.decl().kind() == z3.Z3_OP_UNINTERPRETED:
            decl = e.decl()
            memo[key] = graph.application(decl.name(), [str(decl.domain(i)) for i in range(decl.arity())],
                                          str(decl.range()), [memo[c.get_id()] for c in children])
        elif e.decl().kind() == z3.Z3_OP_MUL:
            args = [memo[c.get_id()] for c in children]
            memo[key] = mul_node(graph, args, sort)
        elif e.decl().kind() == z3.Z3_OP_DIV:
            args = [memo[c.get_id()] for c in children]
            memo[key] = div_node(graph, args)
        elif e.decl().kind() in _Z3_KINDS:
            kind = _Z3_KINDS[e.decl().kind()]
            args = [memo[c.get_id()] for c in children]
            if kind == "=" and z3.is_bool(children[0]):
                kind = "<=>"
                if len(args) != 2:
                    raise ValueError("Bool equality of more than two arguments")
            memo[key] = graph.node(kind, args, sort)
        else:
            raise ValueError("unsupported operator: %s" % e.decl())
    return memo[expr.get_id()]


VAR_KIND = {"Bool": "bv", "Int": "iv", "Real": "rv"}


def numeral_of(graph, n):
    kind, args = graph.nodes[n]
    if kind == "k":
        return Fraction(args[0])
    if kind == "~":
        inner = numeral_of(graph, args[0])
        return None if inner is None else -inner
    return None


def mul_node(graph, args, sort):
    """Linear products only: all factors but one are numerals."""
    scale, rest = Fraction(1), []
    for a in args:
        value = numeral_of(graph, a)
        if value is None:
            rest.append(a)
        else:
            scale *= value
    if len(rest) > 1:
        raise ValueError("nonlinear product")
    if not rest:
        return graph.node("k", [scale], sort)
    return graph.node("*", [scale, rest[0]], sort)


def div_node(graph, args):
    """Real division by numerals only: a product with the inverse."""
    if len(args) != 2:
        raise ValueError("division of %d arguments" % len(args))
    d = numeral_of(graph, args[1])
    if d is None or d == 0:
        raise ValueError("division by a term that is not a nonzero numeral")
    return mul_node(graph, [args[0], graph.node("k", [1 / d], "Real")], "Real")


# --- the clause log ---------------------------------------------------------------------------

def sexpressions(text):
    tokens, stack, out = [], [[]], None
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif c == ";":
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif c == "(":
            stack.append([]); i += 1
        elif c == ")":
            done = stack.pop(); stack[-1].append(done); i += 1
        elif c == "|":
            j = text.index("|", i + 1)
            stack[-1].append(text[i + 1:j]); i = j + 1
        else:
            j = i
            while j < n and not text[j].isspace() and text[j] not in "()":
                j += 1
            stack[-1].append(text[i:j]); i = j
    return stack[0]


_LOG_KINDS = {"not": "!", "and": "&", "or": "|", "=>": "=>", "xor": "xor", "ite": "ite", "<=": "<=", "<": "<",
              ">=": ">=", ">": ">", "distinct": "distinct", "+": "+"}


class Log:
    def __init__(self, graph, text):
        self.graph, self.names, self.sorts, self.proofs, self.functions = graph, {}, {}, {}, {}
        self.commands = sexpressions(text)

    def term(self, s, declared=None):
        """Node of the log term s; declared is the sort the log gives it, when it is the body of a
        define-const."""
        g = self.graph
        if isinstance(s, str):
            if s in self.names:
                return self.names[s]
            if s.lstrip("-").isdigit():
                return g.node("k", [Fraction(s)], "Int")
            if s.lstrip("-").replace(".", "", 1).isdigit():
                return g.node("k", [Fraction(s)], "Real")
            if s in ("true", "false"):
                return g.node("T" if s == "true" else "F", [], "Bool")
            raise ValueError("unknown symbol in the log: %s" % s)
        head, args = s[0], [self.term(a) for a in s[1:]]
        signature = self.signature(head, s[1:], args, declared)
        if signature is not None:
            return g.application(head, *signature, args)
        sort = "Real" if any(g.sorts[a] == "Real" for a in args) else "Int"
        if head == "-" and len(args) == 1:
            value = numeral_of(g, args[0])
            return g.node("k", [-value], sort) if value is not None else g.node("~", args, sort)
        if head == "-":
            return g.node("-", args, sort)
        if head == "*":
            return mul_node(g, args, sort)
        if head == "/":
            return div_node(g, args)
        if head == "=":
            if len(args) != 2:
                raise ValueError("n-ary equality in the log")
            return g.node("<=>" if g.sorts[args[0]] == "Bool" else "=", args, "Bool")
        if head in _LOG_KINDS:
            kind = _LOG_KINDS[head]
            return g.node(kind, args, sort if kind == "+" else ("Bool" if kind != "ite" else g.sorts[args[1]]))
        raise ValueError("unsupported log operator: %s" % head)

    def signature(self, name, terms, args, sort):
        """The declared (parameter sorts, sort) of the function `name` applied to the log terms
        `terms` (nodes args), or None when no function of that name takes that many arguments.
        Overloads of one name with one arity are told apart by the sorts of the arguments, then
        by the sort the log declares for the application (None: not known)."""
        found = [f for f in self.functions.get(name, ()) if len(f[0]) == len(args)]
        if len(found) > 1:
            sorts = tuple(self.sort(t, a) for t, a in zip(terms, args))
            found = [f for f in found if f[0] == sorts and sort in (None, f[1])]
            if len(found) != 1:
                raise ValueError("ambiguous application of the overloaded function %s in the log" % name)
        return found[0] if found else None

    def sort(self, s, node):
        """The sort of the log term s, whose node is `node`. A name has the sort the log declared
        it with and a numeral the sort of its spelling: the graph has one node for 1 and 1.0, with
        the sort of whichever came first."""
        if isinstance(s, str):
            if s in self.sorts:
                return self.sorts[s]
            if s.lstrip("-").isdigit():
                return "Int"
            if s.lstrip("-").replace(".", "", 1).isdigit():
                return "Real"
        elif s[0] == "/":
            return "Real"
        elif s[0] in ("-", "+", "*"):
            return "Real" if any(self.sort(a, self.term(a)) == "Real" for a in s[1:]) else "Int"
        return self.graph.sorts[node]

    def literal(self, s):
        if isinstance(s, list) and s[0] == "not":
            return -self.literal(s[1])
        return self.term(s) + 1  # signed node id + 1, so node 0 has a sign

    def steps(self):
        """Yield (command, literals, hint, dependencies) for assume and infer."""
        for c in self.commands:
            head = c[0]
            if head == "declare-fun":
                name, params, sort = c[1], c[2], c[3]
                if sort == "Proof":
                    continue
                if params:
                    overloads = self.functions.setdefault(name, [])
                    if (tuple(params), sort) not in overloads:
                        overloads.append((tuple(params), sort))
                    continue
                if sort not in VAR_KIND:
                    raise ValueError("unsupported sort in the log: %s" % sort)
                self.names[name], self.sorts[name] = self.graph.node(VAR_KIND[sort], [name], sort), sort
            elif head == "define-const":
                name, sort, body = c[1], c[2], c[3]
                if sort == "Proof":
                    self.proofs[name] = body
                else:
                    self.names[name], self.sorts[name] = self.term(body, sort), sort
            elif head in ("assume", "infer", "del"):
                parts, hint, deps = list(c[1:]), None, None
                while parts and isinstance(parts[-1], str) and (parts[-1] in self.proofs or parts[-1] == "rup"):
                    p = parts.pop()
                    body = self.proofs.get(p, p)
                    if isinstance(body, list) and body[0] == "deps":
                        deps = [int(x) for x in body[1:]]
                    else:
                        hint = body
                yield head, [self.literal(p) for p in parts], hint, deps
            else:
                raise ValueError("unsupported log command: %s" % head)


# --- the normalizer -----------------------------------------------------------------------------

def strip(graph, lit):
    """(atom node, polarity) of a signed literal, through negations."""
    node, positive = abs(lit) - 1, lit > 0
    while graph.nodes[node][0] == "!":
        node, positive = graph.nodes[node][1][0], not positive
    return node, positive


class Normalizer:
    def __init__(self, graph, assertions, log):
        self.g, self.assertions, self.log = graph, assertions, log
        self.k = refcheck.Keys(self.graph_view())
        self.out, self.clauses, self.next_id = [], {}, 0
        self.by_dep = {}
        self.stats = {}

    def graph_view(self):
        return self.g.nodes

    def lit(self, signed):
        node, positive = strip(self.g, signed)
        return (node + 1) if positive else -(node + 1)

    def emit(self, kind, lits, extra="", prefix=""):
        cid = self.next_id
        self.next_id += 1
        self.out.append("%s %d %s%s%s" % (kind, cid, prefix, " ".join(map(str, lits)), extra))
        self.clauses[cid] = lits
        self.stats[kind] = self.stats.get(kind, 0) + 1
        return cid

    # assumed clauses
    def find_assertion(self, lits):
        keys = self.k.target([self.k.lit_key(l) for l in lits])
        for i in self.candidates(lits):
            if self.k.implies(self.k.key(self.assertions[i], True), keys):
                return i
        return None

    def candidates(self, lits):
        if not hasattr(self, "_occ"):
            self._occ = {}
            for i, a in enumerate(self.assertions):
                for leaf in self.k.leaves(a):
                    self._occ.setdefault(leaf, set()).add(i)
        found = None
        for l in lits:
            ids = set()
            for leaf in self.k.leaves(abs(l) - 1):
                ids |= self._occ.get(leaf, set())
            found = ids if found is None else (found | ids)
        return sorted(found) if found else range(len(self.assertions))

    # assumptions Z3 simplified in context: a disjunct of an input disjunction dropped as false
    def input_literals(self):
        """Key -> (signed literal, assertion) for every input node, and the top-level facts."""
        if hasattr(self, "_lit_of"):
            return
        self._lit_of, self._facts = {}, []
        for i, a in enumerate(self.assertions):
            stack, seen = [a], set()
            while stack:
                m = stack.pop()
                if m in seen:
                    continue
                seen.add(m)
                kind, args = self.g.nodes[m]
                if self.g.sorts[m] == "Bool":
                    for positive in (True, False):
                        try:
                            key = self.k.key(m, positive)
                        except ValueError:
                            continue
                        self._lit_of.setdefault(key, ((m + 1) if positive else -(m + 1), i))
                stack.extend(refcheck.children(kind, args))
            root = self.k.key(a, True)
            kn = self.k.kn
            for member in (kn[root][1] if kn[root][0] == "and" else (root,)):
                if kn[member][0] in ("le", "lt", "eq", "b") and member in self._lit_of:
                    self._facts.append((member, self._lit_of[member][0], i))

    def simplified_assumption(self, lits):
        self.input_literals()
        keys = [self.k.lit_key(l) for l in lits]
        target = set(keys)
        for i, a in enumerate(self.assertions):
            stack, seen = [self.k.key(a, True)], set()
            while stack:
                x = self.k.kn[stack.pop()]
                if x[0] not in ("and", "or") or x in seen:
                    continue
                if x[0] == "or" and target <= set(x[1]):
                    cid = self.drop_disjuncts(lits, keys, x, i)
                    if cid is not None:
                        return cid
                seen.add(x)
                stack.extend(x[1])
        return None

    def drop_disjuncts(self, lits, keys, disjunction, assertion):
        extra = [m for m in disjunction[1] if m not in set(keys)]
        if any(m not in self._lit_of for m in disjunction[1]):
            return None
        mark = (len(self.out), self.next_id, dict(self.clauses))
        refuted = []
        for m in extra:
            cid = self.refute(m)
            if cid is None:
                self.out[:], self.next_id, self.clauses = self.out[:mark[0]], mark[1], mark[2]
                return None
            refuted.append(cid)
        whole = [self._lit_of[m][0] for m in disjunction[1]]
        wid = self.emit("a", whole, prefix="%d " % assertion)
        self.index(wid)
        for c in refuted:
            self.index(c)
        h = propagate(self.clauses, lits, [wid] + refuted, self.occurrences)
        if h is None:
            self.out[:], self.next_id, self.clauses = self.out[:mark[0]], mark[1], mark[2]
            return None
        return self.emit("r", lits, " ; " + " ".join(map(str, h)))

    def refute(self, key):
        """Emit steps deriving the unit clause [not key] from input facts; its id, or None."""
        kn = self.k.kn
        lit = self._lit_of[key][0]
        members = kn[key][1] if kn[key][0] == "and" else (key,)
        for m in members:
            if kn[m][0] not in ("le", "lt", "eq") or m not in self._lit_of:
                continue
            facts = [f for f in self._facts if kn[f[0]][0] in ("le", "lt", "eq")]
            premises = [kn[m]] + [kn[f[0]] for f in facts]
            coeffs = farkas(premises)
            if coeffs is None:
                continue
            used = [f for f, c in zip(facts, coeffs[1:]) if c]
            fact_ids = []
            for key_f, lit_f, i in used:
                fid = self.emit("a", [lit_f], prefix="%d " % i)
                self.index(fid)
                fact_ids.append(fid)
            mlit = self._lit_of[m][0]
            lemma = [-mlit] + [-lit_f for _, lit_f, _ in used]
            lid = self.emit("f", lemma, " ; " + " ".join(map(str, [coeffs[0]] + [c for c in coeffs[1:] if c])))
            self.index(lid)
            hint = propagate(self.clauses, [-mlit], fact_ids + [lid], self.occurrences)
            uid = self.emit("r", [-mlit], " ; " + " ".join(map(str, hint)))
            self.index(uid)
            if m == key:
                return uid
            gate = self.emit("t", [-lit, mlit])
            self.index(gate)
            hint = propagate(self.clauses, [-lit], [gate, uid], self.occurrences)
            rid = self.emit("r", [-lit], " ; " + " ".join(map(str, hint)))
            return rid
        return None

    # theory lemmas
    def theory(self, lits):
        """Emit the lemma `lits` by Farkas (with a split) or as a tautology; return its id or None."""
        keys = [self.k.lit_key(l) for l in lits]
        if self.k.valid(keys):
            return self.emit("t", lits)
        premises = [self.k.kn[self.k.neg(key)] for key in keys]
        if not all(p[0] in ("le", "lt", "eq", "const") for p in premises):
            return None
        diseqs = [i for i, p in enumerate(premises) if p[0] == "eq" and not p[2]]
        if not diseqs:
            coeffs = farkas(premises)
            return None if coeffs is None else self.emit("f", lits, " ; " + " ".join(map(str, coeffs)))
        if len(diseqs) == 1:
            i = diseqs[0]
            t = premises[i][1]
            below = list(premises); below[i] = refcheck.norm_lt(t)                    # t < 0
            above = list(premises); above[i] = refcheck.norm_lt(refcheck.lin_neg(t))  # t > 0
            c1, c2 = farkas(below), farkas(above)
            if c1 is None or c2 is None:
                return None
            return self.emit("s", lits, " ; %s ; %s" % (" ".join(map(str, c1)), " ".join(map(str, c2))))
        return None

    # propositional lemmas the bounded tautology search misses
    CONNECTIVES = ("&", "|", "=>", "<=>", "xor", "ite", "T", "F")

    def gate_clauses(self, n):
        """Definitional clauses of connective node n over its children's literals."""
        kind, args = self.g.nodes[n]
        me = n + 1
        L = self.lit
        if kind == "T":
            return [[me]]
        if kind == "F":
            return [[-me]]
        if kind == "&":
            xs = [L(a + 1) for a in args]
            return [[-me, x] for x in xs] + [[me] + [-x for x in xs]]
        if kind == "|":
            xs = [L(a + 1) for a in args]
            return [[me, -x] for x in xs] + [[-me] + xs]
        if kind == "=>":
            a, b = L(args[0] + 1), L(args[1] + 1)
            return [[-me, -a, b], [me, a], [me, -b]]
        if kind == "<=>":
            a, b = L(args[0] + 1), L(args[1] + 1)
            return [[-me, -a, b], [-me, a, -b], [me, a, b], [me, -a, -b]]
        if kind == "xor":
            a, b = L(args[0] + 1), L(args[1] + 1)
            return [[-me, a, b], [-me, -a, -b], [me, -a, b], [me, a, -b]]
        if kind == "ite" and self.g.sorts[n] == "Bool":
            c, a, b = (L(x + 1) for x in args)
            return [[-me, -c, a], [-me, c, b], [me, -c, -a], [me, c, -b], [-me, a, b], [me, -a, -b]]
        return []

    def assertion_parts(self, assertion, lits, radius=None, wide=64):
        """The nodes to assume from an assertion: the assertion itself, or for a wide conjunction
        only the conjuncts connected to the clause `lits` through shared variables (each one an
        input clause the checker verifies cheaply; all the conjuncts' gate clauses would cost the
        tautology check quadratic time in the width), at most `radius` conjuncts away."""
        root = self.assertions[assertion]
        kind, args = self.g.nodes[root]
        if kind != "&" or len(args) <= wide:
            return [root]
        if not hasattr(self, "_parts"):
            self._parts = {}
        if assertion not in self._parts:
            by_leaf = {}
            for c in args:
                for leaf in self.k.leaves(c):
                    by_leaf.setdefault(leaf, []).append(c)
            self._parts[assertion] = by_leaf
        by_leaf = self._parts[assertion]
        seen_leaves, chosen, pending = set(), [], []
        for l in lits:
            pending.extend(self.k.leaves(abs(l) - 1))
        chosen_set, depth = set(), 0
        while pending and (radius is None or depth < radius):
            depth += 1
            frontier = []
            for leaf in pending:
                if leaf in seen_leaves:
                    continue
                seen_leaves.add(leaf)
                for c in by_leaf.get(leaf, ()):
                    if c not in chosen_set:
                        chosen_set.add(c)
                        chosen.append(c)
                        frontier.extend(self.k.leaves(c))
            pending = frontier
        return chosen or [root]

    def rup_from_assertions(self, lits, assertions):
        """The clause by unit propagation from the clauses so far and the given assertions, each
        assumed as a unit clause (`a` steps); its id, or None (nothing emitted)."""
        mark = (len(self.out), self.next_id, dict(self.clauses), {k: list(v) for k, v in self.occurrences.items()})
        units = []
        for i in assertions:
            units.append(self.emit("a", [self.lit(self.assertions[i] + 1)], prefix="%d " % i))
            self.index(units[-1])
        hint = self.rup_hint(lits, units)
        if hint is not None:
            return self.emit("r", lits, " ; " + " ".join(map(str, hint)))
        del self.out[mark[0]:]
        self.next_id, self.clauses, self.occurrences = mark[1:]
        return None

    def by_cases(self, lits, conflict_limit=5000, assertion=None, radius=None, theory=0):
        """Derive the propositional consequence `lits` from the gate clauses of its subformulas
        (tautology steps) and leaf equivalences, and, with `assertion`, from that input
        assertion as a unit clause: CDCL under the complement of `lits`, each learned clause
        (with `lits` added) a RUP step. Returns the id of the step for `lits`, or None."""
        if not hasattr(self, "_gate_ids"):
            self._gate_ids, self._leaf_of_key, self._leaf_ids, self._ite_ids = {}, {}, {}, {}
        if any(-l in lits for l in lits):
            return None
        mark = (len(self.out), self.next_id, dict(self.clauses), {k: list(v) for k, v in self.occurrences.items()},
                dict(self._gate_ids), dict(self._leaf_of_key), dict(self._leaf_ids), dict(self._ite_ids))

        def rollback():
            del self.out[mark[0]:]
            (self.next_id, self.clauses, self.occurrences, self._gate_ids, self._leaf_of_key, self._leaf_ids,
             self._ite_ids) = mark[1:]
            return None

        local = []
        cone, order, stack = set(), [], [abs(l) - 1 for l in lits]
        for a in ([] if assertion is None else assertion if isinstance(assertion, list) else [assertion]):
            for c in self.assertion_parts(a, lits, radius):
                stack.append(c)
                unit = [self.lit(c + 1)]
                if self.k.valid([self.k.lit_key(unit[0])]):
                    local.append(self.emit("t", unit))  # a conjunct that is a tautology by itself
                else:
                    local.append(self.emit("a", unit, prefix="%d " % a))
                self.index(local[-1])
        while stack:
            m = stack.pop()
            if m in cone:
                continue
            cone.add(m)
            order.append(m)
            kind, args = self.g.nodes[m]
            if kind == "!":
                stack.append(args[0])
            elif kind in self.CONNECTIVES and (kind != "ite" or self.g.sorts[m] == "Bool"):
                stack.extend(args)
            elif kind in ("=", "<=", "<", ">=", ">", "distinct"):
                # arithmetic ites under a comparison: their definitional clauses
                for a in args:
                    if self.g.nodes[a][0] == "ite" and self.g.sorts[a] != "Bool" and a not in self._ite_ids:
                        self._ite_ids[a] = self.ite_clauses(a)
                    if a in self._ite_ids:
                        local.extend(self._ite_ids[a][0])
                        stack.extend(self._ite_ids[a][1])
        for m in order:
            kind = self.g.nodes[m][0]
            if kind == "!" or self.g.sorts[m] != "Bool":
                continue
            if kind in self.CONNECTIVES:
                if m not in self._gate_ids:
                    ids = []
                    for c in self.gate_clauses(m):
                        c = list(dict.fromkeys(c))
                        if self.k.valid([self.k.lit_key(l) for l in c]):
                            ids.append(self.emit("t", c))
                            self.index(ids[-1])
                    self._gate_ids[m] = ids
                local.extend(self._gate_ids[m])
            else:
                # leaves with equal or complementary keys are the same variable
                if m not in self._leaf_ids:
                    ids, k = [], self.k.key(m, True)
                    for kk, sign in ((k, 1), (self.k.neg(k), -1)):
                        other = self._leaf_of_key.get(kk)
                        if other is not None and other != m:
                            for c in ([-(m + 1), sign * (other + 1)], [m + 1, -sign * (other + 1)]):
                                ids.append(self.emit("t", c))
                                self.index(ids[-1])
                            break
                    self._leaf_of_key.setdefault(k, m)
                    self._leaf_ids[m] = ids
                local.extend(self._leaf_ids[m])
        got = cdcl(self, list(lits), local, conflict_limit, theory)
        return rollback() if got is None else got

    def ite_clauses(self, n):
        """The definitional clauses of the arithmetic ite n = (c ? a : b), as `d` steps over the
        equality nodes (= n a) and (= n b): their ids, and the nodes they mention."""
        c, a, b = self.g.nodes[n][1]
        ea = self.g.node("=", [n, a], "Bool")
        eb = self.g.node("=", [n, b], "Bool")
        ids = []
        for lits in ([-(c + 1), ea + 1], [c + 1, eb + 1]):
            ids.append(self.emit("d", lits, prefix="%d " % n))
            self.index(ids[-1])
        return ids, [c, ea, eb]

    # unit propagation hints
    def rup_hint(self, lits, preferred):
        """Ordered antecedents deriving `lits` by unit propagation, trying `preferred` first."""
        for pool in (preferred, None):
            hint = propagate(self.clauses, lits, pool, self.occurrences)
            if hint is not None:
                return hint
        return None

    def run(self):
        self.occurrences = {}
        dep_ids = {}
        for head, raw, hint, deps in self.log.steps():
            lits = list(dict.fromkeys(self.lit(l) for l in raw))
            if head == "del":
                continue
            if head == "assume":
                i = self.find_assertion(lits)
                if i is not None:
                    cid = self.emit("a", lits, prefix="%d " % i)
                elif self.k.valid([self.k.lit_key(l) for l in lits]):
                    # true by its keys, whatever is asserted: `2x != 2y + 1` over the integers
                    cid = self.emit("t", lits)
                else:
                    cid = self.simplified_assumption(lits)
                    for i in (self.candidates(lits) if cid is None else ()):
                        for radius in (1, 2, 4, None):  # widen only when the derivation fails
                            cid = self.by_cases(lits, conflict_limit=2000, assertion=i, radius=radius)
                            if cid is not None:
                                break
                        if cid is not None:
                            break
                    together = list(self.candidates(lits))
                    if cid is None and len(together) <= 64:
                        cid = self.rup_from_assertions(lits, together)
                    if cid is None and 1 < len(together) <= 64:
                        # simplified against several assertions at once
                        cid = self.by_cases(lits, conflict_limit=2000, assertion=together)
                    for i in (self.candidates(lits) if cid is None else ()):
                        # simplified with arithmetic: the search with Farkas lemmas as theory conflicts
                        cid = self.by_cases(lits, conflict_limit=500, assertion=i, theory=50)
                        if cid is not None:
                            break
                    if cid is None:
                        # Simplified by Z3 in a context the log does not record: an obligation,
                        # proved outside the checker (the hybrid route).
                        cid = self.emit("o", lits, " ; input clause not structurally implied")
            else:
                cid = self.infer(lits, hint, deps, dep_ids)
            self.index(cid)
            if deps:
                dep_ids[deps[0]] = cid
            if not lits and not self.out[-1].startswith("x "):
                return True
        return False

    def index(self, cid):
        for l in self.clauses[cid]:
            self.occurrences.setdefault(-l, []).append(cid)

    def infer(self, lits, hint, deps, dep_ids):
        preferred = [dep_ids[d] for d in (deps[1:] if deps else []) if d in dep_ids]
        name = hint[0] if isinstance(hint, list) else hint
        if name in (None, "rup"):
            h = self.rup_hint(lits, preferred)
            return self.fail(lits, "unit propagation found no conflict") if h is None else \
                self.emit("r", lits, " ; " + " ".join(map(str, h)))
        premises = [p for p in hint_literals(self.log, hint)]
        lemma = list(dict.fromkeys([-self.lit(p) for p in premises]))
        got = self.theory(lits)  # the logged clause itself, when it is the whole lemma
        if got is not None:
            return got
        got = self.theory(lemma) if premises and sorted(lemma) != sorted(lits) else None
        if got is None and name == "tseitin":
            got = self.by_cases(lits)
            if got is not None:
                return got
            if premises and sorted(lemma) != sorted(lits):
                got = self.by_cases(lemma)
            if got is None:  # with Farkas lemmas as theory conflicts
                got = self.by_cases(lits, conflict_limit=500, theory=50)
                if got is not None:
                    return got
        if got is None:
            return self.fail(lits, "%s lemma not justified" % name)
        self.index(got)
        h = self.rup_hint(lits, [got] + preferred)
        return self.fail(lits, "clause does not follow from its %s lemma" % name) if h is None else \
            self.emit("r", lits, " ; " + " ".join(map(str, h)))

    def fail(self, lits, reason):
        self.stats.setdefault("fail_reasons", {}).setdefault(reason, 0)
        self.stats["fail_reasons"][reason] += 1
        return self.emit("x", lits, " ; " + reason)


def cdcl(norm, target, local, conflict_limit, theory_limit=0):
    """CDCL over the clauses `local` of the normalizer, under the complement of `target`. Each
    learned clause, with `target` added, is emitted as a RUP step whose hint is its resolution
    chain in trail order; the last step is `target` itself. Returns its id, or None."""
    clauses = {cid: norm.clauses[cid] for cid in local}
    occ = {}
    for cid, c in clauses.items():
        for l in c:
            occ.setdefault(l, []).append(cid)
    variables = sorted({abs(l) for c in clauses.values() for l in c})
    value, level, reason, trail, lims = {}, {}, {}, [], []
    activity, bump = dict.fromkeys(variables, 0.0), [1.0]
    qhead = [0]

    def val(l):
        v = value.get(abs(l))
        return None if v is None else v == (l > 0)

    def assign(l, r):
        value[abs(l)], level[abs(l)], reason[abs(l)] = l > 0, len(lims), r
        trail.append(l)

    def propagate_local():
        while qhead[0] < len(trail):
            l = trail[qhead[0]]
            qhead[0] += 1
            for cid in occ.get(-l, ()):
                open_lit, n = None, 0
                for x in clauses[cid]:
                    v = val(x)
                    if v is True:
                        n = 2
                        break
                    if v is None:
                        n += 1
                        open_lit = x
                        if n > 1:
                            break
                if n == 0:
                    return cid
                if n == 1:
                    assign(open_lit, cid)
        return None

    def level0_reasons(seed_clauses):
        """Reasons of the level-0 implied variables the clauses depend on, in trail order."""
        need, pending = set(), [x for c in seed_clauses for x in clauses[c]]
        while pending:
            v = abs(pending.pop())
            if level.get(v) == 0 and reason.get(v) is not None and v not in need:
                need.add(v)
                pending.extend(clauses[reason[v]])
        return [reason[abs(l)] for l in trail if abs(l) in need]

    def emit(lits, chain):
        cid = norm.emit("r", lits, " ; " + " ".join(map(str, level0_reasons(chain) + chain)))
        norm.index(cid)
        clauses[cid] = lits
        for l in lits:
            occ.setdefault(l, []).append(cid)
        return cid

    for l in target:
        assign(-l, None)
    for cid, c in list(clauses.items()):
        if len(c) == 1 and val(c[0]) is None:
            assign(c[0], cid)
        elif all(val(x) is False for x in c):
            return emit(target, [cid])
    def theory_conflict():
        """A Farkas lemma refuting the arithmetic literals of the current model, emitted and added
        to the clauses (all its literals false now); its id, or None if they are consistent."""
        kn = norm.k.kn
        true_lits = []
        for v, b in value.items():
            l = v if b else -v
            key = norm.k.lit_key(l)
            if kn[key][0] in ("le", "lt", "eq"):
                true_lits.append((l, kn[key]))
        plain = [(l, p) for l, p in true_lits if not (p[0] == "eq" and not p[2])]
        diseqs = [(l, p) for l, p in true_lits if p[0] == "eq" and not p[2]]
        core = None
        coeffs = farkas([p for _, p in plain]) if plain else None
        if coeffs is not None:
            core = [l for (l, _), c in zip(plain, coeffs) if c]
        else:
            for l, p in diseqs:
                t = p[1]
                ps = [q for _, q in plain]
                c1 = farkas(ps + [refcheck.norm_lt(t)])
                c2 = farkas(ps + [refcheck.norm_lt(refcheck.lin_neg(t))]) if c1 is not None else None
                if c1 is not None and c2 is not None:
                    core = [x for (x, _), a, b in zip(plain, c1, c2) if a or b] + [l]
                    break
        if core is None:
            return None
        lemma = [-l for l in core]
        cid = norm.theory(lemma)
        if cid is None:
            return None
        norm.index(cid)
        clauses[cid] = lemma
        for l in lemma:
            occ.setdefault(l, []).append(cid)
        return cid

    conflicts = 0
    while True:
        confl = propagate_local()
        if confl is None and len(value) == len(variables):
            if theory_limit <= 0:
                return None
            theory_limit -= 1
            confl = theory_conflict()
            if confl is None:
                return None
            # the lemma's literals may all be below the current level: backjump to the highest
            top = max(level[abs(x)] for x in clauses[confl])
            if top < len(lims):
                while trail and level[abs(trail[-1])] > top:
                    v = abs(trail.pop())
                    del value[v], level[v], reason[v]
                del lims[top:]
                qhead[0] = len(trail)
        if confl is not None:
            if not lims:
                return emit(target, [confl])
            conflicts += 1
            if conflicts > conflict_limit:
                return None
            # first unique implication point
            seen, learnt, chain, counter, cur = set(), [], [], 0, len(lims)
            cl, p, idx = confl, None, len(trail) - 1
            while True:
                chain.append(cl)
                for x in clauses[cl]:
                    v = abs(x)
                    if (p is not None and x == p) or v in seen or level[v] == 0:
                        continue
                    seen.add(v)
                    activity[v] += bump[0]
                    if level[v] == cur:
                        counter += 1
                    else:
                        learnt.append(x)
                while abs(trail[idx]) not in seen:
                    idx -= 1
                p = trail[idx]
                idx -= 1
                counter -= 1
                if counter == 0:
                    break
                cl = reason[abs(p)]
            bump[0] *= 1.05
            learnt = [-p] + learnt
            chain.reverse()
            cid = emit(learnt + target, chain)
            back = max((level[abs(x)] for x in learnt[1:]), default=0)
            while trail and level[abs(trail[-1])] > back:
                v = abs(trail.pop())
                del value[v], level[v], reason[v]
            del lims[back:]
            qhead[0] = len(trail)
            assign(-p, cid)
            continue
        free = [v for v in variables if v not in value]
        v = max(free, key=lambda x: activity[x])
        lims.append(len(trail))
        assign(-v, None)


def hint_literals(log, hint):
    """The premise literals of a theory hint (coefficients and annotations dropped)."""
    name, args = hint[0], hint[1:]
    if name in ("farkas", "bound", "implied-eq", "cut"):
        args = [args[i + 1] for i in range(0, len(args), 2)]
    out = []
    for a in args:
        body = log.proofs.get(a) if isinstance(a, str) else None
        if isinstance(body, list) and body[0] in ("cc", "comm"):
            continue
        out.append(log.literal(a))
    return out


def propagate(clauses, lits, pool, occurrences, values=None):
    """Unit propagation from the complement of `lits`; returns the clauses used, in order, or None.

    pool restricts the clauses (None: all). Every clause listed is unit or conflicting when reached.
    On no conflict, `values` (a dict, if given) receives the literals propagation made true.
    """
    value = {}
    for l in lits:
        value[-l] = True
        value[l] = False
    reason, order = {}, []
    candidates = list(pool) if pool is not None else None
    queue = [-l for l in lits]
    conflict = None

    def visit(cid):
        nonlocal conflict
        open_lit = None
        for l in clauses[cid]:
            v = value.get(l)
            if v is True:
                return False
            if v is None:
                if open_lit is not None and open_lit != l:
                    return False
                open_lit = l
        if open_lit is None:
            conflict = cid
            return True
        value[open_lit], value[-open_lit] = True, False
        reason[open_lit] = cid
        order.append(cid)
        queue.append(open_lit)
        return False

    if candidates is not None:
        changed = True
        while changed and conflict is None:
            changed = False
            for cid in candidates:
                if cid in clauses and all(value.get(l) is not True for l in clauses[cid]):
                    before = len(order)
                    if visit(cid):
                        break
                    changed = changed or len(order) > before
    else:
        for cid, c in clauses.items():
            if len(c) <= 1 and visit(cid):
                break
        while conflict is None and queue:
            l = queue.pop()
            for cid in occurrences.get(l, ()):  # clauses containing -l
                if visit(cid):
                    break
    if conflict is None:
        if values is not None:
            values.update((l, True) for l, v in value.items() if v)
        return None
    # Keep the clauses the conflict depends on, in propagation order.
    needed, pending = {conflict}, [conflict]
    while pending:
        for l in clauses[pending.pop()]:
            r = reason.get(-l)
            if r is not None and r not in needed:
                needed.add(r); pending.append(r)
    return [cid for cid in order if cid in needed] + [conflict]


def farkas(premises):
    """Nonnegative integer multipliers (any sign on equalities) that sum the premises t_i <= 0,
    t_i < 0 and t_i = 0 to a contradiction (no variable left, and a positive constant, or zero with
    a strict premise used), or None. Exact rational LP through z3."""
    variables = sorted({v for p in premises if p[0] != "const" for v, _ in p[1][0]})
    for i, p in enumerate(premises):  # a false constant premise alone suffices
        if p[0] == "const" and not p[1]:
            return [1 if j == i else 0 for j in range(len(premises))]
    strict = [i for i, p in enumerate(premises) if p[0] == "lt"]
    for use_strict in ([False, True] if strict else [False]):
        s = z3.Solver()
        ys = [z3.Real("y%d" % i) for i in range(len(premises))]
        for y, p in zip(ys, premises):
            if p[0] in ("le", "lt"):
                s.add(y >= 0)
            elif p[0] == "const":
                s.add(y == 0)
        for v in variables:
            s.add(z3.Sum([y * dict(p[1][0]).get(v, 0) for y, p in zip(ys, premises) if p[0] != "const"] or [z3.RealVal(0)]) == 0)
        const = z3.Sum([y * p[1][1] for y, p in zip(ys, premises) if p[0] != "const"] or [z3.RealVal(0)])
        if use_strict:
            s.add(const >= 0, z3.Sum([ys[i] for i in strict]) >= 1)
        else:
            s.add(const >= 1)
        if s.check() != z3.sat:
            continue
        m = s.model()
        values = [Fraction(str(m.eval(y, model_completion=True).as_fraction())) for y in ys]
        scale = 1
        for v in values:
            scale = scale * v.denominator // math.gcd(scale, v.denominator)
        return [int(v * scale) for v in values]
    return None


def certificate(source, log_text):
    graph = Graph()
    context = z3.Context()
    sys.setrecursionlimit(100000)
    import proof_certificate
    commands, _, _ = proof_certificate.query_snapshot(source, None)
    parsed = z3.parse_smt2_string(commands, ctx=context)
    memo = {}
    assertions = [from_z3(graph, a, memo) for a in parsed]
    log = Log(graph, log_text)
    norm = Normalizer(graph, assertions, log)
    done = norm.run()
    lines = ["z3cert 1"]
    for i, (kind, args) in enumerate(graph.nodes):
        line = "n %d %s %s" % (i, kind, " ".join(map(str, args))) if args else "n %d %s" % (i, kind)
        if kind in refcheck.APPLICATIONS:
            line += " ; " + " ".join(graph.functions[args[0]].split())
        lines.append(line)
    lines.extend("A %d" % a for a in assertions)
    lines.extend(norm.out)
    stats = {}
    for line in norm.out:
        stats[line[0]] = stats.get(line[0], 0) + 1
    if "fail_reasons" in norm.stats:
        stats["fail_reasons"] = norm.stats["fail_reasons"]
    return "\n".join(lines) + "\n", stats, done


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("input")
    p.add_argument("log")
    p.add_argument("out")
    a = p.parse_args()
    t = time.time()
    text, stats, done = certificate(open(a.input, encoding="utf-8").read(), open(a.log, encoding="utf-8").read())
    open(a.out, "w").write(text)
    state = "NOT derived" if not done else ("emitted, resting on %d unjustified steps" % stats["x"]
                                             if stats.get("x") else "derived")
    print("normalized in %.1fs: %d bytes, steps %s, empty clause %s" % (time.time() - t, len(text), stats, state))


if __name__ == "__main__":
    main()
