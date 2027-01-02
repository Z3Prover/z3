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
    A NODE                    an input assertion, in order; after them what the reading of arrays
                              adds: the `arr` nodes and the instances of extensionality (below)
    a ID ASSERTION LIT...     an input clause: the assertion implies the clause
    d ID NODE LIT...          a definitional clause of the arithmetic ite NODE (c ? a : b): its
                              definition (c -> ite = a) and (not c -> ite = b) implies the clause;
                              or of the quotient NODE (div A K): its definition K * NODE <= A and
                              A <= K * NODE + |K| - 1 implies the clause
    t ID LIT...               a tautology (Tseitin gate clauses, small Boolean lemmas)
    f ID LIT... ; C...        a linear-arithmetic lemma: the premises (the complements of the
                              literals) times the coefficients C sum to a contradiction
    s ID LIT... ; C... ; C... the same, split on the one premise that is a disequality t != 0:
                              the first vector refutes t < 0, the second t > 0 (over the
                              integers, t <= -1 and t >= 1)
    r ID LIT... ; HINT...     reverse unit propagation, the clauses HINT in propagation order
    c ID LIT...               congruence: one LIT is the positive literal of a node (= A B), A and
                              B applications of one function number F, both fi or both fr, to as
                              many arguments; each pair of arguments is one node twice, or two
                              linear terms whose equality is a premise (the complement of
                              another LIT) up to the key: (= x y), (= y x), (= (+ x 1) (+ y 1)),
                              or two formulas other than ite with one truth value: one key
                              ((= x y) and (= y x)), or both true by the premises (each a
                              premise or the constant), or both false
    w ID ASSERTION LIT...     a read-over-write axiom of arrays: the assertion is a node
                              `arr SEL STO`, and one LIT is the positive literal of a node
                              (= X Y), in either order, X = SEL [S, J..] a read of S = STO [A,
                              I.., V], and either every J is the I at its place and Y is V (as
                              a congruence step compares arguments; an Int-valued read needs an
                              integer-valued Y), or Y = SEL [A, J..] and for some place the
                              disequality of I and J is true by its key (two numerals) or is a
                              premise (the complement of another LIT)
    m ID LIT... ; T W...      a product: an equality P = 0 that is a premise (the complement of
                              a LIT), multiplied by the term node T, is a LIT up to the key:
                              P * T = 0, where for each term C * A of P, in the order of its
                              key, the next W is the node of A * T (the factors of W are those
                              of A and those of T, in any order; a node that is no prod is its
                              own one factor), and the constant of P is multiplied by the
                              linear form of T. (not (= x 2)) or (= (* x y) (* 2 y)): T is y
                              and W the node of (* x y)
    o ID LIT... ; REASON      an obligation: the checker takes the clause as a hypothesis, and the
                              final theorem assumes that the assertions imply it
    x ID LIT... ; REASON      a step the normalizer could not justify (the checker rejects it)

A literal of node n is n + 1 (true) or -(n + 1) (false). Clause ids are those of earlier steps.

NODE KINDS: iv NAME, iv NAME SORT, rv NAME, bv NAME, bv NAME (_ BitVec W) BIT, fi F A.. ; NAME, fr F A.. ; NAME,
fb F A.. ; NAME, k Q,
+ A.., - A.., ~ A, * Q A, prod A B.., div A K, mod A K D, T, F, ! A, & A.., | A.., => A B, <=> A B, xor A B,
ite C A B, <= A B, < A B, >= A B, > A B, = A B, distinct A.., arr SEL STO
(iv, rv: an integer or real variable; Q: a rational constant, written P or P/Q; fi, fr, fb: the
application of the uninterpreted function number F, Int-, Real- or Bool-valued, to the nodes A.., with
the function's name after ` ; ` for the reader. The checker gives an application a value that
depends on F and on the values of A.. only; one number F is one name and signature, and the
checker refuses a certificate that gives one number two names. An fb node is a formula, true
when the function returns 1, with no linear form. iv NAME SORT: the constant NAME
of the uninterpreted sort SORT, a node for each name and sort. The checker has no sorts and
reads no text after iv: an element of a sort is an integer variable to it, and a function to a
sort is integer-valued (fi). Only =, distinct, ite and uninterpreted functions take an element,
so an input with a model has one in which the elements are integers. Each bit of a one- or
two-bit vector constant is a Boolean variable of its own: bit2bool reads the indexed bit,
and equality conjoins the equivalences of the corresponding bits. An array sort is read as
such a sort, one for each array sort, with the parts of the sort after the name (iv A (Array Int
Int)), and (select A I..) as the application of a function `select` of that sort of which
nothing is known (fi or fr): the arrays of a model are functions and its select applies them,
so the model is one of this reading. (store A I.. V) is the application of a function `store`
of that sort (fi: an array is an element). For each array sort with a store the graph has the
node `arr SEL STO`, SEL and STO the numbers of the sort's select and store, and the certificate
asserts it after the input's assertions: the formula that the two functions satisfy the
read-over-write axioms, (select (store a i v) i) = v and (select (store a i v) j) = (select a
j) for j other than i. It is true of the arrays of a model, so asserting it is part of the
reading, as the node of an input assertion is; what follows from it is the checker's to decide
(the `w` step). ((_ array-ext I) A B), Z3's name for the index number I of an index tuple at
which the arrays A and B differ if they are not equal, is the application of a function of
that array sort and place (fi or fr), and for two array terms of the input the certificate may
assert the instance (or (= A B) (not (= (select A K..) (select B K..)))), K.. the terms of A
and B in this order: extensionality, of which the checker has no rule. It is true of the
arrays of a model with the terms K as Z3 documents them (Z3_OP_ARRAY_EXT) and as the core
that writes the clause log takes them, so it is part of the reading too, and an `a` step
derives the lemma Z3 logs from it. (Z3's default solver leaves a term K that an input states
free until it decides whether A and B differ, and may answer sat where this reading has no
model: lean/Z3Checker/README.md.) Only for terms of the input: a clause log is not
trusted and its terms are not sort-checked, and an instance over (store A 1/2 5), A an array
over Int, contradicts read-over-write. No other array operator is read: an input with a
constant array, map or a lambda is refused, and so is one over arrays with Bool elements.
div, mod: the integer quotient
and remainder of the node A by the integer K, which is not 0: SMT-LIB's div and mod by a
numeral, Euclidean division, so A = K * (div A K) + (mod A K) and 0 <= (mod A K) < |K|. D is
the node `div A K`: the checker reads the remainder as A - K * D after checking that D is that
node, and as a term it knows nothing about otherwise.
prod: the product of the term nodes A B.., two or more, each integer-valued: a product of Int
terms, valued by the product of the values of its factors and an integer term of its own in
the linear forms. The factors are sorted by node, with no numeral, no scaled term and no
product among them (`mul_node`), so that the ways Z3 writes one product are one node. Nothing
relates the node to its factors but the `m` step. A product with a factor that is not
integer-valued is no node: the checker refuses a certificate that has one, and this program
an input or a log with a product of Real terms. The checker's theorem is about rational values
of the Real terms, which is enough for linear constraints only.)
"""
import argparse
import heapq
import math
import re
import sys
import time
from collections import Counter
from fractions import Fraction

import z3
from z3 import z3core as core

import refcheck


class Graph:
    """Hash-consed nodes shared by the input and the log."""

    def __init__(self):
        self.nodes, self.index, self.sorts = [], {}, []
        self.functions, self.function_index = [], {}
        self.quotients = False  # whether there is a div node
        self.products = set()  # the prod nodes
        self.usorts = {}  # the uninterpreted sorts by name: the z3 sort of the input, None for the log's
        self.arrays = set()  # the array sorts: tuples ("Array", index sort.., value sort)
        self.printed = set()  # how z3 prints the array sorts of the input
        self.read = {}  # the array sorts of the input by z3's id: (the z3 sort, its tuple)
        self.declared = {}  # the functions of the input by z3's id: (the z3 one, (name, parameter sorts, sort))
        self.axioms = {}  # the array sorts with a store: (select number, store number, the `arr` node)
        # the numbers of the functions `(_ array-ext I)` of the array sorts (the place I of an index
        # term is never asked for: an instance has its own terms, each made at its place)
        self.indices = set()
        # the nodes asserted after the input's assertions, in the order they were made, each with
        # its place: the `arr` nodes (store) and the instances of extensionality (extensionality)
        self.added = {}
        self.input = 0  # the nodes below this number are those of the input's terms (from_z3)

    def uninterpreted(self, name, sort=None):
        """Note the uninterpreted sort `name` (sort: the z3 sort, for a sort of the input) and
        return the name. One name is one sort here. Z3 gives the instances of a parametric sort
        one name ((P Int) and (P Real) are both P), and nothing over a sort that takes parameters
        is read: a sort of the input whose name another sort of the input has is refused, and a
        name of the checker's own sorts, were Z3 to accept it, too."""
        if name in VAR_KIND or name == "Proof":
            raise ValueError("unsupported sort: an uninterpreted sort named %s" % name)
        if name in self.printed:
            raise ValueError("unsupported sort: %s is the name of two sorts" % name)
        known = self.usorts.setdefault(name, sort)
        if sort is not None and known is not None and not z3.eq(known, sort):
            raise ValueError("unsupported sort: %s is the name of two sorts" % name)
        if sort is not None:
            self.usorts[name] = sort
        return name

    def array(self, indices, value, printed=None):
        """Note the array sort from the sorts `indices` to the sort `value` (sorts of this graph)
        and return it: the tuple ("Array", index.., value). An array sort is read as a sort of
        its own, known only through its `select` and its `store` (see there). It is a tuple of
        its parts and an uninterpreted sort is a string, so no name an input may give a sort
        (`(Array Int Int)`) is an array sort, and two array sorts are one tuple only when their
        parts are the same sorts in the same places. printed: how z3 prints a sort of the input,
        `Array(Int, Int)`; a declared sort of that name beside the array sort stays refused, as
        it was before arrays were read."""
        parts = tuple(indices) + (value,)
        if not indices or not all(self.known(part) for part in parts):
            raise ValueError("unsupported sort: an array over %s" % " ".join(map(sort_text, parts)))
        if printed is not None:
            if printed in self.usorts:
                raise ValueError("unsupported sort: %s is the name of two sorts" % printed)
            self.printed.add(printed)
        self.arrays.add(("Array",) + parts)
        return ("Array",) + parts

    def known(self, sort):
        """Whether `sort` is a sort of this graph: Bool, Int, Real, a noted uninterpreted sort
        (a string) or a noted array sort (a tuple)."""
        if isinstance(sort, tuple):
            return sort in self.arrays
        return isinstance(sort, str) and (sort in VAR_KIND or sort in self.usorts)

    def element(self, name, sort):
        """Node of the constant `name` of the uninterpreted sort `sort`: a variable of its own,
        one for each name and sort (SMT-LIB lets one name be a constant of several sorts, and of
        a sort and Int). The checker has no sorts: it reads the node as an integer variable (kind
        iv, the sort after the name for the reader), which is enough for a refutation, since a
        model over a sort gives one over the integers (lean/Z3Checker/README.md). `sort` may be
        an array sort, which is read as a sort of its own (see `array`)."""
        return self.node("iv", [name, sort], sort)

    def constant(self, name, sort):
        if sort in BV_WIDTHS:
            # Keep each bit separate from the other bits and from same-named Bool constants.
            return tuple(self.node("bv", [name, sort, i], "Bool") for i in range(BV_WIDTHS[sort]))
        if sort in VAR_KIND:
            return self.node(VAR_KIND[sort], [name], sort)
        return self.element(name, sort)

    def bit_vector_equality(self, left, right):
        """Boolean node for equality of vectors already checked to have the same width."""
        bits = [self.node("<=>", [a, b], "Bool") for a, b in zip(left, right)]
        return bits[0] if len(bits) == 1 else self.node("&", bits, "Bool")

    def node(self, kind, args, sort):
        key = (kind, tuple(args))
        found = self.index.get(key)
        if found is not None:
            return found
        self.nodes.append(key)
        self.sorts.append(sort)
        self.index[key] = len(self.nodes) - 1
        return len(self.nodes) - 1

    def select(self, args):
        """Node of (select A I..), A of an array sort with as many index sorts as there are
        nodes I: the application of a function `select` of that array sort, from the array sort
        and its index sorts to its value sort, of which nothing is known. The arrays of a model
        of the input are functions and its `select` applies them, which is one way to read a
        sort and a function over it: an input with a model has a model of this reading. That
        holds beside `store` (see `store`); constant arrays and the other array operators are
        not read (from_z3 and Log.term refuse them)."""
        array = self.sorts[args[0]] if args else None
        if not isinstance(array, tuple) or len(array) != len(args) + 1:
            raise ValueError("unsupported select of %d arguments" % len(args))
        return self.application("select", *self.reads(array), args, builtin=True)

    @staticmethod
    def reads(array):
        """The (parameter sorts, sort) of the `select` of the array sort `array`: the one place
        that says which function reads a sort, for a select node and for the pair of an `arr`
        node (`store`)."""
        return (array,) + array[1:-1], array[-1]

    def store(self, args):
        """Node of (store A I.. V), A of an array sort with as many index sorts as there are
        nodes I: the application of a function `store` of that array sort, from the array sort,
        its index sorts and its value sort to the array sort (an element of a sort: fi). The
        first store of an array sort adds the node `arr SEL STO` for the sort (`axioms`), which
        the certificate asserts: the sort's `select` and `store` satisfy the two read-over-write
        axioms. That is true of the arrays of a model of the input, which are functions with
        `store` writing one cell, so the model is one of this reading; and it is all that is
        said of `store`. Arrays with Bool elements are refused: an application has a number
        for its value, and the checker's axioms are about the number written."""
        array = self.sorts[args[0]] if args else None
        if not isinstance(array, tuple) or len(array) != len(args):
            raise ValueError("unsupported store of %d arguments" % len(args))
        if array[-1] == "Bool":
            raise ValueError("unsupported sort of the elements of a store: Bool")
        node = self.application("store", (array,) + array[1:], array, args, builtin=True)
        if array not in self.axioms:
            numbers = self.function("select", *self.reads(array), builtin=True), self.nodes[node][1][0]
            self.axioms[array] = numbers + (self.node("arr", list(numbers), "Bool"),)
            self.added[self.axioms[array][2]] = len(self.added)
        return node

    def ext(self, place, args):
        """Node of ((_ array-ext PLACE) A B), A and B of one array sort with more than PLACE
        index sorts: Z3's name for the index number PLACE of an index tuple at which A and B
        differ if they are not equal. It is the application of a function of that array sort
        and place, of its own kind as `select` and `store` are (builtin: no declared function,
        whatever an input names `(_ array-ext 0)`), from two arrays to the index sort. Of the
        function nothing is said but the instances that `extensionality` makes. The two orders
        of A and B are two nodes (to Z3 they are one index; nothing here rests on that)."""
        array = self.sorts[args[0]] if len(args) == 2 else None
        if not isinstance(array, tuple) or self.sorts[args[1]] != array or not 0 <= place < len(array) - 2:
            raise ValueError("unsupported array-ext %d of %d arguments" % (place, len(args)))
        node = self.application("(_ array-ext %d)" % place, (array, array), array[1 + place], args, builtin=True)
        self.indices.add(self.nodes[node][1][0])
        return node

    def extensionality(self, a, b):
        """The instance of extensionality for the nodes A and B, two array terms of the input of
        one sort, made here from the two nodes alone and asserted by the certificate after the
        input's assertions: (the node, its place among `added`, the node (= A B), the node of
        the equality of the two reads); None for any other two nodes. The instance is

            (or (= A B) (not (= (select A K..) (select B K..))))    K = ((_ array-ext 0) A B), ..

        with the index terms of this pair in this order, one for each place. It is true of the
        arrays of a model: two functions that are not equal differ at an index tuple, and that
        tuple is what the terms K are by Z3's documentation (Z3_OP_ARRAY_EXT) and to the core
        that writes the clause log. An input that states them is read with that meaning, which
        is not always the default solver's: it leaves a stated term free until it decides
        whether A and B differ, and answers sat on (= (select A 0) 1), (= (select B 0) 2),
        (= (select A K) (select B K)), which has no model as read here. For any other input a
        model is extended by such a function. So asserting it is part of the reading, as `arr
        SEL STO` is, and loses no model of the input (lean/Z3Checker/README.md); what follows
        from it is the checker's to decide (an `a` step). Which pairs to take is the
        normalizer's choice, from a log that is not trusted, so what is true of every pair it
        may ask for has to be seen here:

        - only terms of the input (`input`). Z3 has checked their sorts, so each is an array of
          a model. A term of the log may be (store A 1/2 5) with A an array over Int (the graph
          compares no sorts: 1 and 1.0 are one node): read-over-write, which the checker has at
          every index, makes it another element than A that reads as A does at every integer,
          and the instance for the two is false. (Z3 does parse (store A 0.5 5) in an input, as
          (store A (to_int 0.5) 5). `from_z3` refuses `to_int`: treating it as its argument
          would make the store at 1/2 a term of the input. Erasing `to_real` is safe here
          because it preserves the numeric value and cannot be used as an Int index);
        - only instances, never an axiom for all arrays of a sort: that two elements with the
          same reads at every index tuple are one contradicts read-over-write in the same way,
          at index lists of another length."""
        array = self.sorts[a]
        if not isinstance(array, tuple) or self.sorts[b] != array or max(a, b) >= self.input:
            return None
        indices = [self.ext(place, [a, b]) for place in range(len(array) - 2)]
        equal = self.node("=", [a, b], "Bool")
        reads = self.node("=", [self.select([a] + indices), self.select([b] + indices)], "Bool")
        instance = self.node("|", [equal, self.node("!", [reads], "Bool")], "Bool")
        return instance, self.added.setdefault(instance, len(self.added)), equal, reads

    def unused(self, instance):
        """Take back the instance that `extensionality` has just added and that no step names:
        it is the node added last, so the places of the others stay. A certificate then asserts
        an instance only where a step rests on it, whatever pairs a log asks for."""
        if self.added.pop(instance) != len(self.added):
            raise ValueError("an instance that is not the node added last is taken back")

    def function(self, name, params, sort, builtin=False):
        """The number of the function `name` from the sorts params to `sort`: one for each name
        and signature, and for the `select` and the `store` of an array sort (builtin) one of
        their own kind."""
        signature = (name, tuple(params), sort, builtin)
        if signature not in self.function_index:
            self.function_index[signature] = len(self.functions)
            self.functions.append(name)
        return self.function_index[signature]

    def application(self, name, params, sort, args, builtin=False):
        """Node of an uninterpreted function applied to the nodes args: kind fi, fr or fb, the number
        of the function (one per name and signature), then args. It stays an application in the
        certificate, so that the checker's theorem is about the function. A parameter or the
        value may be of an uninterpreted sort, by its name in the signature: f from U to U and f
        from V to V are two functions. A value of such a sort is read as an integer (fi). The
        same holds of an array sort. builtin: the function is the `select` or the `store` of
        an array sort, which is no declared function, whatever an input declares."""
        if not self.known(sort) or (builtin and sort == "Bool"):
            raise ValueError("unsupported sort of the function %s: %s" % (name, sort_text(sort)))
        for param in params:
            if not self.known(param):
                raise ValueError("unsupported sort of an argument of %s: %s" % (name, sort_text(param)))
        if len(args) != len(params):
            raise ValueError("%s takes %d arguments, not %d" % (name, len(params), len(args)))
        number = self.function(name, params, sort, builtin)
        kind = "fb" if sort == "Bool" else "fr" if sort == "Real" else "fi"
        return self.node(kind, [number] + list(args), sort)


_Z3_KINDS = {
    z3.Z3_OP_TRUE: "T", z3.Z3_OP_FALSE: "F", z3.Z3_OP_NOT: "!", z3.Z3_OP_AND: "&", z3.Z3_OP_OR: "|",
    z3.Z3_OP_IMPLIES: "=>", z3.Z3_OP_XOR: "xor", z3.Z3_OP_ITE: "ite", z3.Z3_OP_LE: "<=", z3.Z3_OP_LT: "<",
    z3.Z3_OP_GE: ">=", z3.Z3_OP_GT: ">", z3.Z3_OP_EQ: "=", z3.Z3_OP_DISTINCT: "distinct", z3.Z3_OP_ADD: "+",
    z3.Z3_OP_SUB: "-", z3.Z3_OP_UMINUS: "~", z3.Z3_OP_IFF: "<=>",
}


# The operators of _Z3_KINDS whose node is a formula whatever its arguments are: its sort is not
# asked for. (The others, ite and the sums, have the sort of an argument.)
_Z3_FORMULAS = frozenset(op for op, kind in _Z3_KINDS.items() if kind not in ("ite", "+", "-", "~"))


def from_z3(graph, expr, memo):
    """Node of a z3 expression (tuple of Boolean nodes for a bit-vector constant),
    iteratively (inputs nest deeply). memo: the representation of every
    subterm read so far, by z3's id; the caller keeps the expressions alive, so an id is one
    term.

    A large input is read here node by node, so a node is read from its handle by z3's C
    functions (z3.z3core), with no z3.ExprRef made for it: its id, whether it is an
    application, its arguments and their ids once (kept on the stack until they are read), the
    kind of its declaration once. Its sort is asked for only where the operator does not give
    it, and the name and the sorts of a declared function once (`signature`). Nothing is read
    from how z3 prints a term, a sort or a declaration."""
    context, ctx = expr.ctx, expr.ctx_ref()
    ast_id, ast_kind, get_sort, sort_kind = (core.Z3_get_ast_id, core.Z3_get_ast_kind, core.Z3_get_sort,
                                             core.Z3_get_sort_kind)
    num_args, app_arg, app_decl, decl_kind = (core.Z3_get_app_num_args, core.Z3_get_app_arg, core.Z3_get_app_decl,
                                              core.Z3_get_decl_kind)

    def sort_of(a):
        """The sort of the graph for the sort of the term `a`."""
        sort = _Z3_SORTS.get(sort_kind(ctx, get_sort(ctx, a)))
        return sort if sort is not None else sort_name(graph, z3.ExprRef(a, context).sort())

    def signature(declaration):
        """The (name, sorts of the parameters, sort) of a declared function, read once: every
        application of it comes here. (The z3 declaration is kept with what was read, so that
        its id is that of no other declaration.)"""
        number = core.Z3_get_func_decl_id(ctx, declaration)
        found = graph.declared.get(number)
        if found is None:
            decl = z3.FuncDeclRef(declaration, context)
            params = tuple([sort_name(graph, decl.domain(i)) for i in range(decl.arity())])
            found = graph.declared[number] = decl, (decl.name(), params, sort_name(graph, decl.range()))
        return found[1]

    root = expr.as_ast()
    root_key = ast_id(ctx, root)
    stack = [(root, root_key, None)]
    while stack:
        a, key, ids = stack.pop()
        if key in memo:
            continue
        if ids is None:
            if ast_kind(ctx, a) not in _Z3_APPLICATIONS:
                raise ValueError("unsupported term: %s" % not_an_application(ctx, a))
            arguments = [app_arg(ctx, a, i) for i in range(num_args(ctx, a))]
            ids = [ast_id(ctx, c) for c in arguments]
            pending = [(c, k, None) for c, k in zip(arguments, ids) if k not in memo]
            if pending:
                stack.append((a, key, ids))
                stack.extend(pending)
                continue
        declaration = app_decl(ctx, a)
        op = decl_kind(ctx, declaration)
        args = [memo[k] for k in ids]
        if op in _Z3_KINDS:
            kind = _Z3_KINDS[op]
            if op == z3.Z3_OP_EQ:
                if isinstance(args[0], tuple):
                    # The input AST is already sort-checked: both operands have the same width.
                    memo[key] = graph.bit_vector_equality(*args)
                    continue
                if graph.sorts[args[0]] == "Bool":
                    kind = "<=>"
                    if len(args) != 2:
                        raise ValueError("Bool equality of more than two arguments")
            sort = "Bool" if op in _Z3_FORMULAS else sort_of(a)
            if sort in BV_WIDTHS or (op == z3.Z3_OP_DISTINCT and isinstance(args[0], tuple)):
                raise ValueError("unsupported bit-vector operator: %s" % kind)
            memo[key] = graph.node(kind, args, sort)
        elif op == z3.Z3_OP_ANUM:  # an integer or a rational numeral; its value as z3 writes it, P or P/Q
            sort = "Int" if sort_kind(ctx, get_sort(ctx, a)) == z3.Z3_INT_SORT else "Real"
            memo[key] = graph.node("k", [Fraction(core.Z3_get_numeral_string(ctx, a))], sort)
        elif op == z3.Z3_OP_UNINTERPRETED and args:
            memo[key] = graph.application(*signature(declaration), args)
        elif op == z3.Z3_OP_UNINTERPRETED:  # a constant: read once (the memo), so nothing of it is kept
            name, sort = z3.FuncDeclRef(declaration, context).name(), sort_of(a)
            memo[key] = graph.constant(name, sort)
        elif op == z3.Z3_OP_BIT2BOOL:
            index, = z3.FuncDeclRef(declaration, context).params()
            if len(args) != 1 or not isinstance(args[0], tuple) or not 0 <= index < len(args[0]):
                raise ValueError("unsupported bit2bool projection")
            memo[key] = args[0][index]
        elif op == z3.Z3_OP_TO_REAL:
            # The certificate already reads integer values in rational arithmetic.
            memo[key] = args[0]
        elif op == z3.Z3_OP_MUL:
            memo[key] = mul_node(graph, args, sort_of(a))
        elif op == z3.Z3_OP_DIV:
            memo[key] = div_node(graph, args)
        elif op in _Z3_DIVISIONS:
            memo[key] = division_node(graph, _Z3_DIVISIONS[op], args)
        elif op == z3.Z3_OP_SELECT:  # the array sort was read with the array, the first argument
            memo[key] = graph.select(args)
        elif op == z3.Z3_OP_STORE:
            memo[key] = graph.store(args)
        elif op == z3.Z3_OP_ARRAY_EXT:  # ((_ array-ext I) A B): I is the declaration's one parameter
            if core.Z3_get_decl_num_parameters(ctx, declaration) != 1 or \
                    core.Z3_get_decl_parameter_kind(ctx, declaration, 0) != z3.Z3_PARAMETER_INT:
                raise ValueError("unsupported operator: %s" % z3.FuncDeclRef(declaration, context))
            memo[key] = graph.ext(core.Z3_get_decl_int_parameter(ctx, declaration, 0), args)
        else:
            sort_of(a)  # a term of a sort that is not read is refused for its sort
            raise ValueError("unsupported operator: %s" % z3.FuncDeclRef(declaration, context))
    return memo[root_key]


VAR_KIND = {"Bool": "bv", "Int": "iv", "Real": "rv"}
BV_SORTS = {width: ("_", "BitVec", str(width)) for width in (1, 2)}
BV_WIDTHS = {sort: width for width, sort in BV_SORTS.items()}
_Z3_SORTS = {z3.Z3_BOOL_SORT: "Bool", z3.Z3_INT_SORT: "Int", z3.Z3_REAL_SORT: "Real"}
_Z3_APPLICATIONS = (z3.Z3_APP_AST, z3.Z3_NUMERAL_AST)  # the kinds of the terms with a declaration and arguments


def not_an_application(ctx, a):
    """What a term with no declaration and no arguments is, for its refusal. It is refused
    where it is met: nothing under a quantifier or a lambda is looked at."""
    kind = core.Z3_get_ast_kind(ctx, a)
    if kind == z3.Z3_QUANTIFIER_AST:
        return "a lambda" if core.Z3_is_lambda(ctx, a) else "a quantifier"
    return "a bound variable" if kind == z3.Z3_VAR_AST else "not an application"


def sort_name(graph, sort):
    """The sort of the graph for a z3 sort: Bool, Int, Real, the name of an uninterpreted sort
    or the tuple of an array sort (both noted in the graph). A sort is read by its kind, an
    array sort part by part, and never by how z3 prints it: z3 prints (Array Int Int) as
    `Array(Int, Int)`, which an input may declare as the name of a sort of its own, and one
    name for both would make one node of two constants of the input."""
    kind = sort.kind()
    if kind in _Z3_SORTS:
        return _Z3_SORTS[kind]
    if kind == z3.Z3_BV_SORT and sort.size() in BV_SORTS:
        return BV_SORTS[sort.size()]
    if kind == z3.Z3_UNINTERPRETED_SORT:
        return graph.uninterpreted(sort.name(), sort)
    if kind == z3.Z3_ARRAY_SORT:
        # taken apart, noted and printed once: every term and parameter of the sort comes here.
        # (The z3 sort is kept with its tuple, so that its id is that of no other sort.)
        key = sort.get_id()
        if key not in graph.read:
            arity = z3.Z3_get_array_arity(sort.ctx_ref(), sort.ast)
            graph.read[key] = sort, graph.array([sort_name(graph, sort.domain_n(i)) for i in range(arity)],
                                                sort_name(graph, sort.range()), printed=str(sort))
        return graph.read[key][1]
    raise ValueError("unsupported sort: %s" % sort)


def sort_text(sort):
    """A sort of the graph for the reader (a node line, a message): an array sort as SMT-LIB
    writes it, a part that is not a plain word between bars. Nothing is identified by this
    text."""
    if isinstance(sort, tuple):
        if sort in BV_WIDTHS:
            return "(%s)" % " ".join(sort)
        return "(%s)" % " ".join(["Array"] + [sort_text(part) for part in sort[1:]])
    if isinstance(sort, str) and (not sort or any(c.isspace() or c in "()|" for c in sort)):
        return "|%s|" % sort
    return str(sort)


def numeral_of(graph, n):
    kind, args = graph.nodes[n]
    if kind == "k":
        return Fraction(args[0])
    if kind == "~":
        inner = numeral_of(graph, args[0])
        return None if inner is None else -inner
    return None


def mul_node(graph, args, sort, of=None):
    """Node of a product of the nodes args, of the sort `sort`. The numeral factors are
    multiplied into one scale, and a product with at most one other factor is linear: the
    numeral, or the node `* Q A`. A product of two or more terms is a node of its own, `prod
    A B..`, in one form for the ways Z3 writes it (the input and the log order the factors
    differently, and the log takes a numeral out and flattens a product of products): the
    scale of a factor `* Q A` or `~ A` goes to the front, the factors of a factor that is a
    product are spliced in, the factors are sorted by node, and the scale is a `* Q` around
    the product. A factor that is a sum stays one factor.

    Only a product of Int terms is read. The checker's theorem is about rational values of
    the Real terms, which loses nothing for linear constraints and is not enough for a product
    of two Real terms: u * u = 2 has a real solution and no rational one. (The checker
    refuses a product node with a factor that is not integer-valued as well.)

    Which of the two a product is, its own sort says: `sort` for a term of the input (z3's sort
    of the term, and the factors of an Int product are Int terms), `of` for a term of the log
    (`Log.term`). The sorts that the graph keeps for the factors do not: a node has the sort of
    the first term that made it, and (ite p 1 2) and (ite p 1.0 2.0) are one node."""
    scale, rest = Fraction(1), []
    for a in args:
        value = numeral_of(graph, a)
        if value is None:
            rest.append(a)
        else:
            scale *= value
    if len(rest) > 1:
        if (of or sort) != "Int":
            raise ValueError("unsupported product of Real terms")
        parts = []
        for a in rest:
            kind, inner = graph.nodes[a]
            while kind in ("*", "~"):
                scale *= Fraction(inner[0]) if kind == "*" else -1
                a = inner[-1]
                kind, inner = graph.nodes[a]
            parts.extend(inner if kind == "prod" else [a])
        product = graph.node("prod", sorted(parts), "Int")
        graph.products.add(product)
        return product if scale == 1 else graph.node("*", [scale, product], "Int")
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


_Z3_DIVISIONS = {z3.Z3_OP_IDIV: "div", z3.Z3_OP_MOD: "mod"}


def division_node(graph, kind, args):
    """Integer div or mod by an integer numeral that is not 0: the node `div A K`, or `mod A K D`
    with D the node `div A K`. The checker gives the two the values of Euclidean division, so
    nothing else is a node: SMT-LIB leaves a division by 0 open. The refusals say `unsupported`,
    as those of an operator or a sort do: the Lean Proof Checker tells by that word an input outside the
    fragment from one the route fails on."""
    if len(args) != 2:
        raise ValueError("unsupported %s of %d arguments" % (kind, len(args)))
    k = numeral_of(graph, args[1])
    if k is None or k == 0 or k.denominator != 1:
        raise ValueError("unsupported divisor of %s: not a nonzero integer numeral" % kind)
    quotient = graph.node("div", [args[0], int(k)], "Int")
    graph.quotients = True
    return quotient if kind == "div" else graph.node("mod", [args[0], int(k), quotient], "Int")


# --- the clause log ---------------------------------------------------------------------------

_BARE_LOG_TOKEN = re.compile(r"[^\s()]+")


class _QuotedSymbol(str):
    pass


def iter_sexpressions(text):
    stack = []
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
            if not stack:
                raise ValueError("unexpected ')' in the log at character %d" % i)
            done = stack.pop(); i += 1
            if stack:
                stack[-1].append(done)
            else:
                yield done
        else:
            if c == "|":
                j = text.find("|", i + 1)
                if j < 0:
                    raise ValueError("unterminated quoted symbol in the log at character %d" % i)
                atom = _QuotedSymbol(text[i + 1:j]); i = j + 1
            else:
                token = _BARE_LOG_TOKEN.match(text, i)
                atom = token[0]; i = token.end()
            if stack:
                stack[-1].append(atom)
            else:
                yield atom
    if stack:
        raise ValueError("unterminated expression in the log")


def sexpressions(text):
    return list(iter_sexpressions(text))


_LOG_KINDS = {"not": "!", "and": "&", "or": "|", "=>": "=>", "xor": "xor", "ite": "ite", "<=": "<=", "<": "<",
              ">=": ">=", ">": ">", "distinct": "distinct"}


class Log:
    def __init__(self, graph, text):
        self.graph, self.names, self.sorts, self.proofs, self.functions = graph, {}, {}, {}, {}
        self.constants = {}
        # the node to take for the argument of a quotient by the node `divisor`
        self.argument = lambda node, divisor: node
        # the node to take for an application that the log spells (Normalizer.representative)
        self.spelled = lambda node: node
        self.commands = iter_sexpressions(text)

    def bits(self, s):
        node = self.names.get(s) if isinstance(s, str) else None
        return node if isinstance(node, tuple) else None

    def term(self, s, declared=None):
        """Node of the log term s; declared is the sort the log gives it, when it is the body of a
        define-const."""
        return self._typed_term(s, declared)[0]

    def _typed_term(self, s, declared=None):
        """Read a node and its log sort together: the graph shares numerals and erases casts."""
        g = self.graph
        if isinstance(s, str):
            if s in self.names:
                node = self.names[s]
                if isinstance(node, tuple):
                    raise ValueError("expected a non-bit-vector term in the log: %s" % s)
                return node, self.sorts[s]
            if s.lstrip("-").isdigit():
                return g.node("k", [Fraction(s)], "Int"), "Int"
            if s.lstrip("-").replace(".", "", 1).isdigit():
                return g.node("k", [Fraction(s)], "Real"), "Real"
            if s in ("true", "false"):
                return g.node("T" if s == "true" else "F", [], "Bool"), "Bool"
            raise ValueError("unknown symbol in the log: %s" % s)
        head, terms = s[0], s[1:]
        if head == "as" and not isinstance(head, _QuotedSymbol):
            if len(terms) != 2 or not isinstance(terms[0], str):
                raise ValueError("invalid qualified constant in the log: %s" % s)
            name, sort = terms[0], self.sort_of(terms[1])
            if g.known(sort) and (name, sort) in self.constants:
                return self.constants[name, sort], sort
            raise ValueError("undeclared qualified constant in the log: %s" % s)
        if isinstance(head, list) and head[:2] == ["_", "bit2bool"]:
            if len(head) != 3 or head[2] not in ("0", "1"):
                raise ValueError("unsupported bit2bool index in the log")
            bits = self.bits(terms[0]) if len(terms) == 1 else None
            if bits is None:
                raise ValueError("bit2bool in the log requires one bit-vector constant")
            index = int(head[2])
            if index >= len(bits):
                raise ValueError("unsupported bit2bool index in the log")
            return bits[index], "Bool"
        if head == "=":
            vectors = [self.bits(t) for t in terms]
            if any(vectors):
                if len(vectors) != 2 or not all(vectors) or len(vectors[0]) != len(vectors[1]):
                    raise ValueError("bit-vector equality in the log requires two operands of the same width")
                return g.bit_vector_equality(*vectors), "Bool"
        args, sorts = [], []
        for t in terms:
            node, sort = self._typed_term(t)
            args.append(node)
            sorts.append(sort)
        if not isinstance(head, str):  # an indexed operator, ((_ array-ext 0) A B) of an array lemma
            # (a function that an input names `(_ array-ext 0)` is a head between bars, a string)
            if len(head) == 3 and head[:2] == ["_", "array-ext"] and isinstance(head[2], str) \
                    and head[2].isascii() and head[2].isdigit():
                node = self.spelled(g.ext(int(head[2]), args))
                return node, g.sorts[node]
            raise ValueError("unsupported log operator: %s" % " ".join(map(str, head)))
        if head == "select" and self.selects(args, sorts):
            node = self.spelled(g.select(args))
            return node, g.sorts[node]
        if head == "store" and self.stores(args, sorts):
            node = self.spelled(g.store(args))
            return node, g.sorts[node]
        cast = head == "to_real" and not isinstance(head, _QuotedSymbol)
        if cast and sorts == ["Int"]:
            return args[0], "Real"
        signature = self.signature(head, sorts, declared)
        if signature is not None:
            node = self.spelled(g.application(head, *signature, args))
            return node, signature[1]
        if cast:
            raise ValueError("unsupported to_real in the log: expected one Int argument")
        spelling = None
        if head == "/":
            spelling = "Real"
        elif head in ("-", "+", "*"):
            spelling = "Real" if "Real" in sorts else "Int"
        if head == "/":
            return div_node(g, args), spelling
        if spelling is not None:
            # Keep the original graph sort even when a node is shared across spellings.
            sort = "Real" if any(g.sorts[a] == "Real" for a in args) else "Int"
            if head == "-" and len(args) == 1:
                value = numeral_of(g, args[0])
                node = g.node("k", [-value], sort) if value is not None else g.node("~", args, sort)
            elif head == "*":
                of = declared if declared in ("Int", "Real") else spelling
                node = mul_node(g, args, sort, of)
            else:
                node = g.node(head, args, sort)
            return node, spelling
        if head in refcheck.DIVISIONS:
            if len(args) == 2:
                args = [self.argument(args[0], args[1]), args[1]]
            return division_node(g, head, args), "Int"
        if head == "=":
            if len(args) != 2:
                raise ValueError("n-ary equality in the log")
            return g.node("<=>" if g.sorts[args[0]] == "Bool" else "=", args, "Bool"), "Bool"
        if head in _LOG_KINDS:
            kind = _LOG_KINDS[head]
            if kind == "ite":
                return g.node(kind, args, g.sorts[args[1]]), sorts[1]
            return g.node(kind, args, "Bool"), "Bool"
        raise ValueError("unsupported log operator: %s" % head)

    def selects(self, args, sorts):
        """Whether (select ARGS) of the log is the select of an array sort, which
        the log does not declare: the first argument is of an array sort with that many
        indices, and the others are of its index sorts. Z3 lets no input declare a function
        `select` with those argument sorts, and lets one declare it with others (over (Array
        Int Int) and Bool): when an index is of another sort, the application is one of a
        declared function `select` of that many parameters, if the log declares one."""
        array = self.graph.sorts[args[0]] if args else None
        if not isinstance(array, tuple) or len(array) != len(args) + 1:
            return False
        if tuple(sorts[1:]) == array[1:-1]:
            return True
        return not any(len(f[0]) == len(args) for f in self.functions.get("select", ()))

    def stores(self, args, sorts):
        """Whether (store ARGS) of the log is the store of an array sort, which
        the log does not declare: the first argument is of an array sort with that many indices,
        and the others are of its index sorts and its value sort. As for `select` (`selects`),
        Z3 lets an input declare a function `store` with other argument sorts only."""
        array = self.graph.sorts[args[0]] if args else None
        if not isinstance(array, tuple) or len(array) != len(args):
            return False
        if tuple(sorts[1:]) == array[1:]:
            return True
        return not any(len(f[0]) == len(args) for f in self.functions.get("store", ()))

    def signature(self, name, sorts, sort):
        """The declared (parameter sorts, sort) of the function `name` applied to the log terms
        of `sorts`, or None when no function of that name takes that many arguments.
        Overloads of one name with one arity are told apart by the sorts of the arguments, then
        by the sort the log declares for the application (None: not known)."""
        found = [f for f in self.functions.get(name, ()) if len(f[0]) == len(sorts)]
        if len(found) > 1:
            sorts = tuple(sorts)
            found = [f for f in found if f[0] == sorts and sort in (None, f[1])]
            if len(found) != 1:
                raise ValueError("ambiguous application of the overloaded function %s in the log" % name)
        return found[0] if found else None

    def sort_of(self, s):
        """The graph's sort for a sort of the log: (Array I.. V) is the array sort of its parts,
        anything else is left as the log writes it."""
        if isinstance(s, list) and len(s) >= 3 and s[0] == "Array":
            return self.graph.array([self.sort_of(part) for part in s[1:-1]], self.sort_of(s[-1]))
        if isinstance(s, list) and len(s) == 3 and all(isinstance(part, str) for part in s):
            indexed = tuple(s)
            if indexed in BV_WIDTHS:
                return indexed
        return s

    def literal(self, s):
        if isinstance(s, list) and s[0] == "not":
            return -self.literal(s[1])
        return self.term(s) + 1  # signed node id + 1, so node 0 has a sign

    def steps(self):
        """Consume this log's single-pass reader, yielding assume and infer steps."""
        for c in self.commands:
            head = c[0]
            if head == "declare-sort":
                if len(c) != 3 or not isinstance(c[1], str) or c[2] != "0":
                    raise ValueError("unsupported sort declaration in the log: %s" % c[1:])
                self.graph.uninterpreted(c[1])
            elif head == "declare-fun":
                name, params, sort = c[1], c[2], c[3]
                if sort == "Proof":
                    continue
                params, sort = [self.sort_of(param) for param in params], self.sort_of(sort)
                if params:
                    overloads = self.functions.setdefault(name, [])
                    if (tuple(params), sort) not in overloads:
                        overloads.append((tuple(params), sort))
                    continue
                if not self.graph.known(sort) and not (isinstance(sort, tuple) and sort in BV_WIDTHS):
                    raise ValueError("unsupported sort in the log: %s" % sort_text(sort))
                known = self.sorts.get(name, sort)
                if known != sort and not (isinstance(known, str) and known in VAR_KIND and sort in VAR_KIND):
                    # Older logs may write a constant by name alone, without its sort.
                    raise ValueError("unsupported: the log declares %s with the sorts %s and %s"
                                     % (name, sort_text(known), sort_text(sort)))
                node = self.graph.constant(name, sort)
                self.names[name], self.sorts[name] = node, sort
                self.constants[name, sort] = node
            elif head == "define-const":
                name, sort, body = c[1], c[2], c[3]
                if sort == "Proof":
                    self.proofs[name] = body
                else:
                    sort = self.sort_of(sort)
                    if isinstance(sort, tuple) and sort in BV_WIDTHS:
                        node = self.bits(body)
                        if node is None or len(node) != BV_WIDTHS[sort]:
                            raise ValueError("expected a %s constant in the log definition of %s"
                                             % (sort_text(sort), name))
                    else:
                        node = self.term(body, sort)
                        if (self.graph.sorts[node] == "Bool") != (sort == "Bool"):
                            raise ValueError("wrong sort in the log definition of %s" % name)
                    self.names[name], self.sorts[name] = node, sort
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
        self._assertion_keys = None  # find_assertion
        self.unrefuted = 0  # atoms of `rounded` spent on lemmas it did not refute
        self._arguments, self._scanned = {}, 0  # quotient_argument
        self._quotient_bounds = {}
        self._unit_ids, self._units_seen = {}, 0  # unit_clauses
        # unit_resolved_assumption: whether it is tried, and the clauses it justified
        self.unit_resolution, self.unit_resolved = True, 0
        # representative: the first application of each (function, argument forms), the
        # applications that are not the first of theirs, the nodes read so far
        self._spellings, self._respelled, self._spelled = {}, {}, 0
        # whether the log is read so, and how many of its applications were read as another node
        self.reading, self.read_as_another = True, 0
        self.respelled_assumptions = 0
        # respelled_assumption: the respelled applications under a node of the input, and for
        # a respelled application the clauses that make it equal to its representative
        self._respelled_under, self._equal_steps = {}, {}
        log.argument = self.quotient_argument
        log.spelled = self.representative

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
        """An assertion that implies the clause by its keys (`Keys.implies`: what z3check checks
        of an `a` step), or None when there is none. The keys that imply the clause are marked
        upward from the clause's own through the keys of the assertions: a conjunction once one
        member is marked, a disjunction once all are. It costs the keys marked and the keys
        they are members of, not the assertions over the clause's variables: an assertion that
        does not imply the clause is not walked."""
        parents, root_of = self.assertion_keys()
        kn = self.k.kn
        marked = self.k.target([self.k.lit_key(l) for l in lits])
        false = self.k.kidx.get(("const", False))
        if false in root_of:
            marked.add(false)
        # the keys with the fewest parents first (popped from the end): a key of many
        # assertions is reached only when the others did not lead to one
        work = sorted(marked, key=lambda x: (-len(parents.get(x, ())), x))
        for x in reversed(work):
            if x in root_of:
                return root_of[x]
        waiting = {}  # disjunction -> the position of its first member that is not marked
        while work:
            for p in parents.get(work.pop(), ()):
                if p in marked:
                    continue
                members = kn[p][1]
                if kn[p][0] == "or":
                    j = waiting.get(p, 0)
                    while j < len(members) and members[j] in marked:
                        j += 1
                    if j < len(members):
                        waiting[p] = j
                        continue
                marked.add(p)
                if p in root_of:
                    return root_of[p]
                work.append(p)
        return None

    def assertion_keys(self):
        """(key -> the conjunctions and disjunctions it is a member of, key -> the first
        assertion it is the key of), over the keys under the assertions. A key is entered once,
        however many assertions share it."""
        if self._assertion_keys is None:
            kn = self.k.kn
            parents, root_of, reached = {}, {}, []
            for i, a in enumerate(self.assertions):
                root = self.k.key(a, True)
                if root not in root_of:
                    root_of[root] = i
                    reached.append(root)
            seen = set(reached)
            for x in reached:  # grows: the assertions in the order of the input, then their members
                if kn[x][0] in ("and", "or"):
                    for m in dict.fromkeys(kn[x][1]):
                        parents.setdefault(m, []).append(x)
                        if m not in seen:
                            seen.add(m)
                            reached.append(m)
            self._assertion_keys = parents, root_of
        return self._assertion_keys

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
        """Key -> (signed literal, assertion) for every input node, the top-level facts that are
        atoms (`_facts`: what `refute` sums), and key -> (signed literal, assertion) for every
        conjunct of an assertion that is no conjunction (`_fact_of`)."""
        if hasattr(self, "_lit_of"):
            return
        self._lit_of, self._facts, self._fact_of = {}, [], {}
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
            stack, seen = [root], set()
            while stack:  # the conjuncts of the assertion, through nested conjunctions
                member = stack.pop()
                if member in seen:
                    continue
                seen.add(member)
                if kn[member][0] == "and":
                    stack.extend(kn[member][1])
                elif member in self._lit_of:
                    self._fact_of.setdefault(member, (self._lit_of[member][0], i))

    def unit_clauses(self):
        """Key -> the id of a unit clause of the certificate with that key. Called between the
        steps of the log only: every clause emitted by then stays (a search takes back only
        what it emitted itself), so the table is brought up to date from the clauses added
        since the last call."""
        for cid in range(self._units_seen, self.next_id):
            clause = self.clauses[cid]
            if len(clause) == 1:
                self._unit_ids.setdefault(self.k.lit_key(clause[0]), cid)
        self._units_seen = self.next_id
        return self._unit_ids

    def unit_resolved_assumption(self, lits):
        """An input clause that Z3 added without the literals that were false by then: its
        sat.smt core leaves a literal out of a clause when a unit it already has refutes it,
        and the log has what is left (p, then (or (not p) q r), is logged as p and (or q r)).
        No single assertion implies such a clause. One implies the clause with the left-out
        literals put back (an `a` step), and each of those is the complement of a unit clause
        that the certificate has, or of a conjunct of an assertion (an `a` step of its own: a
        trimmed log, or one cut out of a log, need not have the unit); resolving them away is
        an `r` step. The literals to put back are looked for by key, as the checker reads an
        `a` step: through the conjunctions and disjunctions of a candidate assertion, a member
        of the clause as it is, a member that a unit refutes to be put back, the fewest of
        them. Nothing is taken on trust: a unit that is not there gives no step, and the
        checker checks the three kinds of step as it does any other.
        Returns the id of the clause's step, or None with nothing emitted."""
        units = self.unit_clauses()
        self.input_literals()
        kn, neg, facts = self.k.kn, self.k.neg, self._fact_of
        keys = self.k.target([self.k.lit_key(l) for l in lits])
        memo = {}

        def refuted(x):
            """The keys to put back for key x to imply the clause (a tuple), or None."""
            if x in memo:
                return memo[x]
            t = kn[x]
            found = None
            if x in keys or t == ("const", False):
                found = ()
            elif neg(x) in units or neg(x) in facts:
                found = (x,)
            elif t[0] == "and":
                for m in t[1]:
                    got = refuted(m)
                    if got is not None and (found is None or len(got) < len(found)):
                        found = got
                        if not found:
                            break
            elif t[0] == "or":
                found = {}
                for m in t[1]:
                    got = refuted(m)
                    if got is None:
                        found = None
                        break
                    found.update(dict.fromkeys(got))
                found = None if found is None else tuple(found)
            memo[x] = found
            return found

        best = None
        for i in self.candidates(lits):
            got = refuted(self.k.key(self.assertions[i], True))
            if got is not None and (best is None or len(got) < len(best[1])):
                best = (i, got)
                if len(got) <= 1:
                    break
        if best is None:
            return None
        assertion, back = best
        ids = []
        for x in back:
            cid = units.get(neg(x))
            if cid is None:
                lit, i = facts[neg(x)]
                cid = self.emit("a", [lit], prefix="%d " % i)
                self.index(cid)
            ids.append(cid)
        whole = list(dict.fromkeys(lits + [-self.clauses[cid][0] for cid in ids]))
        wid = self.emit("a", whole, prefix="%d " % assertion)
        self.unit_resolved += 1
        if not ids:
            return wid
        self.index(wid)
        hint = propagate(self.clauses, lits, ids + [wid], self.occurrences)
        return self.emit("r", lits, " ; " + " ".join(map(str, hint)))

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
        start, first = len(self.out), self.next_id
        refuted = []
        for m in extra:
            cid = self.refute(m)
            if cid is None:
                self.take_back(start, first)
                return None
            refuted.append(cid)
        whole = [self._lit_of[m][0] for m in disjunction[1]]
        wid = self.emit("a", whole, prefix="%d " % assertion)
        self.index(wid)
        for c in refuted:
            self.index(c)
        h = propagate(self.clauses, lits, [wid] + refuted, self.occurrences)
        if h is None:
            self.take_back(start, first)
            return None
        return self.emit("r", lits, " ; " + " ".join(map(str, h)))

    def take_back(self, start, first):
        """Take back the steps emitted since `start` steps, the clauses from id `first` on, with
        their occurrences (indexed once, twice or not at all: `refute` indexes what it emits).
        Nothing else was indexed since, so they are the last entries of their lists. Left in
        `occurrences`, an id that is taken back names no clause, or a later one that lacks the
        literal, and unit propagation over all clauses raised KeyError on the first kind."""
        for cid in range(first, self.next_id):
            for l in self.clauses.pop(cid):
                found = self.occurrences.get(-l)
                while found and found[-1] >= first:
                    found.pop()
        for line in self.out[start:]:
            self.stats[line[0]] -= 1
            if not self.stats[line[0]]:
                del self.stats[line[0]]
        del self.out[start:]
        self.next_id = first

    # applications that the log, or the input itself, spells in more than one way
    def representative(self, node):
        """The node to take for the application `node` that the log spells: the first
        application of the same function whose arguments have the same linear forms. Z3
        rewrites the terms of the input before its sat.smt core sees them ((f (+ y 1)) of the
        input is (f (+ 1 y)) in the log, (- x y) is (+ x (* (- 1) y))), and to the checker an
        application is a node, known by its function number and its argument nodes: a variable
        of the linear forms, and another one for another spelling. Read as the node that the
        input has, the log's clause is the assertion by its key. The input's nodes come first,
        so an input spelling wins. What is compared of the arguments is `spelling_form`.

        The log is not trusted and neither is this reading of it: the checker checks every
        step over the nodes that the step names. The assertions are read before there is a
        normalizer (from_z3) and stay as the input spells them: two spellings of one
        application in the input are two nodes, equal by a congruence step where a step needs
        it (`respelled_assumption`).

        Not every log is better read so. Z3 keeps some spellings apart ((f (+ x y)) and
        (f (+ y x)), (f (mod x 3)) and (f (+ x (* (- 3) (div x 3))))) and relates the two
        applications by lemmas of its own (`comm` and `cc` hints, the definition of mod). Read
        as one node, such a lemma is (= A A) and says nothing, and a later congruence, array or
        input-clause step that rested on it over the input's other spelling is not justified.
        So the reading can be turned off (`reading`), and `certificate` runs the normalizer
        once more without it when a run that read an application as another node
        (`read_as_another`) is not justified."""
        if not self.reading:
            return node
        self.read_spellings()
        found = self._respelled.get(node, node)
        if found != node:
            self.read_as_another += 1
        return found

    def read_spellings(self):
        """Bring the table of spellings (`_spellings`, `_respelled`) up to date with the nodes
        of the graph: the input's when first called, then what the log added since."""
        self.k.extend()
        nodes, first, respelled = self.g.nodes, self._spellings, self._respelled
        while self._spelled < len(nodes):
            n = self._spelled
            self._spelled += 1
            kind, args = nodes[n]
            if kind in refcheck.APPLICATIONS:
                # a function number is one name and signature, so one kind
                found = first.setdefault((args[0],) + tuple(map(self.spelling_form, args[1:])), n)
                if found != n:
                    respelled[n] = found

    def spelling_form(self, x):
        """What two spellings of an application have in common at the argument node x, as a
        congruence step of the checker compares arguments (refcheck.arguments_equal): the
        linear form of a term, constant included, over the representatives of the applications
        in it (nested applications are read bottom-up: an argument is below its application);
        the key of a formula; an ite's spelling up to a guard swap and a double negation of
        a formula branch; of anything else the node."""
        lin = self.k.lins[x]
        if lin is None:
            if self.g.nodes[x][0] in refcheck.PROPOSITIONS:
                return self.k.pos[x]
            spelling = refcheck.ite_spelling(self.g.nodes, x)
            return ("ite", *spelling) if spelling is not None else -1 - x
        (pairs, constant), den = lin
        respelled = self._respelled
        if den == 1 and not (respelled and any(v >> 1 in respelled for v, _ in pairs)):
            return lin[0]
        total = {}
        for v, c in pairs:
            v = 2 * respelled.get(v >> 1, v >> 1) + (v & 1)
            total[v] = total.get(v, 0) + Fraction(c, den)
        return tuple(sorted((v, c) for v, c in total.items() if c)), Fraction(constant, den)

    def respelled_assumption(self, lits):
        """An input clause over an application that the input itself spells in two ways, in
        two assertions ((f (- x y)) and (f (+ (- y) x))). The log has one spelling for both,
        read as the first of the two (`representative`): the clause is over the first, and the
        assertion it comes from is over the second. For each application under a candidate
        assertion that is not the first of its spelling, the clauses that make it equal to the
        first are emitted (`equal_to_representative`: congruence steps), and with those among
        its clauses the case search with linear lemmas, as `run` tried it before, derives the
        clause from the assertion. Of a wide conjunction the search assumes only the conjuncts
        connected to the clause (`assertion_parts`), and only the applications under those are
        made equal: the equalities of a thousand other conjuncts are a thousand clauses that
        each search would carry. Returns the id of the clause's step, or None with nothing
        emitted."""
        self.read_spellings()
        under = self._respelled_under
        for i in self.candidates(lits):
            respelled = set()
            for part in self.assertion_parts(i, lits):
                if part not in under:  # nodes of the input: read once, whatever the log adds
                    under[part] = [m for m in self.k.leaves(part) if m in self._respelled]
                respelled.update(under[part])
            if not respelled:
                continue
            start, first, known, given = len(self.out), self.next_id, {}, []
            for m in sorted(respelled):
                ids = self.equal_to_representative(m, known)
                if ids is None:
                    break
                given.extend(ids)
            else:
                cid = self.by_cases(lits, conflict_limit=500, assertion=i, theory=50,
                                    given=list(dict.fromkeys(given)))
                if cid is not None:
                    self._equal_steps.update(known)
                    return cid
            self.take_back(start, first)
        return None

    def equal_to_representative(self, m, known, replacements=None):
        """The ids of clauses from which (= M R) follows by unit propagation, R the
        representative of the respelled application M; emitted and indexed unless an earlier
        clause kept them (`_equal_steps`) or `known` has them (application -> ids, extended
        here: what this search emitted, kept by the caller when the search succeeds). None
        when a step fails (the caller takes back what was emitted). The last is a congruence
        step for (= M R). It needs no premise for two arguments with one linear form as they
        stand ((- x y) and (+ (- y) x)). Two arguments that have one form only over the
        representatives of the applications in them ((+ 2 (f (- x y))) and (+ (f (+ (- y) x))
        2)) are equal by a linear step from the equalities of those applications, derived
        first, and that equality is the premise. A caller supplying `replacements` uses
        its own map and cache, possibly seeded with steps other than congruence."""
        if replacements is None and m in self._equal_steps:
            return self._equal_steps[m]
        if m in known:
            return known[m]
        g = self.g
        mapping = self._respelled if replacements is None else replacements
        r = mapping[m]
        guard, ids = [], []
        for x, y in zip(g.nodes[m][1][1:], g.nodes[r][1][1:]):
            lx, ly = self.k.lin(x), self.k.lin(y)
            if x == y or lx is None or ly is None \
                    or refcheck.norm_eq(refcheck.frac_diff(lx, ly), True) == ("const", True):
                continue  # one node, one formula/ite spelling, or one linear form
            premises = []
            for n in dict.fromkeys(v >> 1 for form in (lx, ly) for v, _ in form[0][0]):
                if n in mapping and n != m:
                    below = self.equal_to_representative(n, known) if replacements is None else known.get(n)
                    if below is None:
                        return None
                    ids.extend(below)
                    premises.append(-(g.node("=", [n, mapping[n]], "Bool") + 1))
            stated = g.node("=", [x, y], "Bool") + 1
            cid = self.theory(premises + [stated], trim=True)
            if cid is None:
                return None
            self.index(cid)
            ids.append(cid)
            guard.append(-stated)
        cid = self.emit("c", list(dict.fromkeys(guard)) + [g.node("=", [m, r], "Bool") + 1])
        self.index(cid)
        known[m] = list(dict.fromkeys(ids + [cid]))
        return known[m]

    def store_read(self, m):
        """The array axiom and read-over-write operands of m, if any."""
        g = self.g
        kind, args = g.nodes[m]
        if kind not in refcheck.APPLICATIONS or len(args) < 2:
            return None
        axiom = g.axioms.get(g.sorts[args[1]])
        if axiom is None:
            return None
        select, store, _ = axiom
        parts = refcheck.read_of_store(g.nodes, select, store, m)
        return (axiom, parts) if parts is not None else None

    def read_replacement(self, m):
        """A checked unit read-over-write instance, if the index relationship needs no premises."""
        read = self.store_read(m)
        if read is None:
            return None
        g = self.g
        (select, store, node), parts = read
        _, s, js, a, indices, value = parts
        if refcheck.arguments_differ(self.k, (), s, m, indices, js):
            value = g.select([a, *js])
        elif not refcheck.arguments_equal(g.nodes, self.k, (), (), s, m, indices, js):
            return None
        if self.k.lin(value) is None:
            return None
        lit = g.node("=", [m, value], "Bool") + 1
        self.k.extend()
        if not refcheck.store_ok(g.nodes, self.k, (), (), select, store, lit):
            return None
        cid = self.emit("w", [lit], prefix="%d " % (len(self.assertions) + g.added[node]))
        self.index(cid)
        return value, cid

    def read_over_write_candidates(self, lits):
        candidates = self.candidates(lits)
        yield from candidates
        if len(candidates) == len(self.assertions):
            return
        # A rewrite can erase every shared leaf, even when another assertion still matches.
        if not hasattr(self, "_store_read_assertions"):
            self._store_read_assertions = sorted({
                i for leaf, indices in self._occ.items() if self.store_read(leaf) is not None
                for i in indices
            })
        tried = set(candidates)
        yield from (i for i in self._store_read_assertions if i not in tried)

    def read_over_write_assumption(self, lits):
        """Recover a logged clause whose source contains a read simplified before logging.

        Walk the source applications inside-out. A read axiom gives a replacement for the
        read itself; an enclosing application can be matched against one in the logged clause
        using the linear forms of its arguments after those replacements. These forms only
        guide the search: the corresponding congruence and arithmetic steps must still check.
        """
        g = self.g
        self.k.extend()

        def application_key(m, replacements):
            kind, (fun, *args) = g.nodes[m]
            forms = []
            for a in args:
                lin = self.k.lin(a)
                if lin is None:
                    forms.append(self.k.pos[a] if g.nodes[a][0] in refcheck.PROPOSITIONS else -1 - a)
                    continue
                (pairs, constant), den = lin
                total, offset = {}, Fraction(constant, den)
                for v, c in pairs:
                    replacement = replacements.get(v >> 1)
                    if replacement is None:
                        total[v] = total.get(v, 0) + Fraction(c, den)
                        continue
                    # A read may be replaced by a sum, not just another variable.
                    (terms, const), divisor = self.k.lin(replacement)
                    scale = Fraction(c, den * divisor)
                    offset += scale * const
                    for w, d in terms:
                        total[w] = total.get(w, 0) + scale * d
                forms.append((tuple(sorted((v, c) for v, c in total.items() if c)), offset))
            return kind, fun, tuple(forms)

        targets = {}
        for l in lits:
            for m in sorted(self.k.leaves(abs(l) - 1)):
                if g.nodes[m][0] in refcheck.APPLICATIONS:
                    targets.setdefault(application_key(m, {}), m)
        for i in self.read_over_write_candidates(lits):
            start, first = len(self.out), self.next_id
            replacements, known = {}, {}
            leaves = set().union(*(self.k.leaves(p) for p in self.assertion_parts(i, lits)))
            for m in sorted(leaves):
                if g.nodes[m][0] not in refcheck.APPLICATIONS:
                    continue
                read = self.read_replacement(m)
                if read is not None:
                    replacements[m], cid = read
                    known[m] = [cid]
                elif replacements:
                    key = application_key(m, replacements)
                    target = targets.get(key)
                    if target is None or key == application_key(m, {}):
                        continue
                    replacements[m] = target
                    if self.equal_to_representative(m, known, replacements) is None:
                        break
            else:
                if known:
                    given = list(dict.fromkeys(cid for ids in known.values() for cid in ids))
                    cid = self.by_cases(lits, conflict_limit=500, assertion=i, theory=50, given=given)
                    if cid is not None:
                        return cid
            self.take_back(start, first)
        return None

    def refute(self, key):
        """Emit steps deriving the unit clause [not key] from input facts; its id, or None."""
        kn = self.k.kn
        lit = self._lit_of[key][0]
        members = kn[key][1] if kn[key][0] == "and" else (key,)
        # a Farkas sum is over bounds and equalities: a disequality is no premise of one
        summed = lambda k: kn[k][0] in ("le", "lt") or (kn[k][0] == "eq" and kn[k][2])
        for m in members:
            if not summed(m) or m not in self._lit_of:
                continue
            facts = [f for f in self._facts if summed(f[0])]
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
    def theory(self, lits, trim=False):
        """Emit the lemma `lits` by Farkas (with a split) or as a tautology; return its id or None.
        With `trim` the clause emitted has only the literals whose premises the Farkas sums use
        (and the disequality of a split): a part of `lits`, so a stronger lemma."""
        keys = [self.k.lit_key(l) for l in lits]
        if self.k.valid(keys):
            return self.emit("t", lits)
        premises = [self.k.kn[self.k.neg(key)] for key in keys]
        if not all(p[0] in ("le", "lt", "eq", "const") for p in premises):
            return None
        diseqs = [i for i, p in enumerate(premises) if p[0] == "eq" and not p[2]]
        if not diseqs:
            coeffs = farkas(premises)
            if coeffs is None:
                return None
            if trim:
                lits, (coeffs,) = used_premises(lits, [coeffs])
            return self.emit("f", lits, " ; " + " ".join(map(str, coeffs)))
        if len(diseqs) == 1:
            i = diseqs[0]
            t = premises[i][1]
            below = list(premises); below[i] = refcheck.norm_lt(t)                    # t < 0
            above = list(premises); above[i] = refcheck.norm_lt(refcheck.lin_neg(t))  # t > 0
            c1, c2 = farkas(below), farkas(above)
            if c1 is None or c2 is None:
                return None
            if trim:
                lits, (c1, c2) = used_premises(lits, [c1, c2], i)
            return self.emit("s", lits, " ; %s ; %s" % (" ".join(map(str, c1)), " ".join(map(str, c2))))
        return None

    def rounded(self, lits):
        """Emit the lemma `lits` when its premises have rational solutions and no integer one: an
        argument that rounds. No key of the lemma carries a sum of its premises (x + y = 3 and
        x - y = 2 sum to 2x = 5), so the argument goes through more atoms, d.x <= k for an integer
        direction d and an integer k: nodes of the graph that the input need not mention. The
        premises with the atom and the premises with its complement are each refuted, by a
        Farkas sum (an `f` step over the lemma and the atom) or by a further atom, and resolving
        the two on the atom gives the lemma (an `r` step). The rounding itself is the checker's:
        the complement of d.x <= k is the key of d.x >= k + 1. `split_tree` looks for the atoms.
        Returns the id of the lemma's step, or None with nothing emitted. Once the run has an `x`
        step its certificate is lost whatever follows, so from then on the search stops when
        ROUNDED_SPLITS atoms have gone into lemmas it did not refute: an input that stays
        rejected pays for a bounded number of failed searches, not for one at every lemma."""
        keys = [self.k.lit_key(l) for l in lits]
        premises = [self.k.kn[self.k.neg(key)] for key in keys]
        rows = [p for p in premises if p[0] != "const"]
        if not rows or not all((p[0] == "le" or (p[0] == "eq" and p[2])) and refcheck.lin_is_int(p[1])
                               for p in rows):
            return None
        if self.stats.get("x") and self.unrefuted >= ROUNDED_SPLITS:
            return None
        budget = [ROUNDED_SPLITS]
        tree = split_tree(premises, budget)
        if tree is None:
            self.unrefuted += ROUNDED_SPLITS - budget[0]
            return None
        return self.emit_splits(lits, tree)

    def emit_splits(self, lits, tree):
        """The steps of a tree of `split_tree` for the clause `lits`; the id of the last."""
        if tree[0] == "f":
            return self.emit("f", lits, " ; " + " ".join(map(str, tree[1])))
        _, direction, bound, below, above = tree
        terms = [n if c == 1 else self.g.node("*", [Fraction(c), n], "Int")
                 for n, c in ((v // 2, c) for v, c in direction)]
        total = terms[0] if len(terms) == 1 else self.g.node("+", terms, "Int")
        atom = self.g.node("<=", [total, self.g.node("k", [Fraction(bound)], "Int")], "Bool") + 1
        first = self.emit_splits(lits + [-atom], below)  # the premises and d.x <= k
        second = self.emit_splits(lits + [atom], above)  # the premises and d.x >= k + 1
        return self.emit("r", lits, " ; %d %d" % (first, second))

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

    def by_cases(self, lits, conflict_limit=5000, assertion=None, radius=None, theory=0, given=()):
        """Derive the propositional consequence `lits` from the gate clauses of its subformulas
        (tautology steps) and leaf equivalences, and, with `assertion`, from that input
        assertion as a unit clause: CDCL under the complement of `lits`, each learned clause
        (with `lits` added) a RUP step. given: ids of clauses of the certificate to search
        with as well. Returns the id of the step for `lits`, or None."""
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

        local = list(given)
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
                    cid = self.unit_resolved_assumption(lits) if self.unit_resolution else None
                    if cid is None:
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
                    if cid is None and self.reading:
                        # over an application that another assertion spells another way
                        cid = self.respelled_assumption(lits)
                        if cid is not None:
                            self.respelled_assumptions += 1
                    if cid is None and self.g.axioms:
                        cid = self.read_over_write_assumption(lits)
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
        """The step of an inferred clause `lits` with the hint `hint`; its id. A clause with no
        hint or the hint `rup` is derived by unit propagation. A theory lemma is tried by the
        step of its hint (euf: congruence, arith: a quotient's definition, array:
        read-over-write, nla: a product), then as a linear lemma: the logged clause, then the
        literals the hint lists when they are another clause, from which the logged one is to
        follow by unit propagation. An euf lemma that is neither is tried as Z3's congruence of
        two equality atoms (`equality_atoms`): the logged clause, and last, when nothing else
        justified it, the hint's clause (Z3 leaves a premise that is true at level 0 out of the
        logged clause and keeps it in the hint). The hint's clause is derived like any other,
        so nothing the hint says is taken on trust.

        The hint `nla` is the one whose literals are not read (`hint_literals` is not called for
        it): it carries a polynomial refutation, which says what Z3 did and is not checked, and
        no step here uses the premises of the other lemmas of the nonlinear solver (a product
        of two bounds, a sign). Only the logged clause is tried, as a product step and as a
        linear lemma, so such a lemma ends at `nla lemma not justified`."""
        preferred = [dep_ids[d] for d in (deps[1:] if deps else []) if d in dep_ids]
        name = hint[0] if isinstance(hint, list) else hint
        if name in (None, "rup"):
            h = self.rup_hint(lits, preferred)
            return self.fail(lits, "unit propagation found no conflict") if h is None else \
                self.emit("r", lits, " ; " + " ".join(map(str, h)))
        if name == "bit2eq":
            # Prove the lowered clause itself, independently of the hint's literals.
            if self.k.valid([self.k.lit_key(l) for l in lits]):
                return self.emit("t", lits)
            got = self.by_cases(lits)
            return self.fail(lits, "bit2eq lemma not justified") if got is None else got
        if name == "euf" and isinstance(hint, list):
            got = self.congruence(lits, hint)
            if got is not None:
                return got
        if name == "arith":
            got = self.quotient_definition(lits)
            if got is not None:
                return got
        if name == "array" and isinstance(hint, list):
            got = self.read_over_write(lits, hint, preferred)
            if got is None:
                got = self.extensionality(lits, hint, preferred)
            if got is not None:
                return got
        if name == "nla":
            # a lemma of the nonlinear solver: an equality multiplied by a term, or nothing.
            # The hint's polynomial refutation says what Z3 did; nothing of it is read
            got = self.product(lits)
            if got is None:
                got = self.theory(lits)
            return self.fail(lits, "nla lemma not justified") if got is None else got
        # Tseitin hints list the clause's disjuncts, not the premises of a contradiction.
        sign = 1 if name == "tseitin" else -1
        lemma = list(dict.fromkeys(sign * self.lit(p) for p in hint_literals(self.log, hint)))
        got = self.theory(lits)  # the logged clause itself, when it is the whole lemma
        if got is not None:
            return got
        has_full_lemma = bool(lemma) and sorted(lemma) != sorted(lits)
        got = self.theory(lemma) if has_full_lemma else None
        if got is None and name == "euf":
            # no linear lemma and no tautology: a congruence of `=` over two equality atoms
            got = self.equality_atoms(lits)
            if got is not None:
                return got
        if got is None and name == "euf" and self.g.products:
            # a congruence of `*`: the equality of two factors multiplied by the others
            got = self.product(lits)
            if got is not None:
                return got
            got = self.product(lemma) if has_full_lemma else None
        if got is None and name == "tseitin":
            got = self.by_cases(lits)
            if got is not None:
                return got
            if has_full_lemma:
                got = self.by_cases(lemma)
            if got is None:  # with Farkas lemmas as theory conflicts
                got = self.by_cases(lits, conflict_limit=500, theory=50)
                if got is not None:
                    return got
        if got is None and name != "tseitin":
            # no rational argument: one that rounds a sum of the premises, over the integers
            got = self.rounded(lits)
            if got is not None:
                return got
            got = self.rounded(lemma) if has_full_lemma else None
        if got is None and name == "euf" and has_full_lemma:
            # the congruence of two equality atoms, logged without a premise that is true at
            # level 0: the hint lists the whole lemma, and the logged clause follows from it
            got = self.equality_atoms(lemma)
        if got is None:
            return self.fail(lits, "%s lemma not justified" % name)
        self.index(got)
        h = self.rup_hint(lits, [got] + preferred)
        return self.fail(lits, "clause does not follow from its %s lemma" % name) if h is None else \
            self.emit("r", lits, " ; " + " ".join(map(str, h)))

    def read_over_write(self, lits, hint, preferred):
        """The steps of a lemma with the hint `array` that is an instance of a read-over-write
        axiom: a `w` step for the instance, then the lemma. Returns the id of the lemma's step,
        or None with nothing emitted. Z3 writes (select (store a i v) i) = v as a unit clause,
        the hint the equality with its sides exchanged; and i = j or (select (store a i v) j) =
        (select a j) with the two literals negated in the hint, the first left out of the
        clause when it is false at level 0. So the instance is the logged clause, or the
        negated literals of the hint, or the hint's literals: the first of the three that the
        checker's own test (refcheck.store_ok) takes for an axiom of an array sort, and the
        logged clause follows from it by unit propagation."""
        stated = [self.lit(p) for p in hint_literals(self.log, hint)]
        for clause in (lits, [-l for l in stated], stated):
            clause = list(dict.fromkeys(clause))
            truths = [self.k.neg(self.k.lit_key(l)) for l in clause]
            premises = [self.k.kn[k] for k in truths]
            for select, store, node in self.g.axioms.values():
                if not any(refcheck.store_ok(self.g.nodes, self.k, premises, truths, select, store, l)
                           for l in clause):
                    continue
                cid = self.emit("w", clause, prefix="%d " % (len(self.assertions) + self.g.added[node]))
                if sorted(clause) == sorted(lits):
                    return cid
                self.index(cid)
                h = self.rup_hint(lits, [cid] + preferred)
                if h is None:
                    self.retract(len(self.out) - 1, {cid})
                    return None
                return self.emit("r", lits, " ; " + " ".join(map(str, h)))
        return None

    def extensionality(self, lits, hint, preferred):
        """The steps of a lemma with the hint `array` that is an instance of extensionality:
        an `a` step for the instance, which the graph makes and the certificate asserts
        (`Graph.extensionality`), then the lemma. Returns the id of the lemma's step, or None
        with no step emitted. Z3 writes a = b or (select a k..) != (select b k..), k.. the
        terms ((_ array-ext I) a b), with the two literals negated in the hint and a = b left
        out of the clause when it is false at level 0. The hint only says which two arrays to
        take: the first index of the two reads it states equal is an `array-ext` term, and the
        instance is that of the term's two arrays, which the graph makes for terms of the
        input only. Whether the reads are those of the instance is compared here, and that the
        clause follows from it is the checker's to decide."""
        g = self.g
        stated = [self.lit(p) for p in hint_literals(self.log, hint)]
        for l in stated:
            if l <= 0 or g.nodes[l - 1][0] != "=":
                continue
            sides = [g.nodes[side] for side in g.nodes[l - 1][1]]
            if any(kind not in refcheck.APPLICATIONS or len(args) < 3 for kind, args in sides):
                continue  # a read is (the number of select, the array, an index..)
            kind, args = g.nodes[sides[0][1][2]]
            if kind not in refcheck.APPLICATIONS or args[0] not in g.indices:
                continue
            asserted = len(g.added)
            made = g.extensionality(*args[1:])
            if made is None:
                continue
            fresh = made[1] == asserted  # added for this lemma: no earlier step names it
            if sorted(g.nodes[made[3]][1]) != sorted(g.nodes[l - 1][1]):
                if fresh:
                    g.unused(made[0])  # an instance that is not the lemma's is not asserted
                continue
            place, equal = made[1:3]
            # the equality of the arrays as the lemma writes it, which is the instance's by its key
            equal = next((abs(s) - 1 for s in stated if s < 0 and g.nodes[abs(s) - 1][0] == "="
                          and sorted(g.nodes[abs(s) - 1][1]) == sorted(args[1:])), equal)
            clause = [equal + 1, -l]
            cid = self.emit("a", clause, prefix="%d " % (len(self.assertions) + place))
            if sorted(clause) == sorted(lits):
                return cid
            self.index(cid)
            h = self.rup_hint(lits, [cid] + preferred)
            if h is None:
                self.retract(len(self.out) - 1, {cid})
                if fresh:
                    g.unused(made[0])
                return None
            return self.emit("r", lits, " ; " + " ".join(map(str, h)))
        return None

    def product(self, lits):
        """A product step (`m`) for the clause `lits`: its id, or None with nothing emitted.
        The clause has an equality P = 0 as a premise (the complement of a literal) and a
        literal with the key of P * T = 0 for a term node T, each term c * a of P times T the
        product node of the factors of a and of T, the constant of P times T's linear form. Z3
        logs it with the hint `nla` when its search gives a factor a value ((not (= x 2)) or
        (= (+ (* x y) (* (- 2) y)) 0)), and as a congruence of `*` with the hint `euf` ((not
        (= x z)) or (= (* x y) (* z y))). T is looked for among the terms of the clause's
        equalities, their factors, and the products of some of the factors of one; the checker's
        own test (refcheck.product_ok) decides, and the step names T and the product nodes."""
        g, k = self.g, self.k
        k.extend()
        keys = [k.lit_key(l) for l in lits]
        clause = [k.kn[key] for key in keys]
        used = {v // 2 for key in clause if key[0] == "eq" and key[2] for v, _ in key[1][0]}
        terms = set(used)
        for n in used:
            mine = refcheck.factors(g.nodes, n)
            terms.update(mine)
            if len(mine) > 2:
                terms.update(m for m in g.products
                             if len(g.nodes[m][1]) < len(mine) and not Counter(g.nodes[m][1]) - Counter(mine))
        for key in keys:
            p = k.kn[k.neg(key)]
            if p[0] != "eq" or not p[2]:
                continue
            for t in sorted(terms):
                rest = refcheck.factors(g.nodes, t)
                products = [g.index.get(("prod", tuple(sorted(refcheck.factors(g.nodes, v // 2) + rest))))
                            for v, _ in p[1][0]]
                if None not in products and refcheck.product_ok(g.nodes, k, [p], clause, t, products):
                    return self.emit("m", lits, " ; " + " ".join(map(str, [t] + products)))
        return None

    def quotient_definition(self, lits):
        """A lemma with the hint `arith` over quotients, from their definitions; its id, or None
        with nothing emitted. Z3 logs what defines (div x k) and (mod x k) as lemmas without
        premises: x = k * (div x k) + (mod x k), true by the remainder's linear form (a tautology
        step), and the bounds 0 <= (mod x k) <= |k| - 1, which are the two conjuncts of the
        quotient's definition: a `d` step of the quotient node. It logs consequences of the two
        bounds the same way (x <= 2 implies (div x 3) <= 0): those are linear lemmas with the
        bounds, unit clauses by `d` steps, as further premises. A lemma that is valid by its keys
        is a tautology step whatever it mentions: no definition is asked for it."""
        if not self.g.quotients:
            return None
        keys = [self.k.lit_key(l) for l in lits]
        if self.k.valid(keys):
            return self.emit("t", lits)
        target = self.k.target(keys)
        quotients, stack, seen = [], [abs(l) - 1 for l in lits], set()
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            seen.add(n)
            kind, args = self.g.nodes[n]
            if kind == "div":
                if self.k.implies(self.k.defs[n], target):
                    return self.emit("d", lits, prefix="%d " % n)
                quotients.append(n)
            stack.extend(refcheck.children(kind, args))
        bounds = [bound for n in sorted(quotients) for bound in self.quotient_bounds(n)]
        if not bounds:
            return None
        start = len(self.out)
        lemma = lits + [-b for b, _ in bounds if b not in lits and -b not in lits]
        got = self.theory(lemma)
        if got is None:
            got = self.rounded(lemma)
        if got is None:
            return None
        self.index(got)
        hint = self.rup_hint(lits, [got] + [cid for _, cid in bounds])
        if hint is None:
            self.retract(start, {got})
            return None
        return self.emit("r", lits, " ; " + " ".join(map(str, hint)))

    def quotient_argument(self, a, divisor):
        """The node to take for the argument `a` of a quotient by the node `divisor` in the log.
        Z3 rewrites arguments ((mod (+ x 1) 2) of the input is (mod (+ 1 x) 2) in the log), and
        the quotients of two nodes are two variables for the checker, whatever the nodes' forms.
        So, in this order: `a` itself when the graph has its quotient by that divisor (the log's
        term is the input's, or one read before); the argument of the first quotient by that divisor whose argument
        has the linear form of `a`; the argument of the first quotient by any divisor with that
        form; `a`. The certificate's assertions are not touched: the log's clauses are read over
        the input's quotients."""
        k = numeral_of(self.g, divisor)
        if k is None or k.denominator != 1 or ("div", (a, int(k))) in self.g.index:
            return a
        form = self.k.lin(a)
        if form is None:
            return a
        while self._scanned < len(self.g.nodes):
            kind, args = self.g.nodes[self._scanned]
            self._scanned += 1
            if kind == "div" and self.k.lin(args[0]) is not None:
                self._arguments.setdefault((self.k.lin(args[0]), args[1]), args[0])
                self._arguments.setdefault((self.k.lin(args[0]), None), args[0])
        return self._arguments.get((form, int(k)), self._arguments.get((form, None), a))

    def quotient_bounds(self, n):
        """The two bounds that define the quotient n of a by k, k * n <= a and a <= k * n + |k| - 1,
        as unit clauses (`d` steps, emitted once): [(literal, clause id)]. Empty for a quotient
        without a definition (an argument that is not an integer-valued linear term)."""
        if n not in self._quotient_bounds:
            a, k = self.g.nodes[n][1]
            scaled = self.g.node("*", [Fraction(k), n], "Int")
            above = self.g.node("+", [scaled, self.g.node("k", [Fraction(abs(k) - 1)], "Int")], "Int")
            found = []
            for atom in (self.g.node("<=", [scaled, a], "Bool"), self.g.node("<=", [a, above], "Bool")):
                if self.k.implies(self.k.defs[n], self.k.target([self.k.lit_key(atom + 1)])):
                    found.append((atom + 1, self.emit("d", [atom + 1], prefix="%d " % n)))
                    self.index(found[-1][1])
            self._quotient_bounds[n] = found
        return self._quotient_bounds[n]

    # congruence lemmas
    def retract(self, start, indexed):
        """Take back the steps emitted since `start` steps (those of `indexed` were indexed)."""
        while len(self.out) > start:
            kind = self.out.pop()[0]
            self.next_id -= 1
            lits = self.clauses.pop(self.next_id)
            if self.next_id in indexed:
                for l in lits:
                    self.occurrences[-l].pop()
            self.stats[kind] -= 1
            if not self.stats[kind]:
                del self.stats[kind]

    def congruence(self, lits, hint):
        """The steps of an euf lemma whose hint has `cc` terms over applications of uninterpreted
        functions: for each (cc (= A B)) a congruence step, then the lemma. Returns the id of the
        lemma's step, or None with nothing emitted.

        The equalities the lemma's complement makes true are its equality premises and, once
        derived, the cc equalities. A congruence step for (= A B) needs, for each pair of
        arguments (x, y) that is not one node, a literal of the key of x = y that is false in its
        clause. That is a premise or an earlier cc equality when one has the key. Otherwise it is
        the node (= x y), added to the graph when new, with a clause that derives it from the
        premises and the cc equalities so far by a linear step (transitivity is a Farkas sum). A
        hint need not list its cc terms in dependency order: those whose arguments do not follow
        yet are tried again after the others. Last, the lemma follows from the premises and the
        cc equalities by a linear step and unit propagation. A cc over an interpreted head needs
        no congruence step: equal sums have equal linear forms, and a cc over `=` (two equality
        atoms with equal arguments) is either an intermediate fact of a linear lemma or the
        lemma's conclusion, which `equality_atoms` derives.

        A pair of Bool arguments (two formula nodes, no linear forms) needs nothing when the two
        have one key ((= x y) and (= y x), which Z3 justifies with a `comm` term). Otherwise Z3's
        congruence closure has merged both with true or both with false, by literals of the
        lemma: those go into the congruence step's clause, where the checker finds the keys of
        both arguments, or of both complements, among the premises.

        The linear step for x = y is asked of the equalities linked to x - y only (those that
        share a variable with it, directly or through one another), and its clause keeps the
        ones the Farkas sums use, so that a lemma with n such pairs costs n small linear
        programs and not n programs over all its premises (a function of 400 arguments, each
        pair equal through a third term: 17 s and 3.1 MB of certificate before). Equalities
        that share no variable with x - y add nothing to a derivation of it unless they
        contradict one another; for that case the cc terms still pending when the linked
        equalities derive no more are tried once more with all of them."""
        g, kn = self.g, self.k.kn
        pending = []
        for a in hint[1:]:
            body = self.log.proofs.get(a) if isinstance(a, str) else None
            if not (isinstance(body, list) and body[0] == "cc"):
                continue
            node = self.log.term(body[1])
            kind, args = g.nodes[node]
            if kind != "=":
                continue
            (ka, xa), (kb, xb) = g.nodes[args[0]], g.nodes[args[1]]
            if ka in refcheck.APPLICATIONS and kb == ka and xa[0] == xb[0] and len(xa) == len(xb):
                # the lemma's own literal for this equality, when it is the same one the other
                # way round: then the congruence step can be the lemma itself
                for l in lits:
                    if l > 0 and g.nodes[l - 1] == ("=", (args[1], args[0])):
                        node, xa, xb = l - 1, xb, xa
                pending.append((node, [(x, y) for x, y in zip(xa[1:], xb[1:]) if x != y]))
        if not pending:
            return None
        start, indexed, helpers = len(self.out), set(), []
        given, premises = {}, []  # key of an equality -> a literal stating it; the literals
        variables, mentions = [], {}  # the variables of each premise; variable -> premises over it

        def premise(key, literal):
            variables.append([v for v, _ in kn[key][1][0]] if kn[key][0] == "eq" else [])
            for v in variables[-1]:
                mentions.setdefault(v, []).append(len(premises))
            premises.append(literal)

        truths = {}  # a key the lemma's complement makes true -> the literal of the lemma saying so
        deciding = set()  # the literals that give the Bool arguments of a congruence step one value
        for l in lits:
            key = self.k.neg(self.k.lit_key(l))
            truths.setdefault(key, l)
            if kn[key][0] == "eq" and kn[key][2] and key not in given:
                given[key] = -l
                premise(key, -l)

        def one_truth_value(x, y):
            """The literals of the lemma that give the formula nodes x and y one truth value
            (none when they have one key or are equivalent ites), or None when no case applies
            (Lean: Z3Checker.propsEq, iteArgsEq)."""
            spelling = refcheck.ite_spelling(g.nodes, x)
            if spelling is not None and spelling == refcheck.ite_spelling(g.nodes, y):
                return []
            if g.nodes[x][0] not in refcheck.PROPOSITIONS or g.nodes[y][0] not in refcheck.PROPOSITIONS:
                return None
            kx, ky = self.k.key(x, True), self.k.key(y, True)
            if kx == ky:
                return []
            for pair in ((kx, ky), (self.k.neg(kx), self.k.neg(ky))):
                if all(kn[k] == ("const", True) or k in truths for k in pair):
                    return [truths[k] for k in pair if kn[k] != ("const", True)]
            return None

        for linked in (True, False):  # False: once more with every premise, for what is left
            progress = True
            while pending and progress:
                progress = False
                for item in list(pending):
                    node, pairs = item
                    mark, guard, steps, derived, bools = len(self.out), [], [], {}, []
                    for x, y in pairs:
                        lx, ly = self.k.lin(x), self.k.lin(y)
                        if lx is None or ly is None:
                            decided = one_truth_value(x, y)
                            if decided is None:
                                guard = None
                                break
                            guard.extend(decided)
                            bools.extend(decided)
                            continue
                        equal = refcheck.norm_eq(refcheck.frac_diff(lx, ly), True)
                        if equal == ("const", True):
                            continue
                        key = self.k.kidx.get(equal)
                        stated = given.get(key, derived.get(key))
                        if stated is None:
                            over = [v for v, _ in equal[1][0]] if equal[0] == "eq" else []
                            near = linked_premises(over, variables, mentions) if linked else range(len(premises))
                            stated = g.node("=", [x, y], "Bool") + 1
                            cid = self.theory([-premises[i] for i in near] + [stated], trim=True)
                            if cid is None:
                                guard = None
                                break
                            steps.append(cid)
                            derived[self.k.lit_key(stated)] = stated
                        guard.append(-stated)
                    if guard is None:
                        self.retract(mark, indexed)  # a later round has more cc equalities
                        continue
                    helpers.extend(steps)
                    deciding.update(bools)
                    helpers.append(self.emit("c", list(dict.fromkeys(guard)) + [node + 1]))
                    given.update(derived)
                    key = self.k.lit_key(node + 1)
                    given.setdefault(key, node + 1)
                    premise(key, node + 1)
                    pending.remove(item)
                    progress = True
        if len(helpers) == 1 and sorted(self.clauses[helpers[0]]) == sorted(lits):
            return helpers[0]  # one congruence from the lemma's premises: the step is the lemma
        for cid in helpers:
            self.index(cid)
            indexed.add(cid)
        h = propagate(self.clauses, lits, helpers, self.occurrences)
        if h is None:
            # A literal that decides a Bool argument has no part in the linear step unless it is
            # linear itself. One that is a false equality (the atom (= y 1) for the argument
            # (= y 1) against false) is a disequality premise, and a linear step takes one: the
            # step is tried without those, then with each (the lemma may refute that atom). Last
            # the whole clause, when it is none of these: it may be a tautology by its keys over
            # a literal that is not linear (not (r <=> A = B) or r, with the cc equality A = B).
            whole = list(dict.fromkeys(lits + [-p for p in premises]))
            clause = [l for l in whole if kn[self.k.lit_key(l)][0] in ("le", "lt", "eq", "const")]
            apart = [l for l in clause if l in deciding
                     and kn[self.k.lit_key(l)][0] == "eq" and kn[self.k.lit_key(l)][2]]
            rest = [l for l in clause if l not in apart]
            final, tried = None, set()
            for attempt in [rest] + [rest + [l] for l in apart] + [whole]:
                if frozenset(attempt) in tried:
                    continue
                tried.add(frozenset(attempt))
                final = self.theory(attempt)
                if final is not None:
                    break
            if final is not None:
                self.index(final)
                indexed.add(final)
                h = propagate(self.clauses, lits, helpers + [final], self.occurrences)
        if h is None:
            self.retract(start, indexed)
            return None
        return self.emit("r", lits, " ; " + " ".join(map(str, h)))

    def equality_atoms(self, lits):
        """The steps of an euf lemma that concludes an equivalence of two equality atoms: Z3's
        congruence of `=` itself, (not (= a b)) or (= (= c a) (= c b)), which it states as a
        clause once a refutation has used it often (dynamic Ackermannization; the hint is
        (euf (= a b) (not I) (cc I)) for the conclusion I). Returns the id of the lemma's step,
        or None with nothing emitted.

        The lemma is derived, not assumed: with P the other literals and E, F the two atoms,
        the clauses P or (not E) or F and P or E or (not F) are linear lemmas (transitivity is a
        Farkas sum; the false atom is a disequality, so each is a step with a split), the
        clauses I or E or F and I or (not E) or (not F) are tautologies by the key of the
        equivalence, and two unit propagations give the lemma: the first over the case that E
        is false, the second from its result. Only the clause `lits` is read: a clause that is
        no congruence has no such linear lemmas, whatever its hint says. (`infer` calls this
        for the logged clause and, when Z3 left a premise that is true at level 0 out of it,
        for the clause its hint lists, from which the logged one is then to follow by unit
        propagation.) Atoms over formulas (an equality of two equivalences) are not read."""
        g = self.g
        for conclusion in lits:
            if conclusion <= 0 or g.nodes[conclusion - 1][0] != "<=>":
                continue
            sides = [strip(g, a + 1) for a in g.nodes[conclusion - 1][1]]
            if not all(positive and g.nodes[node][0] == "=" for node, positive in sides):
                continue
            first, second = (node + 1 for node, _ in sides)
            rest = [l for l in lits if l != conclusion]
            start, steps = len(self.out), []
            for clause in (rest + [-first, second], rest + [first, -second]):
                steps.append(self.theory(list(dict.fromkeys(clause))))
                if steps[-1] is None:
                    break
            else:
                for clause in ([conclusion, first, second], [conclusion, -first, -second]):
                    clause = list(dict.fromkeys(clause))
                    if self.k.valid([self.k.lit_key(l) for l in clause]):
                        steps.append(self.emit("t", clause))
            if len(steps) == 4:
                # the four are this lemma's reasons only and are not indexed: later steps use
                # the lemma. A lemma that has E or its complement among its literals needs no
                # case
                h = propagate(self.clauses, lits, steps, self.occurrences)
                if h is None:
                    case = lits + [first]
                    h = propagate(self.clauses, case, steps, self.occurrences)
                    if h is not None:
                        steps.append(self.emit("r", case, " ; " + " ".join(map(str, h))))
                        h = propagate(self.clauses, lits, steps[::-1], self.occurrences)
                if h is not None:
                    return self.emit("r", lits, " ; " + " ".join(map(str, h)))
            self.retract(start, ())
        return None

    def fail(self, lits, reason):
        # the reason may hold a hint's name from the log: joined on whitespace, as a name of a node is
        reason = " ".join(reason.split())
        self.stats.setdefault("fail_reasons", {}).setdefault(reason, 0)
        self.stats["fail_reasons"][reason] += 1
        return self.emit("x", lits, " ; " + reason)


def cdcl(norm, target, local, conflict_limit, theory_limit=0):
    """CDCL over the clauses `local` of the normalizer, under the complement of `target`. Each
    learned clause, with `target` added, is emitted as a RUP step whose hint is its resolution
    chain in trail order; the last step is `target` itself. Returns its id, or None."""
    clauses = {cid: norm.clauses[cid] for cid in local}
    watches = {}
    # the atoms of `target` too: one that no clause mentions is assigned all the same, and the
    # search is over when every variable is
    variables = sorted({abs(l) for c in clauses.values() for l in c} | {abs(l) for l in target})
    value, level, reason, trail, lims = {}, {}, {}, [], []
    root_order = {}
    activity, bump = dict.fromkeys(variables, 0.0), [1.0]
    # The next decision is the unassigned variable of the largest activity, the smaller one on a
    # tie. `heap` holds an entry (-activity, variable) for every unassigned variable, and `queued`
    # the activity of a variable's newest entry while that entry is in the heap; any other entry
    # is stale. An activity changes only while its variable is assigned, so the entries are kept
    # up to date where a variable is unassigned, and a decision costs the entries it pops, not a
    # pass over the variables. A stale entry stays in the heap until it is popped, and a bumped
    # variable leaves one at its next unassignment, so their number grows with the conflicts:
    # past `heap_limit` entries a backjump rebuilds the heap from the current ones (at most one
    # per variable), which keeps it within a multiple of the variables at a constant cost per
    # entry pushed.
    heap = [(0.0, v) for v in variables]
    queued = dict.fromkeys(variables, 0.0)
    heap_limit = 4 * len(variables) + 64
    qhead = [0]

    def val(l):
        v = value.get(abs(l))
        return None if v is None else v == (l > 0)

    def assign(l, r):
        v = abs(l)
        value[v], level[v], reason[v] = l > 0, len(lims), r
        # Backjumps never remove these assignments or change their trail positions.
        if not lims and r is not None:
            root_order[v] = len(trail)
        trail.append(l)

    def backjump(to):
        """Unassign the levels above `to`; each variable unassigned has a current heap entry."""
        while trail and level[abs(trail[-1])] > to:
            v = abs(trail.pop())
            del value[v], level[v], reason[v]
            if queued.get(v) != activity[v]:
                queued[v] = activity[v]
                heapq.heappush(heap, (-activity[v], v))
        if len(heap) > heap_limit:
            heap[:] = [entry for entry in heap if queued.get(entry[1]) == -entry[0]]
            heapq.heapify(heap)
        del lims[to:]
        qhead[0] = min(qhead[0], len(trail))

    def decision():
        """The unassigned variable of the largest activity (there is one), off the heap."""
        while True:
            a, v = heapq.heappop(heap)
            if queued.get(v) == -a:
                del queued[v]
                if v not in value:
                    return v

    def attach(cid, first=0, second=1):
        # Reorder only the watch copy, not the clause used by conflict analysis and RUP.
        c = list(clauses[cid])
        c[0], c[first] = c[first], c[0]
        if second == 0:
            second = first
        c[1], c[second] = c[second], c[1]
        watch = [cid, c, 2]
        watches.setdefault(c[0], []).append(watch)
        watches.setdefault(c[1], []).append(watch)

    def propagate_local():
        while qhead[0] < len(trail):
            false_lit = -trail[qhead[0]]
            qhead[0] += 1
            bucket = watches.get(false_lit)
            if bucket is None:
                continue
            kept = 0
            for i, watch in enumerate(bucket):
                cid, c, cursor = watch
                other_pos = c[0] == false_lit
                other = c[other_pos]
                v = val(other)
                if v is not True:
                    # Resume where the last replacement stopped, wrapping to reconsider
                    # literals that may have become unassigned on a backjump.
                    end = len(c)
                    j = cursor
                    for _ in range(end - 2):
                        if j == end:
                            j = 2
                        x = c[j]
                        if val(x) is not False:
                            c[not other_pos], c[j] = x, false_lit
                            watch[2] = j + 1
                            watches.setdefault(x, []).append(watch)
                            break
                        j += 1
                    else:
                        if v is False:
                            # Keep this watch and the entries not yet visited.
                            del bucket[kept:i]
                            return cid
                        assign(other, cid)
                        bucket[kept] = watch
                        kept += 1
                    continue
                bucket[kept] = watch
                kept += 1
            del bucket[kept:]
        return None

    def level0_reasons(seed_clauses):
        """Reasons of the level-0 implied variables the clauses depend on, in trail order."""
        need, pending = set(), [x for c in seed_clauses for x in clauses[c]]
        while pending:
            v = abs(pending.pop())
            if v in root_order and v not in need:
                need.add(v)
                pending.extend(clauses[reason[v]])
        return [reason[v] for v in sorted(need, key=root_order.__getitem__)]

    def emit(lits, chain):
        cid = norm.emit("r", lits, " ; " + " ".join(map(str, level0_reasons(chain) + chain)))
        norm.index(cid)
        clauses[cid] = lits
        return cid

    for l in target:
        assign(-l, None)
    for cid, c in clauses.items():
        if len(c) >= 2:
            attach(cid)
        elif not c or val(c[0]) is False:
            return emit(target, [cid])
        elif val(c[0]) is None:
            assign(c[0], cid)

    # A signed literal keeps its normalized premise across backjumps. Cache
    # non-arithmetic literals too (as empty tuples), on demand for theory search.
    theory_premises = {}

    def theory_conflict():
        """A Farkas lemma refuting the arithmetic literals of the current model, emitted and added
        to the clauses (all its literals false now); its id, or None if they are consistent."""
        kn = norm.k.kn
        plain, diseqs = [], []
        for v, b in value.items():
            l = v if b else -v
            p = theory_premises.get(l)
            if p is None:
                p = kn[norm.k.lit_key(l)]
                theory_premises[l] = p = p if p[0] in ("le", "lt", "eq") else ()
            if p:
                (diseqs if p[0] == "eq" and not p[2] else plain).append((l, p))
        core = arithmetic_conflict(plain, diseqs)
        if core is None:
            return None
        lemma = [-l for l in core]
        cid = norm.theory(lemma)
        if cid is None:
            return None
        norm.index(cid)
        clauses[cid] = lemma
        if len(lemma) >= 2:
            # The lemma is already false. Watch its highest levels so it is not
            # left with two false watches after the conflict's backjump.
            first, second = heapq.nlargest(2, range(len(lemma)), key=lambda i: level[abs(lemma[i])])
            attach(cid, first, second)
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
                backjump(top)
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
            second = max(range(1, len(learnt)), key=lambda i: level[abs(learnt[i])], default=0)
            backjump(level[abs(learnt[second])] if second else 0)
            if len(clauses[cid]) >= 2:
                attach(cid, second=second or 1)
            assign(-p, cid)
            continue
        v = decision()
        lims.append(len(trail))
        assign(-v, None)


def hint_literals(log, hint):
    """The literals of a theory hint (coefficients and annotations dropped)."""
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
    watches = {} if pool is not None else None
    queue = [] if pool is not None else [-l for l in lits]
    conflict = None

    def assign(l, cid):
        value[l], value[-l] = True, False
        reason[l] = cid
        order.append(cid)
        queue.append(l)

    def visit(cid):
        nonlocal conflict
        open_lit = None
        clause = clauses[cid]
        remaining = iter(clause) if watches is not None else clause
        for l in remaining:
            v = value.get(l)
            if v is True:
                return False
            if v is None:
                if open_lit is not None and open_lit != l:
                    if watches is not None:
                        watch = [open_lit, l, remaining, cid]
                        watches.setdefault(open_lit, []).append(watch)
                        watches.setdefault(l, []).append(watch)
                    return False
                open_lit = l
        if open_lit is None:
            conflict = cid
            return True
        assign(open_lit, cid)
        return False

    if watches is not None:
        # Seed in pool order. After that only a falsified watch can make a clause unit.
        for cid in dict.fromkeys(pool):
            if cid in clauses and visit(cid):
                break
        while conflict is None and queue:
            false_lit = -queue.pop()
            for watch in watches.pop(false_lit, ()):
                a, b, remaining, cid = watch
                other = b if a == false_lit else a
                v = value.get(other)
                if v is True:
                    continue
                # Earlier literals are false or are the other watch: resume the scan.
                for l in remaining:
                    w = value.get(l)
                    if l != other and w is not False:
                        watch[0], watch[1] = other, l
                        # A true literal needs no wakeup, but still blocks the other watch.
                        if w is None:
                            watches.setdefault(l, []).append(watch)
                        break
                else:
                    if v is False:
                        conflict = cid
                        break
                    assign(other, cid)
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


def used_premises(lits, vectors, keep=None):
    """The literals of a lemma whose premises have a nonzero multiplier in one of its Farkas
    `vectors` (and the literal at position `keep`), with the vectors cut to them."""
    positions = [i for i in range(len(lits)) if i == keep or any(v[i] for v in vectors)]
    return [lits[i] for i in positions], [[v[i] for i in positions] for v in vectors]


def linked_premises(over, variables, mentions):
    """The positions, in order, of the premises linked to the variables `over`: a premise over
    one of them, or over a variable of a linked premise. variables: the variables of each
    premise; mentions: variable -> the positions of the premises over it."""
    seen, found, todo = set(over), set(), list(over)
    while todo:
        for i in mentions.get(todo.pop(), ()):
            if i not in found:
                found.add(i)
                for v in variables[i]:
                    if v not in seen:
                        seen.add(v)
                        todo.append(v)
    return sorted(found)


def arithmetic_conflict(plain, diseqs):
    """Signed literals refuted by a Farkas sum or by splitting one disequality.

    The plain premises are nonconstant bounds and equalities. Disjoint
    components cannot help cancel one another's variables. If the plain
    components are feasible, a split only needs those touched by its linear
    form, which may link several components.
    """
    parent = {}

    def root(v):
        while v in parent:
            p = parent[v]
            if p in parent:
                parent[v] = parent[p]
            v = p
        return v

    for _, p in plain:
        terms = p[1][0]
        if len(terms) > 1:
            first = root(terms[0][0])
            for v, _ in terms[1:]:
                other = root(v)
                if other != first:
                    parent[other] = first

    groups = {}
    for i, (_, p) in enumerate(plain):
        terms, _ = p[1]
        groups.setdefault(root(terms[0][0]), []).append(i)
    # Try small conflicts first; many need only elimination or a difference cycle.
    for indices in sorted(groups.values(), key=len):
        if len(indices) == 1:
            continue  # one nonconstant bound or equality has a rational solution
        coeffs = farkas([plain[i][1] for i in indices])
        if coeffs is not None:
            return [plain[i][0] for i, c in zip(indices, coeffs) if c]

    for l, p in diseqs:
        t = p[1]
        touched = {root(v) for v, _ in t[0]}
        indices = sorted(i for v in touched for i in groups.get(v, ()))
        if not indices:
            continue
        ps = [plain[i][1] for i in indices]
        c1 = farkas(ps + [refcheck.norm_lt(t)])
        c2 = farkas(ps + [refcheck.norm_lt(refcheck.lin_neg(t))]) if c1 is not None else None
        if c1 is not None and c2 is not None:
            return [plain[i][0] for i, a, b in zip(indices, c1, c2) if a or b] + [l]
    return None


def lp_columns(premises):
    """The coefficients of the premises (key tuples) by variable, for an LP over one unknown per
    premise: variable -> [(position, coefficient)], and the [(position, constant)] of the
    premises with a constant. Zeros and constant premises are left out, so that an LP is
    written in the size of the premises, not in their number times the number of variables."""
    columns, constants = {}, []
    for i, p in enumerate(premises):
        if p[0] == "const":
            continue
        for v, c in p[1][0]:
            if c:
                columns.setdefault(v, []).append((i, c))
        if p[1][1]:
            constants.append((i, p[1][1]))
    return columns, constants


def lp_number(c):
    """SMT-LIB text of a rational number, exact: an integer (every coefficient of refcheck's
    linear forms is one) or anything else Fraction takes, never rounded."""
    if type(c) is not int:
        c = Fraction(c)
        if c.denominator != 1:
            return "(/ %s %d.0)" % (lp_number(c.numerator), c.denominator)
        c = c.numerator
    return "%d.0" % c if c >= 0 else "(- %d.0)" % -c


def lp_sum(terms):
    """SMT-LIB text of the sum of c * y_i over the (i, c) of `terms`, c a rational number."""
    parts = ["(* %s y%d)" % (lp_number(c), i) for i, c in terms]
    return "(+ %s)" % " ".join(parts) if len(parts) > 1 else parts[0] if parts else "0.0"


def lp_solver(count, constraints):
    """A z3 solver with the constraints (SMT-LIB texts) asserted over the real unknowns y0 ..
    y<count - 1>. The LP goes to z3 as one text: a term built through the Python API costs
    hundreds of Python-level calls, which was all the time of a query."""
    s = z3.Solver()
    s.from_string("".join(["(declare-const y%d Real)\n" % i for i in range(count)]
                          + ["(assert %s)\n" % c for c in constraints]))
    return s


def lp_rational(term):
    """Read an exact rational from Z3's SMT-LIB model printer."""
    if isinstance(term, str):
        return Fraction(term)
    if len(term) == 2 and term[0] == "-":
        return -lp_rational(term[1])
    if len(term) == 3 and term[0] == "/":
        return lp_rational(term[1]) / lp_rational(term[2])
    raise ValueError("unexpected LP model value: %r" % (term,))


def lp_values(model, positions):
    """Read the LP's Real constants in bulk, then return Fractions in the requested order."""
    values = {}
    zero = Fraction(0)
    for definition in iter_sexpressions(model.sexpr()):
        if (not isinstance(definition, list) or len(definition) != 5
                or definition[0] != "define-fun" or definition[2:4] != [[], "Real"]
                or not isinstance(definition[1], str) or not re.fullmatch(r"y[0-9]+", definition[1])):
            raise ValueError("unexpected LP model definition: %r" % (definition,))
        i = int(definition[1][1:])
        term = definition[4]
        magnitude = term[1] if isinstance(term, list) and len(term) == 2 and term[0] == "-" else term
        if isinstance(magnitude, str) and magnitude.endswith("?"):
            values[i] = model.eval(z3.Real(definition[1], ctx=model.ctx)).as_fraction()
        else:
            values[i] = zero if term == "0.0" else lp_rational(term)
    # A missing Real constant is unconstrained and model completion would give it zero.
    return [values.get(i, zero) for i in positions]


class Equalities:
    """The equalities t = 0 among premises (key tuples), solved by exact elimination: what
    `farkas` asks when at most one premise is a bound. With no second bound nothing is
    optimized: the equalities contradict one another, or the bound's form is a sum of them and
    a constant on the wrong side, or there are no multipliers. No z3 solver is made for that
    (the solver around an LP of a few rows was most of the normalizer's time on lemmas over
    equalities: the two sides of every `s` step).

    `rows` takes a variable v to an equality v + others + constant = 0 whose other variables
    are all larger: (others, constant, sum). A row is made from each equality that the rows
    before it do not imply, with their variables eliminated from it; a later row's variable
    is eliminated from an earlier row only when that row is used (`settled`), so a chain of
    equalities x0 = x1 = ... = xn costs about its length in any order. `sums` says what each
    row is a sum of: (position, scale, [(sum, factor)]) is scale * (the premise at `position`,
    if any, + factor * an earlier sum, ...). The multipliers of the premises are read off
    that at the end (`multipliers`): kept by row they would be the square of a chain's length.
    Numbers are integers until a coefficient other than 1 or -1 is divided by (Fractions
    then). Premises that are no equalities are passed over: the caller sees to them."""

    def __init__(self, premises):
        self.premises = premises
        self.rows = {}
        self.sums = []
        self.contradiction = None  # multipliers that sum the equalities to a positive constant
        for i, p in enumerate(premises):
            if p[0] != "eq" or not p[2]:
                continue
            form, constant, used = self.reduced(p[1])
            if not form:
                if constant:
                    self.contradiction = self.multipliers([i], used, 1 if constant > 0 else -1)
                    return
                continue
            v = min(form)
            f = form.pop(v)
            scale = f if f == 1 or f == -1 else 1 / Fraction(f)
            self.sums.append((i, scale, used))
            self.rows[v] = ({w: c * scale for w, c in form.items()}, constant * scale, len(self.sums) - 1)

    def settled(self, v):
        """The row of v with no variable of another row in it: the rows of such variables are
        settled first and then subtracted, and the row is kept that way. Without recursion: a
        chain is as deep as it is long."""
        rows, todo = self.rows, [v]
        while todo:
            u = todo[-1]
            others, constant, total = rows[u]
            inner = [w for w in others if w in rows]
            unsettled = [w for w in inner if any(x in rows for x in rows[w][0])]
            if unsettled:
                todo.extend(unsettled)
                continue
            todo.pop()
            if inner:
                form, used = dict(others), [(total, 1)]
                for w in inner:
                    constant = self.subtract(form, constant, used, w)
                self.sums.append((None, 1, used))
                rows[u] = (form, constant, len(self.sums) - 1)
        return rows[v]

    def subtract(self, form, constant, used, v):
        """Eliminate v from the form (variable -> coefficient, changed in place) by the row of
        v, which is settled; the new constant. `used` gets the row's sum and its factor."""
        others, shift, total = self.rows[v]
        f = form.pop(v)
        for w, c in others.items():
            c = form.get(w, 0) - f * c
            if c:
                form[w] = c
            else:
                del form[w]
        used.append((total, -f))
        return constant - f * shift

    def reduced(self, linear):
        """The linear form (refcheck's: sorted (variable, coefficient) pairs and a constant) with
        the rows' variables eliminated: variable -> coefficient, the constant, and the sums
        subtracted, [(sum, factor)]."""
        form, constant, used = {v: c for v, c in linear[0] if c}, linear[1], []
        for v in [v for v in form if v in self.rows]:  # a settled row brings in no such variable
            self.settled(v)
            constant = self.subtract(form, constant, used, v)
        return form, constant, used

    def multipliers(self, positions, used, sign=1):
        """Integer multipliers, one per premise, of sign * (the premises at `positions` + factor
        * sum, ... over `used`): each sum is replaced by what it is a sum of, the latest first,
        and the result is scaled by its least common denominator."""
        weights = [0] * len(self.sums)
        for j, c in used:
            weights[j] += sign * c
        found = dict.fromkeys(positions, sign)
        for k in range(len(weights) - 1, -1, -1):
            weight = weights[k]
            if weight:
                i, scale, parts = self.sums[k]
                weight *= scale
                if i is not None:
                    found[i] = weight  # one row at most is made from a premise
                for j, c in parts:
                    weights[j] += weight * c
        scale = 1
        for c in found.values():
            scale = scale * c.denominator // math.gcd(scale, c.denominator)
        return [int(found.get(j, 0) * scale) for j in range(len(self.premises))]

    def refutation(self, position=None):
        """Multipliers as `farkas` returns them for the equalities and the premise at
        `position`, a bound t <= 0 or t < 0 (None: the equalities alone). None when the
        equalities have a solution where the bound holds."""
        if self.contradiction is not None or position is None:
            return self.contradiction
        bound = self.premises[position]
        form, constant, used = self.reduced(bound[1])
        if form or constant < 0 or (constant == 0 and bound[0] != "lt"):
            return None
        return self.multipliers([position], used)


def difference_form(pairs):
    """Whether the (variable, coefficient) pairs of a linear form are those of a difference
    bound: x - y, x or -x alone, or no variable."""
    if len(pairs) == 2:
        return pairs[0][1] in (1, -1) and pairs[0][1] + pairs[1][1] == 0
    return not pairs or (len(pairs) == 1 and pairs[0][1] in (1, -1))


def parent_cycle(parent, nodes):
    """The links of a cycle among `parent` (node -> the link (tail, ...) that last lowered the
    node's distance, or None), or None when there is no cycle. `nodes` has every node with a
    link in `parent`, and the search costs their number."""
    walk = {}
    for start in nodes:
        v = start
        while parent[v] is not None and v not in walk:
            walk[v] = start
            v = parent[v][0]
        if parent[v] is not None and walk[v] == start:  # this walk came back to v
            cycle, u = [parent[v]], parent[v][0]
            while u != v:
                cycle.append(parent[u])
                u = parent[u][0]
            return cycle
    return None


def negative_cycle(premises, bounds):
    """Multipliers as `farkas` returns them, or None, for premises that are all difference
    bounds (`difference_form`): the bounds x - y + c <= 0 or < 0 at the positions `bounds`,
    equalities x - y + c = 0, true constants. No z3 solver is made (a lemma of difference
    logic is such a query, and a solver for each was most of the normalizer's time on QF_IDL
    files).

    The equalities are eliminated from each bound (`Equalities`: a difference equality puts a
    variable and a constant in the place of another variable, so a bound stays a difference
    bound). A bound with no variable left is a contradiction by itself or holds. Any other is
    an edge of a graph over the variables and one node for zero: x - y + c <= 0 goes from y to
    x with the weight (-c, 0), a strict bound with (-c, -1), pairs that are compared and added
    as such. The bounds have a solution exactly when no cycle has a weight below (0, 0), and
    the bounds of such a cycle sum to a contradiction with the multiplier 1 each (the
    multipliers of the equalities used in them are `Equalities.multipliers`).

    The cycle is looked for in three steps, so that a query costs about its size unless many
    cycles cross one another:
    - nodes with no edge in or no edge out are on no cycle and are left out, again and again
      (a chain of bounds beside the cycle goes that way);
    - a node left with one edge in and one out is passed through: the edges from one node
      with another count of edges (a hub) to the next are one link, with their weights added.
      A cycle with no hub on it, or with one, is tested by itself (a lemma is such a cycle);
    - over the hubs and the links between them, Bellman-Ford from the distance (0, 0)
      everywhere: a round lowers the distances over the links out of the nodes that the round
      before lowered, and the search ends when a round lowers none (a solution) or when the
      links that last lowered each node (`parent`) have a cycle among them, which then has a
      negative weight. The cycle is looked for when a round has passed as many links as there
      are hubs since the last look, and after every round from the round with the number of
      the hubs on: a distance lowered in that round means there is such a cycle then. A look
      walks the hubs only (`parent_cycle`), so the looks cost no more than the rounds between
      them, whatever the number of nodes passed through."""
    solved = Equalities(premises)
    if solved.contradiction is not None:
        return solved.contradiction
    answer = lambda edges: solved.multipliers([e[3] for e in edges], [u for e in edges for u in e[4]])
    nodes, edges = {}, []  # (tail, head, weight, position, the sums of equalities subtracted)
    for i in bounds:
        form, constant, used = solved.reduced(premises[i][1])
        weight = (-constant, -1 if premises[i][0] == "lt" else 0)
        if not form:
            if weight < (0, 0):
                return answer([(None, None, weight, i, used)])
            continue
        ends = [None, None]  # the variable with -1, the one with 1; None is the node for zero
        for v, c in form.items():
            ends[c == 1] = v
        edges.append((nodes.setdefault(ends[0], len(nodes)), nodes.setdefault(ends[1], len(nodes)), weight, i, used))
    count = len(nodes)
    leaving, entering = [[] for _ in range(count)], [[] for _ in range(count)]
    for e in edges:
        leaving[e[0]].append(e)
        entering[e[1]].append(e)
    outs, ins = [len(found) for found in leaving], [len(found) for found in entering]
    dead, todo = [False] * count, [v for v in range(count) if not outs[v] or not ins[v]]
    while todo:
        v = todo.pop()
        if dead[v]:
            continue
        dead[v] = True
        for e in leaving[v]:
            if not dead[e[1]]:
                ins[e[1]] -= 1
                if not ins[e[1]]:
                    todo.append(e[1])
        for e in entering[v]:
            if not dead[e[0]]:
                outs[e[0]] -= 1
                if not outs[e[0]]:
                    todo.append(e[0])
    live = [v for v in range(count) if not dead[v]]
    for v in live:
        if len(leaving[v]) != outs[v]:
            leaving[v] = [e for e in leaving[v] if not dead[e[1]]]
    hub = [not dead[v] and (outs[v] != 1 or ins[v] != 1) for v in range(count)]
    links = [[] for _ in range(count)]  # of a hub: (the hub, the next hub, weight, edges)
    passed = [False] * count
    for start in [v for v in live if hub[v]] + [v for v in live if not hub[v]]:
        if passed[start]:
            continue
        hub[start] = True  # or a node of a cycle without a hub: the cycle is a link to itself
        for e in leaving[start]:
            chain, v = [e], e[1]
            while not hub[v]:
                passed[v] = True
                chain.append(leaving[v][0])
                v = leaving[v][0][1]
            weight = (sum(e[2][0] for e in chain), sum(e[2][1] for e in chain)) if len(chain) > 1 else chain[0][2]
            if v != start:
                links[start].append((start, v, weight, chain))
            elif weight < (0, 0):
                return answer(chain)
    active = [v for v in live if links[v]]
    hubs = [v for v in live if hub[v]]  # the nodes a link ends at are among them
    distance, parent, listed = [(0, 0)] * count, [None] * count, [False] * count
    rounds = scanned = 0
    while active:
        rounds += 1
        lowered = []
        for v in active:
            d = distance[v]
            for link in links[v]:
                new = (d[0] + link[2][0], d[1] + link[2][1])
                if new < distance[link[1]]:
                    if not listed[link[1]]:
                        listed[link[1]] = True
                        lowered.append(link[1])
                    distance[link[1]], parent[link[1]] = new, link
            scanned += len(links[v])
        for v in lowered:
            listed[v] = False
        active = lowered
        if active and (scanned >= len(hubs) or rounds >= len(hubs)):
            scanned = 0
            cycle = parent_cycle(parent, hubs)
            if cycle is not None:
                return answer([e for link in cycle for e in link[3]])
    return None


def farkas(premises):
    """Nonnegative integer multipliers (any sign on equalities) that sum the premises t_i <= 0,
    t_i < 0 and t_i = 0 to a contradiction (no variable left, and a positive constant, or zero with
    a strict premise used), or None. Equalities and at most one bound are solved by elimination
    (`Equalities`), difference bounds by a cycle of negative weight (`negative_cycle`);
    anything else is an exact rational LP through z3, one equation per variable over the
    premises that mention it. A disequality t_i != 0 among the premises is no part of a sum:
    its multiplier is 0 (and the query is an LP)."""
    for i, p in enumerate(premises):  # a false constant premise alone suffices
        if p[0] == "const" and not p[1]:
            return [1 if j == i else 0 for j in range(len(premises))]
    bounds = [i for i, p in enumerate(premises) if p[0] in ("le", "lt")]
    if all(p[0] in ("le", "lt", "const") or (p[0] == "eq" and p[2]) for p in premises):
        if len(bounds) <= 1:
            return Equalities(premises).refutation(bounds[0] if bounds else None)
        if all(p[0] == "const" or difference_form(p[1][0]) for p in premises):
            return negative_cycle(premises, bounds)
    columns, constants = lp_columns(premises)
    strict = [i for i, p in enumerate(premises) if p[0] == "lt"]
    rows = ["(>= y%d 0.0)" % i for i, p in enumerate(premises) if p[0] in ("le", "lt")]
    # no multiplier on a true constant, nor on a disequality (the sum of two is no equality)
    rows += ["(= y%d 0.0)" % i for i, p in enumerate(premises) if p[0] == "const" or (p[0] == "eq" and not p[2])]
    rows += ["(= %s 0.0)" % lp_sum(columns[v]) for v in sorted(columns)]
    const = lp_sum(constants)
    for use_strict in ([False, True] if strict else [False]):
        if use_strict:
            goal = ["(>= %s 0.0)" % const, "(>= %s 1.0)" % lp_sum([(i, 1) for i in strict])]
        else:
            goal = ["(>= %s 1.0)" % const]
        s = lp_solver(len(premises), rows + goal)
        if s.check() != z3.sat:
            continue
        values = lp_values(s.model(), range(len(premises)))
        scale = 1
        for v in values:
            scale = scale * v.denominator // math.gcd(scale, v.denominator)
        return [int(v * scale) for v in values]
    return None


# The search of `Normalizer.rounded` gives up after this many atoms for one lemma, or this many
# on one branch: counts, so that a run does not depend on the machine. (A branch grows without
# end where the rational solutions are unbounded and only a sum of bounds is rounded:
# 1 - u <= 4x - 4y <= 3 + w with u <= 0 and w <= 0.)
ROUNDED_SPLITS = 256
ROUNDED_DEPTH = 32


def split_tree(premises, budget, depth=0):
    """A refutation over the integers of the premises (key tuples: t <= 0, t = 0 over integer
    forms, constants), or None. It is ("f", multipliers) when a Farkas sum of the premises is a
    contradiction, else ("split", d, k, below, above): refutations of the premises with
    d.x <= k and of the premises with d.x >= k + 1, the last premise of each.

    The atom is, first, a sum of the premises that has to be rounded: the equalities among them
    and the bounds that hold with equality in every rational solution put some d.x strictly
    between k and k + 1 (`rounded_sum`), and then both sides are Farkas sums. Second, a bound
    that those equalities round: they have integer roots, but none where a further bound
    t <= 0 holds with equality (x = 4y and x + 4z <= 3, that is 4(y + z) <= 3). `rounded_sum`
    of the equalities and t = 0 then gives the atom (y + z <= 0): the bound refutes one side of
    it by a Farkas sum, and on the other side the atom is the bound moved to the next integer
    point. An atom the branch has already is passed over. Failing both it is x <= k for the
    first variable x with a fractional value in a rational solution of the premises, k the
    integer below that value (branch and bound; Gomory cuts over bounded variables are refuted
    this way). None when a rational solution is an integer one, when budget[0], the number of
    atoms left for the whole tree, is used up, or on a branch that is ROUNDED_DEPTH atoms
    deep."""
    coeffs = farkas(premises)
    if coeffs is not None:
        return ("f", coeffs)
    if budget[0] <= 0 or depth >= ROUNDED_DEPTH:
        return None
    budget[0] -= 1
    rows = [p for p in premises if p[0] != "const"]
    tight = implicit_equalities(rows)
    equalities = [p[1] for i, p in enumerate(rows) if p[0] == "eq" or i in tight]
    sides = lambda d, k: (refcheck.norm_le((d, -k)), refcheck.norm_le((refcheck.lin_neg((d, 0))[0], k + 1)))
    found = rounded_sum(equalities)
    if found is None and equalities:
        for i, p in enumerate(rows):
            if p[0] == "le" and i not in tight:
                found = rounded_sum(equalities + [p[1]])
                if found is not None and not set(sides(*found)) & set(premises):
                    break  # an atom this branch does not have yet
                found = None
    if found is None:
        point = rational_point(rows)
        fractional = [v for v in sorted(point or ()) if point[v].denominator != 1]
        if not fractional:
            return None
        found = ((fractional[0], 1),), math.floor(point[fractional[0]])
    direction, bound = found
    low, high = sides(direction, bound)
    below = split_tree(premises + [low], budget, depth + 1)
    above = below and split_tree(premises + [high], budget, depth + 1)
    return ("split", direction, bound, below, above) if below and above else None


def rational_point(premises):
    """A rational solution of the premises t <= 0 and t = 0, variable -> Fraction, or None.
    Which solution z3 returns decides the atoms of `split_tree`, so the solver has a z3 context
    of its own: the answer does not depend on what the process did with z3 before."""
    variables = sorted({v for p in premises for v, _ in p[1][0]})
    context = z3.Context()
    xs = {v: z3.Real("x%d" % v, context) for v in variables}
    s = z3.Solver(ctx=context)
    for p in premises:
        t = z3.Sum([c * xs[v] for v, c in p[1][0]]) + p[1][1]
        s.add(t <= 0 if p[0] == "le" else t == 0)
    if s.check() != z3.sat:
        return None
    m = s.model()
    return {v: Fraction(str(m.eval(xs[v], model_completion=True).as_fraction())) for v in variables}


def implicit_equalities(premises):
    """The positions of the premises t_i <= 0 that every rational solution of the premises
    (t_i <= 0 or t_i = 0) satisfies with equality: those with a positive multiplier in a
    combination of the premises that is identically zero (3 - x - y <= 0 and x + y - 3 <= 0).
    One LP per round, and every round finds a premise more."""
    bounds = [i for i, p in enumerate(premises) if p[0] == "le"]
    columns, constants = lp_columns(premises)
    rows = ["(>= y%d 0.0)" % i for i in bounds]
    rows += ["(= %s 0.0)" % lp_sum(columns[v]) for v in sorted(columns)]
    rows.append("(= %s 0.0)" % lp_sum(constants))
    found = set()
    while len(found) < len(bounds):
        s = lp_solver(len(premises), rows + ["(>= %s 1.0)" % lp_sum([(i, 1) for i in bounds if i not in found])])
        if s.check() != z3.sat:
            break
        found.update(i for i, y in zip(bounds, lp_values(s.model(), bounds)) if y > 0)
    return found


# `rounded_sum` gives up after this many row and column operations, or at a coefficient of more
# than this many bits.
ROUNDED_SUM_OPERATIONS = 20000
ROUNDED_SUM_BITS = 4096


def rounded_sum(equalities):
    """For integer forms t_i with no common integer root of the equalities t_i = 0 (and with a
    rational one): (d, k), d a tuple of (variable, integer) pairs with gcd 1 and k an integer,
    such that a rational combination of the t_i is g * (d.x) + c with k < -c / g < k + 1; so the
    equalities put d.x strictly between k and k + 1. None when they have an integer root, or over
    the limits above.

    Integer elimination with the multipliers kept. A row is a combination of the t_i. A row
    whose coefficients have a gcd that does not divide its constant is the answer. Otherwise the
    row is divided by the gcd; a variable with coefficient 1 or -1 in a row is eliminated from the
    other rows by that row, which is then dropped (it has an integer solution whatever the other
    variables are); and when the smallest coefficient a of a row is not 1, another variable u of
    the row with coefficient b = q * a + r, 0 < r < |a|, takes it over: the substitution
    v := v - q * u, made in every row, leaves r as the coefficient of u. Substitutions are
    invertible over the integers, so they change neither integer solvability nor the gcd of a
    row's coefficients, which is why they need no record: the combination is recomputed from the
    multipliers over the original variables."""
    rows = [[dict(t[0]), t[1], {i: Fraction(1)}] for i, t in enumerate(equalities)]
    operations = 0
    answer = None
    while rows and answer is None:
        live = []
        for coefs, const, mult in rows:
            g = 0
            for c in coefs.values():
                g = math.gcd(g, c)
            if g == 0:
                continue  # 0 = const: nothing over the integers (const != 0 has no rational root)
            if const % g:
                answer = mult
                break
            if g > 1:
                coefs, const = {v: c // g for v, c in coefs.items()}, const // g
                mult = {i: m / g for i, m in mult.items()}
            live.append([coefs, const, mult])
        rows = live
        if answer is not None or not rows:
            break
        _, r, v = min((abs(c), i, v) for i, row in enumerate(rows) for v, c in row[0].items())
        coefs, const, mult = rows[r]
        a = coefs[v]
        operations += len(rows)
        if operations > ROUNDED_SUM_OPERATIONS or a.bit_length() > ROUNDED_SUM_BITS:
            return None
        if abs(a) == 1:
            for i, other in enumerate(rows):
                c = other[0].get(v, 0)
                if i == r or not c:
                    continue
                scale = -c * a  # other - (c / a) * row
                for w, x in coefs.items():
                    other[0][w] = other[0].get(w, 0) + scale * x
                    if not other[0][w]:
                        del other[0][w]
                other[1] += scale * const
                for j, m in mult.items():
                    other[2][j] = other[2].get(j, 0) + scale * m
            del rows[r]
        else:
            u, b = next((w, x) for w, x in sorted(coefs.items()) if x % a)
            q = b // a
            for other in rows:
                c = other[0].get(v, 0)
                if c:
                    other[0][u] = other[0].get(u, 0) - q * c
                    if not other[0][u]:
                        del other[0][u]
    if answer is None:
        return None
    total, const = {}, Fraction(0)
    for i, m in answer.items():
        for v, c in equalities[i][0]:
            total[v] = total.get(v, 0) + m * c
        const += m * equalities[i][1]
    scale = 1
    for x in list(total.values()) + [const]:
        scale = scale * x.denominator // math.gcd(scale, x.denominator)
    total = {v: int(c * scale) for v, c in total.items() if c}
    const, g = int(const * scale), 0
    for c in total.values():
        g = math.gcd(g, c)
    if g == 0 or const % g == 0:
        return None
    return tuple(sorted((v, c // g) for v, c in total.items())), (-const) // g


def certificate(source, log_text):
    """(certificate text, steps by kind, whether the empty clause was derived). An input clause
    that `unit_resolved_assumption` justifies is three steps, where the case searches derived it
    with clauses of their own (parts of assertions, gate clauses) that stay in the certificate,
    and a later step that the normalizer cannot justify by itself (a Tseitin lemma that Z3
    logged without a literal a unit refutes) may have followed from those. So a log that is not
    justified with such clauses in it is normalized once more without that step, and the second
    certificate is taken when every step of it is justified. The cost is a second run for an
    input that is rejected either way, when the step was used.

    The same for the reading of the log's applications (`Normalizer.representative`): where
    Z3's log keeps two spellings of an application apart and relates them by lemmas of its own,
    a step that rested on such a lemma is not justified once both are read as one node. So a
    log that is not justified after using either respelling mechanism is normalized without
    both (first with unit resolution and, when used there, without it). This is the normalization
    that ran before respelling. The first certificate with every step justified is taken;
    an input that is rejected either way costs up to four runs."""
    def justified(run):
        return run[2] and not run[1].get("x") and not run[1].get("o")

    first = normalized(source, log_text, True)
    if justified(first):
        return first[:3]
    # (unit_resolution, reading) of the runs to try yet
    pending = [(False, True)] if first[3] else []
    if first[4] or first[5]:
        pending.append((True, False))
    while pending:
        unit_resolution, reading = pending.pop(0)
        try:
            again = normalized(source, log_text, unit_resolution, reading)
        except Exception:  # noqa: BLE001 -- the first run stands, unless a later one is justified
            continue
        if justified(again):
            return again[:3]
        if reading and (again[4] or again[5]) and (True, False) not in pending:
            pending.append((True, False))
        if unit_resolution and not reading and again[3]:
            pending.append((False, False))
    return first[:3]


def normalized(source, log_text, unit_resolution, reading=True):
    """One run of the normalizer, with `unit_resolved_assumption` or without, the applications
    of the log read as the first of their spelling (`Normalizer.representative`) or as the log
    has them: the certificate text, its steps by kind, whether the empty clause was derived,
    how many input clauses that step justified, how many applications of the log were read
    as another node, and how many clauses the respelled-assumption search justified. A run
    without the log reading also skips that search."""
    graph = Graph()
    context = z3.Context()
    sys.setrecursionlimit(100000)
    import proof_certificate
    commands, _, _ = proof_certificate.query_snapshot(source, None)
    parsed = z3.parse_smt2_string(commands, ctx=context)
    memo = {}
    assertions = [from_z3(graph, a, memo) for a in parsed]
    graph.input = len(graph.nodes)  # what the log adds from here on is no term of the input
    log = Log(graph, log_text)
    norm = Normalizer(graph, assertions, log)
    norm.unit_resolution, norm.reading = unit_resolution, reading
    done = norm.run()
    # Replay stops at the empty clause; still parse the suffix for syntax errors.
    for _ in log.commands:
        pass
    lines = certificate_header(graph, assertions)
    lines.extend(norm.out)
    stats = {}
    for line in norm.out:
        stats[line[0]] = stats.get(line[0], 0) + 1
    if "fail_reasons" in norm.stats:
        stats["fail_reasons"] = norm.stats["fail_reasons"]
    return ("\n".join(lines) + "\n", stats, done, norm.unit_resolved,
            norm.read_as_another, norm.respelled_assumptions)


def certificate_header(graph, assertions):
    lines = ["z3cert 1"]
    for i, (kind, args) in enumerate(graph.nodes):
        # a name is joined on whitespace: a quoted symbol with a line break is not to end the line
        words = " ".join(sort_text(a) if isinstance(a, tuple) else str(a) for a in args).split()
        line = "n %d %s %s" % (i, kind, " ".join(words)) if args else "n %d %s" % (i, kind)
        if kind in refcheck.APPLICATION_NODES:
            line += " ; " + " ".join(graph.functions[args[0]].split())
        lines.append(line)
    lines.extend("A %d" % a for a in assertions)
    # what the reading adds to the input's assertions, in the order it was made: for each array
    # sort with a store, that its select and store satisfy read-over-write (Graph.store), and the
    # instances of extensionality (Graph.extensionality)
    lines.extend("A %d" % node for node in graph.added)
    return lines


def legacy_certificate(source, proof):
    """Lower propositional or linear arithmetic assertions and unit resolutions to a/r steps.

    Only the source contributes assertions. Intern the proof's term DAG alongside
    an independently encoded source so that an asserted leaf must name the exact
    source formula, not just a clause implied by a different assertion.
    """
    import proof_certificate
    if proof.get("format") != "z3-native-proof-dag" or proof.get("format_version") != 2:
        raise ValueError("unsupported legacy proof format")
    try:
        context = z3.Context()
        parsed, fragment = proof_certificate.parse_legacy_assertions(source, context, integer=True)
        if fragment not in ("propositional", "qf_lia", "qf_lra"):
            raise ValueError("unsupported legacy source fragment: %s" % fragment)
        builder = proof_certificate.DagBuilder()
        source_terms = [builder.expression(a) for a in parsed]
        false = builder.expression(z3.BoolVal(False, ctx=context))
    except proof_certificate.ProofExportError as error:
        raise ValueError("unsupported legacy source: %s" % error) from error

    graph, memo = Graph(), {}
    assertions = [from_z3(graph, a, memo) for a in parsed]
    source_index = {term: i for i, term in enumerate(source_terms)}
    nodes, declarations = proof["nodes"], proof["declarations"]

    def index(i, end):
        if type(i) is not int or not 0 <= i < end:
            raise ValueError("invalid legacy DAG index: %r" % i)
        return i

    def read(i):
        node = nodes[index(i, len(nodes))]
        decl = declarations[index(node["declaration"], len(declarations))]
        return decl, [index(arg, i) for arg in node["arguments"]]

    terms = {}
    for i in range(len(nodes)):
        decl, args = read(i)
        if decl["range"] in ("Bool", "Int", "Real") and all(arg in terms for arg in args):
            d = builder.declaration(decl["kind"], decl["name"], decl["domain"],
                                    decl["range"], decl["parameters"])
            terms[i] = builder.node(d, [terms[arg] for arg in args])
    if [terms.get(index(i, len(nodes))) for i in proof["assertions"]] != source_terms:
        raise ValueError("legacy assertion table does not match the source")

    def step(i, kind, name, premises):
        decl, args = read(i)
        if decl != dict(kind=kind, name=name, domain=["Proof"] * premises + ["Bool"],
                        range="Proof", parameters=[]) or len(args) != premises + 1:
            raise ValueError("unsupported legacy proof step: %s" % decl["name"])
        return args

    def assumed(i):
        term, = step(i, z3.Z3_OP_PR_ASSERTED, "asserted", 0)
        a = source_index.get(terms.get(term))
        if a is None:
            raise ValueError("legacy asserted node %d is not an original assertion" % i)
        return a

    def literal(node):
        atom, positive = strip(graph, node + 1)
        return atom + 1 if positive else -(atom + 1)

    disjunction = builder.declaration(z3.Z3_OP_OR, "or", ["Bool", "Bool"], "Bool")

    def clause(term):
        if term is None:
            raise ValueError("unsupported legacy clause conclusion")
        if term == false:
            return set()
        pending, seen, result = [term], set(), set()
        while pending:
            i = pending.pop()
            if i in seen:
                continue
            seen.add(i)
            node = builder.nodes[i]
            if node["declaration"] == disjunction and len(node["arguments"]) >= 2:
                pending.extend(node["arguments"])
            else:
                result.add(i)
        return result

    root = proof["proof"]
    decl, args = read(root)
    steps = []
    if decl["kind"] == z3.Z3_OP_PR_ASSERTED:
        a = assumed(root)
        if terms.get(args[0]) != false:
            raise ValueError("legacy asserted root does not conclude false")
        steps.append("a 0 %d" % a)
        stats = {"a": 1}
    else:
        chain, first = [], root
        while decl["kind"] != z3.Z3_OP_PR_ASSERTED:
            if len(args) < 3:
                raise ValueError("unsupported legacy proof step: %s" % decl["name"])
            first, *units, conclusion = step(first, z3.Z3_OP_PR_UNIT_RESOLUTION, "unit-resolution", len(args) - 1)
            chain.append((units, terms.get(conclusion)))
            decl, args = read(first)
        if chain[0][1] != false:
            raise ValueError("legacy unit-resolution root does not conclude false")
        a = assumed(first)
        # Flatten only positive disjunctions of the main premise. A disjunction
        # supplied as a unit (e.g. to refute its negation) is one signed formula.
        pending, seen, residual = [parsed[a]], set(), {}
        while pending:
            formula = pending.pop()
            i = formula.get_id()
            if i in seen:
                continue
            seen.add(i)
            if z3.is_or(formula):
                pending.extend(reversed(formula.children()))
            else:
                complement = formula.arg(0) if z3.is_not(formula) else z3.Not(formula)
                residual[builder.expression(formula)] = (literal(memo[i]),
                                                         builder.expression(complement))
        lits = dict.fromkeys(lit for lit, _ in residual.values())
        steps.append("a 0 %d %s" % (a, " ".join(map(str, lits))))
        main = 0
        for units, conclusion in reversed(chain):
            expected = {complement for _, complement in residual.values()}
            hints, matched = {}, set()
            for unit in units:
                a = assumed(unit)
                term = source_terms[a]
                if term not in expected:
                    raise ValueError("legacy unit-resolution unit does not complement a main-clause literal")
                matched.add(term)
                lit = literal(assertions[a])
                if lit not in hints:
                    hints[lit] = len(steps)
                    steps.append("a %d %d %d" % (len(steps), a, lit))
            residual = {term: pair for term, pair in residual.items() if pair[1] not in matched}
            if clause(conclusion) != residual.keys():
                if conclusion == false:
                    raise ValueError("legacy unit-resolution leaves a nonempty residual clause")
                raise ValueError("legacy unit-resolution conclusion does not match the residual clause")
            lits = dict.fromkeys(lit for lit, _ in residual.values())
            hint_ids = [*hints.values(), main]
            main = len(steps)
            steps.append("r %d %s ; %s" % (main, " ".join(map(str, lits)), " ".join(map(str, hint_ids))))
        stats = {"a": len(steps) - len(chain), "r": len(chain)}
    return "\n".join(certificate_header(graph, assertions) + steps) + "\n", stats, True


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
