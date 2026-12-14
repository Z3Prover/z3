"""Replay extracted Bool/BV equality proofs with Carcara and sea-arena-lean.

Run with Linux checker executables (WSL is supported), after run.py extract.
Only rewrite leaves are re-proved by cvc5; native equality-calculus steps are
translated, not replaced by a fresh refutation of the root equality.
"""

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import signal
import subprocess
import sys
import time

import run

sys.path.insert(0, str(run.ROOT / "scripts"))
from ff_certificate import parse, sexpr


class Unsupported(ValueError):
    pass


BOOL = {"true", "false", "not", "and", "or", "xor", "=>", "=", "distinct", "ite"}
BV = {"bvnot", "bvneg", "bvadd", "bvmul", "bvand", "bvor", "bvxor", "bvsub",
      "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod", "bvshl", "bvlshr", "bvashr",
      "concat", "extract", "zero_extend", "sign_extend", "bvult", "bvule", "bvugt", "bvuge",
      "bvslt", "bvsle", "bvsgt", "bvsge"}
LEAVES = {"rewrite", "commutativity"}
CALCULUS = {"refl": 0, "symm": 1, "trans": 2, "monotonicity": None}
CHECKERS = ("carcara", "sea")
COLUMNS = ("Carcara", "Carcara ms", "sea-arena-lean", "sea-arena-lean ms")


def write(path, text):
    path.write_text(text, encoding="ascii", newline="\n")


def identity(rows):
    return hashlib.sha256(json.dumps([(r["row"], r["rule"]) for r in rows],
                                     ensure_ascii=True).encode()).hexdigest()


class Graph:
    def __init__(self, data):
        if data.get("version") != 1:
            raise Unsupported("unsupported native graph version")
        self.nodes, self.proofs = {}, []
        self.intern = {}
        native = {}
        for node in data["nodes"]:
            if node["id"] in native:
                raise ValueError("duplicate native expression")
            args = [native[a] for a in node["args"]]
            native[node["id"]] = self.import_node(node, args)
        seen = {}
        for proof in data["proofs"]:
            p = dict(proof, a=native[proof["a"]], b=native[proof["b"]])
            if p["id"] in seen:
                raise ValueError("duplicate native proof")
            parents = [seen[i] for i in p["parents"]]
            rule = p["rule"]
            if rule not in LEAVES | CALCULUS.keys():
                raise Unsupported("unsupported native proof rule: " + rule)
            if self.nodes[p["a"]]["sort"] != self.nodes[p["b"]]["sort"]:
                raise ValueError("equality has different sorts")
            if rule in LEAVES:
                if parents:
                    raise ValueError("rewrite leaf has premises")
            else:
                arity = CALCULUS[rule]
                if arity is not None and len(parents) != arity:
                    raise ValueError("wrong native proof arity")
                if rule == "refl" and p["a"] != p["b"]:
                    raise ValueError("false reflexivity")
                if rule == "symm" and (p["a"], p["b"]) != (parents[0]["b"], parents[0]["a"]):
                    raise ValueError("disconnected symmetry")
                if rule == "trans" and (p["a"], parents[0]["b"], p["b"]) != (
                        parents[0]["a"], parents[1]["a"], parents[1]["b"]):
                    raise ValueError("disconnected transitivity")
                if rule == "monotonicity":
                    self.congruence(p, parents)
            seen[p["id"]] = p
            self.proofs.append(p)
        self.root = seen[data["root"]]
        if (self.root["a"], self.root["b"]) != (native[data["source"]], native[data["actual"]]):
            raise ValueError("wrong advertised native root")
        # Do not let an unused, unrelated proof establish a claimed root.
        reachable, todo = set(), [self.root["id"]]
        while todo:
            i = todo.pop()
            if i not in reachable:
                reachable.add(i)
                todo.extend(seen[i]["parents"])
        if reachable != set(seen):
            raise ValueError("unreachable native proof nodes")

    def add(self, op, sort, args=(), params=(), text=None, val=None):
        key = (op, sort, tuple(args), tuple(params), text, val)
        if key in self.intern:
            return self.intern[key]
        i = len(self.nodes)
        self.intern[key] = i
        self.nodes[i] = dict(id=i, op=op, sort=sort, args=list(args), params=list(params))
        if text is not None:
            self.nodes[i]["text"] = text
        if val is not None:
            self.nodes[i]["val"] = str(val)
        return i

    def import_node(self, node, args):
        op, sort, params = node["op"], node["sort"], node["params"]
        op = "ite" if op == "if" else op
        if sort != "bool" and not (sort.startswith("bv") and sort[2:].isdigit() and int(sort[2:]) > 0):
            raise Unsupported("outside Bool/BV: " + sort)
        if any(type(p) is not int or p < 0 for p in params):
            raise Unsupported("non-natural operator parameters")
        if op == "atom":
            if args or params:
                raise ValueError("malformed native atom")
            return self.add(op, sort, text=node["text"])
        if op == "num":
            if args or params or sort == "bool" or not 0 <= int(node["val"]) < 1 << int(sort[2:]):
                raise ValueError("noncanonical BV numeral")
            return self.add(op, sort, val=node["val"])
        # These are definitional expansions, not assumed rewrite equations.
        if op in ("bit0", "bit1") and sort == "bv1" and not args and not params:
            return self.add("num", sort, val=op[-1])
        if op == "bvcomp" and len(args) == 2 and not params and sort == "bv1":
            eq = self.add("=", "bool", args)
            return self.add("ite", sort, [eq, self.add("num", sort, val="1"), self.add("num", sort, val="0")])
        if op in ("bvredor", "bvredand") and len(args) == 1 and not params and sort == "bv1":
            operand_sort = self.nodes[args[0]]["sort"]
            if not operand_sort.startswith("bv"):
                raise ValueError("malformed reduction")
            value = "0" if op == "bvredor" else str((1 << int(operand_sort[2:])) - 1)
            eq = self.add("=", "bool", [args[0], self.add("num", operand_sort, val=value)])
            if op == "bvredor":
                eq = self.add("not", "bool", [eq])
            return self.add("ite", sort, [eq, self.add("num", sort, val="1"), self.add("num", sort, val="0")])
        if op in ("carry", "xor3") and len(args) == 3 and not params and sort == "bool":
            if any(self.nodes[a]["sort"] != "bool" for a in args):
                raise ValueError("malformed Boolean bit-blast operator")
            if op == "xor3":
                return self.add("xor", sort, args)
            a, b, c = args
            return self.add("or", sort, [self.add("and", sort, [a, b]), self.add("and", sort, [a, c]),
                                        self.add("and", sort, [b, c])])
        if op == "distinct" and len(args) != 2 and not params and sort == "bool":
            if len(args) > 64:
                raise Unsupported("distinct expansion budget")
            pairs = [self.add("not", "bool", [self.add("=", "bool", [a, b])])
                     for i, a in enumerate(args) for b in args[i + 1:]]
            return self.add("and", sort, pairs) if pairs else self.add("true", sort)
        if op in ("bvnand", "bvnor", "bvxnor"):
            if params or (op != "bvxnor" and len(args) != 2) or not args:
                raise Unsupported("unsupported complement arity")
            if sort == "bool" or any(self.nodes[a]["sort"] != sort for a in args):
                raise ValueError("malformed complement sorts")
            if op == "bvxnor" and len(args) > 2:
                raise Unsupported("n-ary XNOR has divergent legacy/arena semantics")
            base = {"bvnand": "bvand", "bvnor": "bvor", "bvxnor": "bvxor"}[op]
            return self.add("bvnot", sort, [self.add(base, sort, args)])
        if op == "bit2bool" and len(args) == 1 and len(params) == 1:
            operand_sort = self.nodes[args[0]]["sort"]
            if sort != "bool" or not operand_sort.startswith("bv") or params[0] >= int(operand_sort[2:]):
                raise ValueError("malformed bit predicate")
            bit = self.add("extract", "bv1", args, [params[0], params[0]])
            return self.add("=", "bool", [bit, self.add("num", "bv1", val="1")])
        if op == "mkbv" and not params and args:
            if sort != "bv" + str(len(args)) or any(self.nodes[a]["sort"] != "bool" for a in args):
                raise ValueError("malformed packed word")
            bits = [self.add("ite", "bv1", [a, self.add("num", "bv1", val="1"),
                                            self.add("num", "bv1", val="0")]) for a in reversed(args)]
            return self.add("concat", sort, bits)
        if op == "repeat" and len(args) == 1 and len(params) == 1 and 0 < params[0] <= 4096:
            operand_sort = self.nodes[args[0]]["sort"]
            if not operand_sort.startswith("bv") or sort != "bv" + str(int(operand_sort[2:]) * params[0]):
                raise ValueError("malformed repeated word")
            return self.add("concat", sort, args * params[0])
        if op in ("rotate_left", "rotate_right") and len(args) == 1 and len(params) == 1:
            if sort == "bool" or self.nodes[args[0]]["sort"] != sort:
                raise ValueError("malformed rotation")
            width = int(sort[2:])
            count = params[0] % width
            if not count:
                return args[0]
            if op == "rotate_left":
                count = width - count
            low = self.add("extract", "bv" + str(count), args, [count - 1, 0])
            high = self.add("extract", "bv" + str(width - count), args, [width - 1, count])
            return self.add("concat", sort, [low, high])
        if op in ("and", "or", "xor") and not args and not params:
            return self.add("true" if op == "and" else "false", "bool")
        if op not in BOOL | BV:
            raise Unsupported("unsupported interpreted operator: " + op)
        expected_params = 2 if op == "extract" else 1 if op in ("zero_extend", "sign_extend") else 0
        if len(params) != expected_params:
            raise ValueError("unexpected operator parameters: " + op)
        if op in ("extract", "zero_extend", "sign_extend"):
            if len(args) != 1 or sort == "bool" or not self.nodes[args[0]]["sort"].startswith("bv"):
                raise ValueError("malformed indexed BV operator")
            width = int(self.nodes[args[0]]["sort"][2:])
            if op == "extract":
                hi, lo = params
                if not lo <= hi < width or sort != "bv" + str(hi - lo + 1):
                    raise ValueError("malformed extract bounds/width")
            elif sort != "bv" + str(width + params[0]):
                raise ValueError("malformed extension width")
        return self.add(op, sort, args, params)

    def congruence(self, p, parents):
        a, b = self.nodes[p["a"]], self.nodes[p["b"]]
        if any(a.get(k) != b.get(k) for k in ("op", "sort", "params", "text", "val")) or len(a["args"]) != len(b["args"]):
            raise ValueError("congruence has different heads")
        facts = {(q["a"], q["b"]): q["id"] for q in parents}
        p["congruence"] = []
        for x, y in zip(a["args"], b["args"]):
            if x == y:
                p["congruence"].append(None)
            elif (x, y) in facts:
                p["congruence"].append(facts[x, y])
            else:
                raise ValueError("missing congruence premise")

    def ref(self, i):
        return "n" + str(i)

    def smt_sort(self, sort):
        return "Bool" if sort == "bool" else "(_ BitVec " + sort[2:] + ")"

    def smt(self):
        lines = ["(set-logic QF_BV)"]
        for i, n in self.nodes.items():
            if n["op"] == "atom":
                lines.append(f'(declare-const {self.ref(i)} {self.smt_sort(n["sort"])})')
                continue
            op = n["op"]
            if op == "num":
                term = f'(_ bv{n["val"]} {n["sort"][2:]})'
            elif n["params"]:
                term = "((_ " + op + " " + " ".join(map(str, n["params"])) + ") " + self.ref(n["args"][0]) + ")"
            elif not n["args"]:
                term = op
            elif len(n["args"]) == 1 and op in ("and", "or", "xor", "bvadd", "bvmul", "bvand", "bvor", "bvxor", "concat"):
                term = self.ref(n["args"][0])
            else:
                # SMT-LIB bit-vector operators are binary; native ones may be associative n-ary.
                terms = [self.ref(a) for a in n["args"]]
                if op in ("bvadd", "bvmul", "bvand", "bvor", "bvxor", "concat"):
                    term = terms[0]
                    for arg in terms[1:]:
                        term = f"({op} {term} {arg})"
                else:
                    term = "(" + op + " " + " ".join(terms) + ")"
            lines.append(f'(define-fun {self.ref(i)} () {self.smt_sort(n["sort"])} {term})')
        return "\n".join(lines) + "\n"

    def equation(self, p):
        return f'(= {self.ref(p["a"])} {self.ref(p["b"])})'

    def sea(self):
        nodes = []
        terms = ["sea-terms 1"]
        for i, n in self.nodes.items():
            d = {k: v for k, v in n.items() if k != "params"}
            d["t"] = "d"
            parameters = []
            if n["op"] == "atom":
                parameters = [json.dumps(n["text"])]
            elif n["op"] == "num":
                parameters = [n["val"]]
            elif n["op"] == "extract":
                d["hi"], d["lo"] = n["params"]
                parameters = list(map(str, n["params"]))
            nodes.append(d)
            terms.append(" ".join([str(i), n["op"], n["sort"], *parameters, *map(str, n["args"])]))
        facts, steps = {}, []
        for p in self.proofs:
            a, b = p["a"], p["b"]
            if a == b:
                facts[p["id"]] = -1
                continue
            fact = len(steps)
            if p["rule"] in LEAVES:
                sort = self.nodes[a]["sort"]
                cls = "bool" if sort == "bool" else "lin"
                steps.append(dict(t="e", a=a, b=b, **{"class": cls}, rule="z3." + p["rule"]))
            elif p["rule"] == "monotonicity":
                steps.append(dict(t="c", a=a, b=b,
                                  args=[-1 if q is None else facts[q] for q in p["congruence"]]))
            else:
                steps.append(dict(t="t", a=a, b=b, chain=[facts[q] for q in p["parents"] if facts[q] != -1]))
            facts[p["id"]] = fact
        a, b = self.root["a"], self.root["b"]
        root_fact = facts[self.root["id"]]
        if self.nodes[a]["sort"] != "bool":
            probe = len(nodes)
            sort = self.nodes[a]["sort"]
            name = "external-root-probe"
            nodes.append(dict(t="d", id=probe, op="atom", sort=sort, args=[], text=name))
            terms.append(f'{probe} atom {sort} "{name}"')
            for root in (a, b):
                i = len(nodes)
                nodes.append(dict(t="d", id=i, op="=", sort="bool", args=[root, probe]))
                terms.append(f"{i} = bool {root} {probe}")
            a, b = len(nodes) - 2, len(nodes) - 1
            steps.append(dict(t="c", a=a, b=b, args=[root_fact, -1]))
            root_fact = len(steps) - 1
        claim = dict(t="q", **{"in": [a], "out": [b], "by": [root_fact]})
        log = [dict(t="arena-elab", version=1), *nodes, *steps, claim]
        prefix = "\n".join(terms) + "\n"
        return ("\n".join(json.dumps(s, separators=(",", ":")) for s in log) + "\n",
                prefix + f"assert {a}\n", prefix + f"assert {b}\n")


def invoke(command, timeout, log):
    start = time.perf_counter()
    with subprocess.Popen(list(map(str, command)), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding="utf-8", errors="replace",
                          start_new_session=os.name != "nt") as process:
        try:
            output, _ = process.communicate(timeout=timeout)
            receipt = dict(returncode=process.returncode, ms=1000 * (time.perf_counter() - start), stdout=output)
        except subprocess.TimeoutExpired:
            # The verified checker can launch CaDiCaL: terminate our whole process group.
            if os.name == "nt":
                process.kill()
            else:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            output, _ = process.communicate()
            receipt = dict(returncode=None, ms=1000 * (time.perf_counter() - start), stdout=output, timeout=True)
    log.write_text(receipt["stdout"], encoding="utf-8", newline="\n")
    return receipt


def verdict(receipt, checker):
    if receipt.get("timeout"):
        return "TIMEOUT"
    marker = "valid" if checker == "carcara" else "verdict: checked"
    if receipt["returncode"] == 0 and marker in [s.strip() for s in receipt["stdout"].splitlines()]:
        return "SUCCESS"
    return "FAILURE"


def repair_rare(commands):
    """Use existing checked Alethe rules, never load unproved RARE axioms."""
    for cmd in commands:
        if not isinstance(cmd, list) or not cmd or cmd[0] != "step" or ":rule" not in cmd:
            continue
        ri = cmd.index(":rule") + 1
        if cmd[ri] == "hole" or cmd[ri] == "undefined":
            raise Unsupported("cvc5 emitted a proof hole")
        if cmd[ri].startswith("bv_bitblast_step_"):
            suffix = cmd[ri].removeprefix("bv_bitblast_step_")
            suffix = {"bvmul": "mult", "bvequal": "equal"}.get(suffix, suffix.removeprefix("bv"))
            if suffix not in {"const", "var", "and", "or", "xor", "xnor", "not", "comp", "ult", "slt",
                              "add", "mult", "neg", "equal", "extract", "concat", "sign_extend",
                              "shl", "lshr", "ashr", "udiv", "urem"}:
                raise Unsupported("no checked Alethe bit-blast replacement: " + suffix)
            cmd[ri] = "bitblast_" + suffix
            continue
        if cmd[ri] != "rare_rewrite":
            continue
        ai = cmd.index(":args")
        name = cmd[ai + 1][0].strip('"')
        if name == "eq-refl":
            replacement = "eq_simplify"
        elif name == "eq-symm":
            replacement = "eq_symmetric"
        elif name.startswith("bool-not") or name == "bool-double-not-elim":
            replacement = "not_simplify"
        elif name.startswith("bool-and"):
            replacement = "and_simplify"
        elif name.startswith("bool-or"):
            replacement = "or_simplify"
        elif name.startswith("bool-implies"):
            replacement = "implies_simplify"
        elif name.startswith("bool-ite") or name.startswith("ite-"):
            replacement = "ite_simplify"
        elif name.startswith("bool-"):
            replacement = "bool_simplify"
        elif name.startswith("bv-"):
            replacement = "poly_simp"
        else:
            raise Unsupported("no checked Alethe replacement for RARE rule: " + name)
        cmd[ri] = replacement
        del cmd[ai:ai + 2]


def prefix_proof(commands, prefix):
    names = set()

    def collect(x):
        if not isinstance(x, list):
            return
        if len(x) >= 2 and x[0] in ("step", "assume", "define-fun"):
            names.add(x[1])
        for i, child in enumerate(x):
            if child == ":named" and i + 1 < len(x):
                names.add(x[i + 1])
            collect(child)

    collect(commands)

    def rename(x):
        return [rename(v) for v in x] if isinstance(x, list) else prefix + x if x in names else x

    return rename(commands)


def leaf_assumption(commands):
    assumptions, scopes = [], []
    for i, cmd in enumerate(commands):
        if cmd[0] == "anchor":
            scopes.append(cmd[2])
        elif cmd[0] == "step" and scopes and cmd[1] == scopes[-1]:
            scopes.pop()
        if cmd[0] != "assume" or scopes:
            continue
        term = cmd[2]
        while isinstance(term, list) and term and term[0] == "!":
            term = term[1]
        if isinstance(term, list) and term and term[0] == "not":
            assumptions.append(cmd[1])
        else:
            # cvc5 logs define-fun equations as assumptions. With definitions expanded,
            # these must check by reflexivity, not become extra hypotheses.
            commands[i] = ["step", cmd[1], ["cl", cmd[2]], ":rule", "refl"]
    if len(assumptions) != 1:
        raise Unsupported("leaf proof must discharge exactly one assumption")
    return assumptions[0]


def carcara_proof(graph, directory, cvc5, timeout):
    preamble = graph.smt()
    lines, facts = [], {}

    def step(name, equation, rule, parents=()):
        suffix = " :premises (" + " ".join(parents) + ")" if parents else ""
        lines.append(f"(step {name} (cl {equation}) :rule {rule}{suffix})")

    for index, p in enumerate(graph.proofs):
        name, equation = "native" + str(index), graph.equation(p)
        parents = [facts[q] for q in p["parents"]]
        rule = p["rule"]
        if p["a"] == p["b"]:
            step(name, equation, "refl")
        elif rule in LEAVES:
            leaf = directory / ("leaf" + str(index) + ".smt2")
            write(leaf, preamble + f"(assert (not {equation}))\n(check-sat)\n(get-proof)\n")
            result = invoke([cvc5, "--produce-proofs", "--proof-format-mode=alethe",
                             "--proof-granularity=dsl-rewrite", leaf], timeout,
                            directory / ("leaf" + str(index) + ".log"))
            if result.get("timeout"):
                raise TimeoutError("cvc5 leaf elaboration timed out")
            if result["returncode"] or not result["stdout"].startswith("unsat\n"):
                raise ValueError("cvc5 could not prove native rewrite leaf")
            parsed = parse(result["stdout"][len("unsat\n"):], max_depth=2048)
            if len(parsed) != 1 or not isinstance(parsed[0], list):
                raise ValueError("unexpected cvc5 Alethe envelope")
            commands = parsed[0]
            repair_rare(commands)
            commands = prefix_proof(commands, "leaf" + str(index) + "_")
            assumption = leaf_assumption(commands)
            if not commands or commands[-1][0] != "step" or commands[-1][2] != ["cl"]:
                raise ValueError("leaf proof does not end in an empty clause")
            boundary = next(i for i, c in enumerate(commands) if c[0] == "assume" and c[1] == assumption)
            lines.extend(sexpr(c) for c in commands[:boundary])
            lines.append(f"(anchor :step {name}_anchor)")
            lines.extend(sexpr(c) for c in commands[boundary:])
            lines.append(f'(step {name}_anchor (cl (not (not {equation})) false) :rule subproof '
                         f':discharge ({assumption}))')
            step(name + "_false", "(not false)", "false")
            step(name + "_double", f"(not (not {equation}))", "resolution", [name + "_anchor", name + "_false"])
            step(name + "_not", f"(= (not (not {equation})) {equation})", "not_simplify")
            step(name + "_imp", f"(not (not (not {equation}))) {equation}", "equiv1", [name + "_not"])
            step(name, equation, "resolution", [name + "_imp", name + "_double"])
        else:
            step(name, equation, {"symm": "symm", "trans": "trans", "monotonicity": "cong"}[rule], parents)
        facts[p["id"]] = name
    root = graph.equation(graph.root)
    write(directory / "problem.smt2", preamble + f"(assert (not {root}))\n(check-sat)\n")
    lines.insert(0, f"(assume root_negation (not {root}))")
    lines.append(f'(step final (cl) :rule resolution :premises (root_negation {facts[graph.root["id"]]}))')
    write(directory / "proof.alethe", "\n".join(lines) + "\n")


def replay(graph, checker, directory, args):
    directory.mkdir(parents=True, exist_ok=True)
    start = time.perf_counter()
    try:
        if checker == "sea":
            log, before, after = graph.sea()
            for name, contents in (("proof.jsonl", log), ("input.terms", before), ("output.terms", after)):
                write(directory / name, contents)
            cmd = [args.sea, "--input", directory / "input.terms",
                   "--output", directory / "output.terms", directory / "proof.jsonl"]
        else:
            carcara_proof(graph, directory, args.cvc5, args.timeout)
            cmd = [args.carcara, "check", directory / "proof.alethe", directory / "problem.smt2",
                   "--apply-function-defs", "--expand-let-bindings"]
        prepare_ms = 1000 * (time.perf_counter() - start)
        result = invoke(cmd, args.timeout, directory / "checker.log")
        receipt = dict(outcome=verdict(result, checker), ms=round(result["ms"], 3),
                       prepare_ms=round(prepare_ms, 3), returncode=result["returncode"],
                       command=[str(c) for c in cmd])
        if receipt["outcome"] != "SUCCESS":
            receipt["detail"] = result["stdout"][-1200:]
    except Unsupported as error:
        receipt = dict(outcome="UNSUPPORTED", detail=str(error), prepare_ms=round(1000 * (time.perf_counter() - start), 3))
    except TimeoutError as error:
        receipt = dict(outcome="TIMEOUT", detail=str(error), prepare_ms=round(1000 * (time.perf_counter() - start), 3))
    except ValueError as error:
        receipt = dict(outcome="FAILURE", detail=str(error), prepare_ms=round(1000 * (time.perf_counter() - start), 3))
    receipt["files_sha256"] = {p.name: run.sha256(p) for p in sorted(directory.iterdir()) if p.is_file()}
    return receipt


def campaign(args):
    output = args.output.resolve()
    data = json.loads((output / "extracted.json").read_text(encoding="utf-8"))
    run.validate_sources(data)
    rows = run.matrix_rows(run.REPORT.read_text(encoding="utf-8"))
    tools = {}
    paths = {name: getattr(args, name).resolve() for name in ("carcara", "sea", "cvc5")}
    cadical = paths["sea"].with_name("cadical")
    if cadical.is_file():
        paths["cadical"] = cadical
    for name, path in paths.items():
        setattr(args, name, path)
        version = subprocess.run([str(path), "--version"], capture_output=True, text=True, timeout=args.timeout)
        if version.returncode:
            raise ValueError(f"Cannot identify {name}: {version.stderr}")
        tools[name] = dict(path=str(path), sha256=run.sha256(path), version=version.stdout.strip())
    cases = []
    for item in data["cases"]:
        if args.rows and item["row"] not in args.rows:
            continue
        row = dict(row=item["row"], id=item["id"], native_status=item["status"])
        try:
            if item["status"] not in run.REPLAYABLE:
                raise Unsupported("no extracted native equality proof")
            if ".proof.json" not in item["artifacts_sha256"]:
                raise Unsupported("no ground native proof graph (rerun extract after rebuilding test-z3)")
            row["native_sha256"] = {s: run.sha256(run.validate_artifact(output, item, s))
                                    for s in item["artifacts_sha256"]}
            graph = Graph(json.loads(run.validate_artifact(output, item, ".proof.json").read_text(encoding="utf-8")))
        except Unsupported as error:
            for checker in CHECKERS:
                row[checker] = dict(outcome="N/A", detail=str(error))
        except (ValueError, KeyError) as error:
            for checker in CHECKERS:
                row[checker] = dict(outcome="FAILURE", detail=str(error))
        else:
            for checker in CHECKERS:
                directory = output / "external" / item["id"] / checker
                if directory.exists():
                    raise ValueError(f"Refusing stale output directory {directory}; choose a fresh --output extraction")
                row[checker] = replay(graph, checker, directory, args)
        cases.append(row)
        if len(cases) % 50 == 0:
            print(f"Checked {len(cases)} rows", flush=True)
    result = dict(version=1, timestamp=datetime.now(timezone.utc).isoformat(), platform=platform.platform(),
                  matrix_sha256=identity(rows), sources_sha256=run.source_hashes(),
                  dependencies_sha256={"scripts/ff_certificate.py": run.sha256(run.ROOT / "scripts" / "ff_certificate.py")},
                  extracted_sha256=run.sha256(output / "extracted.json"),
                  test_z3_sha256=data["test_z3_sha256"], revision=data["revision"],
                  timeout_seconds=args.timeout, tools=tools, cases=cases)
    (output / "external_results.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print({c: dict(Counter(r[c]["outcome"] for r in cases)) for c in CHECKERS}, flush=True)


def report(args):
    data = json.loads((args.output / "external_results.json").read_text(encoding="utf-8"))
    run.validate_sources(data)
    text = run.REPORT.read_text(encoding="utf-8")
    rows = run.matrix_rows(text)
    cases = {r["row"]: r for r in data["cases"]}
    if data["matrix_sha256"] != identity(rows) or set(cases) != {r["row"] for r in rows}:
        raise ValueError("Only a complete matching matrix campaign can update the report")
    validate_results(data, args.output)
    lines = text.splitlines()
    for row in rows:
        original_fields = lines[row["line"]].strip("|").split("|")
        fields = original_fields[:6]
        if len(fields) != 6:
            raise ValueError("Run the existing Pulse campaign before adding external columns")
        for checker in CHECKERS:
            result = cases[row["row"]][checker]
            fields += [" " + result["outcome"] + " ", f' {result["ms"]:.3f} ' if "ms" in result else " — "]
        fields += original_fields[10:]
        lines[row["line"]] = "|" + "|".join(fields) + "|"
    for i, line in enumerate(lines):
        if line.startswith("| Rule") and "Pulse replay" in line:
            heading = line.strip("|").split("|")
            separator = lines[i + 1].strip("|").split("|")
            tail = "|".join(heading[10:]) + "|" if len(heading) > 10 else ""
            tail_separator = "|".join(separator[10:]) + "|" if len(separator) > 10 else ""
            lines[i] = "|" + "|".join(heading[:6]) + "| " + " | ".join(COLUMNS) + " |" + tail
            lines[i + 1] = "|" + "|".join(separator[:6]) + "|---|---:|---|---:|" + tail_separator
    text = "\n".join(lines) + "\n"
    text = run.replace_report_block(text, "arena-external", summary(data))
    run.REPORT.write_text(text, encoding="utf-8", newline="\n")
    (run.HERE / "external_results.json").write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    run.refresh_dashboard()


def validate_results(data, output):
    if run.sha256(output / "extracted.json") != data["extracted_sha256"]:
        raise ValueError("Native extraction changed")
    for tool in data["tools"].values():
        if run.sha256(tool["path"]) != tool["sha256"]:
            raise ValueError("Checker binary changed")
    for row in data["cases"]:
        for suffix, digest in row.get("native_sha256", {}).items():
            if run.sha256(output / "native" / (row["id"] + suffix)) != digest:
                raise ValueError("Native proof artifact changed")
        for checker in CHECKERS:
            for name, digest in row[checker].get("files_sha256", {}).items():
                if run.sha256(output / "external" / row["id"] / checker / name) != digest:
                    raise ValueError("External proof artifact changed")


def summary(data):
    lines = ["<!-- arena-external:start -->", "## External Bool/BV proof replay", "",
             f'Measured {data["timestamp"]}; receipts, binary/source hashes, commands and diagnostics: '
             '`arena_unit_tests\\external_results.json`. Artifacts: `build\\arena_unit_tests\\external`.', "",
             "Carcara checks Alethe; sea-mlir's checker is "
             "[sea-arena-lean](https://github.com/seahorn/sea-arena-lean), not a checker for arbitrary Lean proofs. "
             "Its compiled, verified `sea-arena-vcheck` checks the elaborated JSON-lines log and both bound term files. "
             "Native reflexivity, symmetry, transitivity and congruence are translated explicitly; only ground "
             "rewrite/commutativity leaves are discharged semantically. The Carcara adapter uses cvc5 to elaborate "
             "each such leaf into Alethe, discharges its negated conclusion in a local subproof, and composes the "
             "original native DAG. It never replaces that DAG with a fresh proof of its root. RARE steps are "
             "mapped to existing checked Alethe rules (which may reject); no external RARE axioms, holes or "
             "unknown-rule bypasses are enabled. The sea checker may use its verified SAT/LRAT fallback. "
             "Native C++ export, definitional Bool/BV transport and the adapter/toolchain remain trusted; "
             "no producer-certification or historical Pulse tick is changed.", "",
             "`SUCCESS` requires exit zero and the exact `valid` / `verdict: checked` marker. `FAILURE` is "
             "a rejected proof or elaboration error, not necessarily an invalid rewrite; `UNSUPPORTED` is a "
             "missing Alethe leaf elaboration; `TIMEOUT` is a bounded subprocess; `N/A` is no native proof "
             "or a sort/operator outside the shared ground Bool/BV transport. Per-row reasons are in the receipt. "
             "A native target mismatch never becomes a passing native test even if its actual proof checks. "
             "Times are one cold checker-process wall-clock run in milliseconds, including parsing and fallback, "
             "not comparable to warmed in-process Pulse medians. Translation/cvc5 time is separately recorded "
             "as `prepare_ms`; a dash means the external checker was not invoked. "
             f'Each subprocess has a {data["timeout_seconds"]:g}-second timeout.', "",
             "| Checker | SUCCESS | FAILURE | UNSUPPORTED | TIMEOUT | N/A | Checker ms |",
             "|---|---:|---:|---:|---:|---:|---:|"]
    for checker in CHECKERS:
        counts = Counter(r[checker]["outcome"] for r in data["cases"])
        lines.append("| " + checker + " | " + " | ".join(str(counts[k]) for k in
                     ("SUCCESS", "FAILURE", "UNSUPPORTED", "TIMEOUT", "N/A")) +
                     f' | {sum(r[checker].get("ms", 0) for r in data["cases"]):.3f} |')
    lines += ["", "**Reproduce:** build `shell`, `test-z3`, and Python bindings with CMake/Ninja, then:", "",
              "```powershell", "python arena_unit_tests\\run.py extract", "```", "",
              "Run the following in Linux/WSL with native Linux checker binaries (and the same artifacts):", "",
              "```text", "python3 arena_unit_tests/external.py check --carcara <carcara> --cvc5 <cvc5> --sea <sea-arena-vcheck>",
              "ARENA_EXTERNAL_OUTPUT=build/arena_unit_tests python3 -m unittest discover -s arena_unit_tests -p test_external.py",
              "python3 arena_unit_tests/external.py report", "```", "",
              "Build current Carcara with Rust/Cargo (`cargo build --release --locked`); the older downloadable "
              "1.1.0 binary lacks BV parsing. Build sea-arena-lean with its `lean-toolchain` and "
              "`lake build sea-arena-vcheck`; keep CaDiCaL from that Lean toolchain beside the checker "
              "and preserve its sibling `../lib` runtime libraries (or use the intact Lean toolchain on PATH). "
              "The exact versions used here are recorded below; checker sources are unmodified. "
              "Use a fresh extraction directory for each campaign; stale certificate directories are refused. "
              "`--rows` permits focused runs, but only a complete matching run can update this report. "
              "The external regression suite reruns checker commands when `ARENA_EXTERNAL_OUTPUT` is set "
              "and rejects changed native/certificate/binary hashes.", ""]
    for name, tool in data["tools"].items():
        lines.append(f'- **{name}:** `{tool["version"].splitlines()[0]}`; SHA-256 `{tool["sha256"]}`.')
    lines += ["", "Reference source builds: "
              "[Carcara `7043482ea0335e4146a13449e264299fbb904e8b`](https://github.com/ufmg-smite/carcara/tree/7043482ea0335e4146a13449e264299fbb904e8b), "
              "[sea-arena-lean `0bc50a1a592bd8cb5664a3a104bbfdaf0fef8d35`](https://github.com/seahorn/sea-arena-lean/tree/0bc50a1a592bd8cb5664a3a104bbfdaf0fef8d35), "
              "cvc5 1.5.0, Lean 4.35.0. Binary hashes identify the actual executables; "
              "archive builds can inherit an enclosing checkout's git label in `--version`. "
              "N-ary XNOR is not translated: the legacy left-fold and arena complement-of-XOR "
              "implementations disagree at odd arities. Internal partial division and overflow "
              "operators without a shared transport also remain N/A."]
    lines += ["", "<!-- arena-external:end -->", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("check", "report"))
    parser.add_argument("--output", type=Path, default=run.ROOT / "build" / "arena_unit_tests")
    parser.add_argument("--rows", type=lambda s: {int(x) for x in s.split(",")})
    parser.add_argument("--carcara", type=Path)
    parser.add_argument("--sea", type=Path)
    parser.add_argument("--cvc5", type=Path)
    parser.add_argument("--timeout", type=float, default=10)
    args = parser.parse_args()
    if args.timeout <= 0:
        parser.error("--timeout must be positive")
    if args.phase == "check" and not all((args.carcara, args.sea, args.cvc5)):
        parser.error("check requires --carcara, --sea, and --cvc5")
    {"check": campaign, "report": report}[args.phase](args)


if __name__ == "__main__":
    main()
