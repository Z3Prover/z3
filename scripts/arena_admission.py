#!/usr/bin/env python3
"""Strict, bounded Bool/BV admission for z3-arena-admission-v1 transcripts.

The checker uses Python integers/truth tables, not Z3 or the arena exporter.
Bindings are independently supplied typed terms: {sort, op, args, name/value}.
Unsupported operations, excessive domains and missing evidence fail closed.
"""

import argparse
import itertools
import json
from pathlib import Path


class Rejected(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def width(sort):
    require(sort == "Bool" or type(sort) is int and 0 < sort <= 64, "unsupported sort/width")
    return 1 if sort == "Bool" else sort


def typed(term):
    sort, op, args = term["sort"], term["op"], term["args"]
    width(sort)
    sorts = [arg["sort"] for arg in args]
    same = all(s == sort for s in sorts)
    if op == "symbol":
        require(not args and type(term.get("name")) is str, "invalid symbol")
    elif op == "value":
        value = term.get("value")
        require(not args and (type(value) is bool if sort == "Bool" else
                              type(value) is int and 0 <= value < 1 << sort), "invalid value")
    elif op in ("true", "false"):
        require(not args and sort == "Bool", "invalid Boolean constant")
    elif op in ("and", "or", "xor", "=>", "not"):
        require(sort == "Bool" and same, "Boolean sort mismatch")
        require(op not in ("not", "=>") or len(args) == (1 if op == "not" else 2), "Boolean arity")
    elif op == "=":
        require(sort == "Bool" and len(args) == 2 and sorts[0] == sorts[1], "equality sort/arity")
    elif op == "ite":
        require(len(args) == 3 and sorts == ["Bool", sort, sort], "ite sort/arity")
    elif op in ("bvadd", "bvmul", "bvand", "bvor", "bvxor", "bvsub", "bvneg", "bvnot"):
        require(type(sort) is int and same and bool(args), "BV sort/arity")
        require(op not in ("bvneg", "bvnot") or len(args) == 1, "BV unary arity")
        require(op != "bvsub" or len(args) == 2, "BV subtraction arity")
    elif op in ("bvult", "bvule", "bvugt", "bvuge"):
        require(sort == "Bool" and len(args) == 2 and type(sorts[0]) is int and sorts[0] == sorts[1],
                "BV comparison sort/arity")
    else:
        raise Rejected("unsupported operator: " + str(op))
    return term


def evaluate(term, env, memo=None):
    if memo is None:
        memo = {}
    key = id(term)
    if key in memo:
        return memo[key]
    op, sort = term["op"], term["sort"]
    args = [evaluate(arg, env, memo) for arg in term["args"]]
    if op == "symbol":
        result = env[term["name"]]
    elif op == "value":
        result = term["value"]
    elif op in ("true", "false"):
        result = op == "true"
    elif op == "not":
        result = not args[0]
    elif op == "and":
        result = all(args)
    elif op == "or":
        result = any(args)
    elif op == "xor":
        result = bool(sum(args) % 2)
    elif op == "=>":
        result = not args[0] or args[1]
    elif op == "=":
        result = args[0] == args[1]
    elif op == "ite":
        result = args[1] if args[0] else args[2]
    elif op == "bvadd":
        result = sum(args)
    elif op == "bvmul":
        result = 1
        for value in args:
            result *= value
    elif op in ("bvand", "bvor", "bvxor"):
        result = args[0]
        for value in args[1:]:
            if op == "bvand":
                result &= value
            elif op == "bvor":
                result |= value
            else:
                result ^= value
    elif op == "bvsub":
        result = args[0] - args[1]
    elif op == "bvneg":
        result = -args[0]
    elif op == "bvnot":
        result = ~args[0]
    elif op == "bvult":
        result = args[0] < args[1]
    elif op == "bvule":
        result = args[0] <= args[1]
    elif op == "bvugt":
        result = args[0] > args[1]
    elif op == "bvuge":
        result = args[0] >= args[1]
    else:
        raise Rejected("unsupported evaluation")
    if type(sort) is int:
        result &= (1 << sort) - 1
    memo[key] = result
    return result


def symbols(term):
    result, todo, seen = {}, [term], set()
    while todo:
        node = todo.pop()
        if id(node) in seen:
            continue
        seen.add(id(node))
        if node["op"] == "symbol":
            name, sort = node["name"], node["sort"]
            require(name not in result or result[name] == sort, "symbol sort mismatch")
            result[name] = sort
        todo.extend(node["args"])
    return result


def bound_term(term, budget):
    require(type(term) is dict and budget[0] > 0, "term budget exceeded")
    budget[0] -= 1
    result = {key: term[key] for key in ("sort", "op", "name", "value") if key in term}
    result["args"] = [bound_term(child, budget) for child in term.get("args", [])]
    return typed(result)


def check(transcript, bindings, max_bits=12, max_events=10000):
    require(transcript.get("format") == "z3-arena-admission-v1", "unknown admission format")
    events = transcript["events"]
    require(type(events) is list and len(events) <= max_events and 0 <= max_bits <= 16, "admission budget")
    budget = [max_events]
    expected_inputs = [bound_term(t, budget) for t in bindings["inputs"]]
    expected_outputs = [bound_term(t, budget) for t in bindings["outputs"]]
    rows, representatives, roots = {}, {}, {}
    initial, equalities, drops = [], [], []
    ever_live, dead, eliminated = set(), set(), set()
    last_id = 0

    def resolve(n):
        require(type(n) is int and n in rows, "stale/unknown handle")
        seen = set()
        while n in representatives:
            require(n not in seen, "representative cycle")
            seen.add(n)
            n = representatives[n]
        return n

    def snapshot(root):
        active, memo = set(), {}

        def walk(n):
            n = resolve(n)
            require(n not in active, "term cycle")
            if n not in memo:
                active.add(n)
                term = dict(rows[n])
                term["args"] = [walk(child) for child in term["args"]]
                memo[n] = typed(term)
                active.remove(n)
            return memo[n]
        return walk(root)

    def reachable():
        seen, todo = set(), list(roots.values())
        while todo:
            n = resolve(todo.pop())
            if n in seen:
                continue
            seen.add(n)
            todo.extend(rows[n]["args"])
        return seen

    for event in events:
        kind = event["kind"]
        live = reachable()
        if kind == "define":
            n = event["id"]
            require(type(n) is int and n > last_id, "reused/nonfresh handle")
            last_id = n
            term = {key: event[key] for key in ("sort", "op", "name", "value") if key in event}
            term["args"] = [resolve(child) for child in event["args"]]
            require(not dead.intersection(term["args"]), "dead-node resurrection")
            rows[n] = term
            built = snapshot(n)
            require(not eliminated.intersection(symbols(built)), "eliminated symbol resurrection")
        elif kind == "root":
            slot, n = event["slot"], resolve(event["node"])
            require(type(slot) is int and slot == len(initial) and slot not in roots, "root slot reuse/order")
            require(n not in dead, "dead root resurrection")
            roots[slot] = n
            root = snapshot(n)
            require(root["sort"] == "Bool", "admission roots must be Boolean")
            initial.append(root)
        elif kind == "replace":
            source, target = resolve(event["from"]), resolve(event["to"])
            require(source == event["from"] and source in live, "dormant/stale replacement")
            require(target not in dead and source != target, "dead/reflexive replacement")
            before, after = snapshot(source), snapshot(target)
            require(before["sort"] == after["sort"], "replacement sort mismatch")
            equalities.append((before, after))
            representatives[source] = target
            for root in roots.values():
                snapshot(root)
        elif kind == "remove":
            slot = event["slot"]
            require(slot in roots, "missing dropped root")
            require("variable" in event and "term" in event, "drop requires reconstruction evidence")
            variable, term = snapshot(event["variable"]), snapshot(event["term"])
            require(variable["op"] == "symbol" and variable["sort"] == term["sort"], "drop orientation/sort")
            name = variable["name"]
            equation = snapshot(roots[slot])
            require(equation["op"] == "=" and equation["args"] in ([variable, term], [term, variable]),
                    "drop is not its bound defining equation")
            require(name not in eliminated and name not in symbols(term), "cyclic/repeated definition")
            del roots[slot]
            require(all(name not in symbols(snapshot(n)) for n in roots.values()), "dropped variable still used")
            eliminated.add(name)
            drops.append((name, term))
        else:
            raise Rejected("unlogged/unknown operation: " + str(kind))
        now = reachable()
        require(not dead.intersection(now), "dead-node resurrection")
        require(all(not eliminated.intersection(symbols(snapshot(n))) for n in roots.values()),
                "eliminated symbol resurrection")
        dead.update(ever_live - now)
        ever_live.update(now)

    require(initial == expected_inputs, "input/root translation binding mismatch")
    actual_outputs = [snapshot(roots[slot]) for slot in sorted(roots)]
    require(transcript["outputs"] == [resolve(roots[slot]) for slot in sorted(roots)], "output handle binding mismatch")
    require(actual_outputs == expected_outputs, "output/root translation binding mismatch")
    require(transcript.get("reconstruction", []) == [name for name, _ in reversed(drops)],
            "incorrect reconstruction order")
    domain = {}
    for term in initial + actual_outputs + [side for pair in equalities for side in pair]:
        for name, sort in symbols(term).items():
            require(name not in domain or domain[name] == sort, "symbol redeclared with wrong sort")
            domain[name] = sort
    require(sum(width(sort) for sort in domain.values()) <= max_bits, "finite valuation budget exceeded")
    names = sorted(domain)
    available = set(domain) - eliminated
    for name, term in reversed(drops):
        require(set(symbols(term)) <= available, "reconstruction depends on an unavailable symbol")
        available.add(name)
    values = [(False, True) if domain[name] == "Bool" else range(1 << domain[name]) for name in names]
    valuations = 0
    for assignment in itertools.product(*values):
        env = dict(zip(names, assignment))
        valuations += 1
        for before, after in equalities:
            require(evaluate(before, env) == evaluate(after, env), "unchecked/false equality")
        input_true = all(evaluate(t, env) for t in initial)
        output_true = all(evaluate(t, env) for t in actual_outputs)
        require(not input_true or output_true, "projection does not preserve inputs")
        if output_true:
            reconstructed = {name: value for name, value in env.items() if name not in eliminated}
            for name, term in reversed(drops):
                reconstructed[name] = evaluate(term, reconstructed)
            require(all(evaluate(t, reconstructed) for t in initial), "incorrect reconstruction")
        if not drops:
            require(input_true == output_true, "unlogged equality")
    return {"status": "ACCEPT", "unchecked": 0, "valuations": valuations,
            "equalities": len(equalities), "drops": len(drops)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("transcript", type=Path)
    parser.add_argument("bindings", type=Path)
    args = parser.parse_args()
    try:
        result = check(json.loads(args.transcript.read_text()), json.loads(args.bindings.read_text()))
    except (ValueError, KeyError, TypeError, RecursionError, OSError) as error:
        print(json.dumps({"status": "REJECT", "reason": str(error)}))
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
