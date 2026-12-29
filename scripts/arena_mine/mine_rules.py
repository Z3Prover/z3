"""Mine rewrite-rule opportunities from simplified goals (ARENA_NEXT.md).

Input: a dump directory (dump.py) whose goals were produced by a simplifier (tag, e.g.
"arena"). Every subterm of every goal is cut into patterns of depth 1..D: deeper terms,
variables, uninterpreted applications and non-special constants become pattern variables
(shared leaves stay shared). Pattern frequencies are counted per file and per corpus.

For each frequent pattern P (by increasing size) a cheaper equivalent term is searched by
fingerprinting: P and candidate terms are evaluated on random inputs; candidates are
literals, variables, proper subterms of P, and one operator (unary, binary or ite) over
those, with fewer operators than P. A fingerprint match is verified with z3 (unsat of
P != R at the pattern's widths). Rules whose pattern contains a smaller reducible pattern
are dropped (minimality). If no rule holds for all constants, the pattern's sample
constants are fixed and the search repeated ("const" rules: constant-specific folding).

Each verified minimal rule is then classified by running simplify, arena-simplify and
arena-simplify with query lookahead on the pattern alone (wrapped in a fresh predicate):
"legacy" if simplify already shrinks it, "arena" / "arena-la" likewise, "new" otherwise.

    python mine_rules.py --dump C:\\tmp\\mine --tag arena --z3 build\\z3.exe --out C:\\tmp\\mine\\rules
"""
import argparse
import collections
import concurrent.futures as cf
import hashlib
import json
import os
import random
import re
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import smt  # noqa: E402
from smt import Undefined  # noqa: E402

N_ENVS = 48


# ---------------------------------------------------------------- extraction

def canon(node, var_sorts):
    """Renumber variables of node in preorder; returns (node, sorts, old index list)."""
    order, index = [], {}

    def go(n):
        if n[0] == 'v':
            i = index.get(n[1])
            if i is None:
                i = index[n[1]] = len(order)
                order.append(n[1])
            return ('v', i)
        if n[0] == 'c' or len(n) == 1:
            return n
        return (n[0],) + tuple(go(c) for c in n[1:])
    new = go(node)
    return new, [var_sorts[i] for i in order], order


def extract_file(args):
    path, corpus, max_depth, max_nodes, max_bytes = args
    text = smt.read_text(path, max_bytes)
    if text is None:
        return None
    bank = smt.TermBank()
    try:
        roots = smt.load_benchmark(bank, text)
    except (ValueError, RecursionError, KeyError, IndexError, ZeroDivisionError, OverflowError):
        return None
    sys.setrecursionlimit(10000)
    found = {}
    for t in bank.subterms(roots):
        if not bank.args[t] or not smt.interpreted(bank.ops[t]):
            continue
        prev = None
        for d in range(1, max_depth + 1):
            r = smt.cut(bank, t, d)
            if r is None:
                break
            p, leaves = r
            if p.key == prev:
                break
            prev = p.key
            if smt.nodes_of(p.node) > max_nodes:
                break
            e = found.get(p.key)
            if e is None:
                consts = [bank.vals[x] if bank.ops[x] == 'const' else None for x in leaves]
                found[p.key] = [p.node, p.vars, p.sort, 1, bank.text(t, 120), consts]
            else:
                e[3] += 1
    return corpus, path, found


# ---------------------------------------------------------------- search

def literals(sort):
    w = smt.bv_width(sort)
    if w is not None:
        return [('c', ('bv', v, w)) for v in sorted({0, 1, (1 << w) - 1, 1 << (w - 1)})]
    if sort == 'Bool':
        return [('true',), ('false',)]
    if sort == 'Int':
        return [('c', ('int', v)) for v in (0, 1, -1)]
    if sort == 'Real':
        return [('c', ('real', smt.Fraction(v))) for v in (0, 1, -1)]
    if sort == 'String':
        return [('c', ('str', ''))]
    return []


# Replacements use only operators of z3's internal normal form: bvult, bvsub, Boolean xor,
# =>, Boolean ite and binary - are expanded by the rewriters, so they are not cheaper.
BV_BIN = ['bvadd', 'bvmul', 'bvand', 'bvor', 'bvxor', 'bvshl', 'bvlshr', 'bvashr', 'bvudiv', 'bvurem']
BV_REL = ['=', 'bvule', 'bvsle']
BOOL_BIN = ['and', 'or', '=']
ARITH_BIN = ['+', '*']
ARITH_REL = ['=', '<=']

# Weighted operator count: multipliers, dividers and variable shifts are costly to
# bit-blast; with a literal argument they are cheap.
HEAVY = {'bvmul': 4, 'bvudiv': 6, 'bvurem': 6, 'bvsdiv': 6, 'bvsrem': 6, 'bvsmod': 6,
         'bvudiv_i': 6, 'bvurem_i': 6, 'bvsdiv_i': 6, 'bvsrem_i': 6, 'bvsmod_i': 6,
         'bvshl': 3, 'bvlshr': 3, 'bvashr': 3, '*': 3, 'div': 4, 'mod': 4, 'rem': 4, '/': 3}


def cost_of(n):
    if n[0] in ('v', 'c') or len(n) == 1:
        return 0
    w = HEAVY.get(n[0], 1)
    if w > 1:
        # multiplication by a literal, or division/shift by a literal, is cheap
        lit = [c[0] == 'c' for c in n[1:]]
        if (n[0] in ('bvmul', '*') and any(lit)) or (len(lit) == 2 and lit[1]):
            w = 1
    return w + sum(cost_of(c) for c in n[1:])


def vector(node, var_sorts, envs):
    sc = smt.node_sorts(node, var_sorts)
    return tuple(smt.eval_pattern(node, sc, env) for env in envs)


def apply_vec(op, vecs, sorts, sort):
    out = []
    for vals in zip(*vecs):
        out.append(smt.eval_op(op, list(vals), sorts, sort))
    return tuple(out)


def subnodes(n, acc):
    acc.append(n)
    if n[0] not in ('v', 'c') and len(n) > 1:
        for c in n[1:]:
            subnodes(c, acc)
    return acc


def search(node, var_sorts, sort, seed):
    """A cheapest candidate equivalent on random inputs: (node, cost) or None."""
    rng = random.Random(seed)
    try:
        envs = [smt.random_env(var_sorts, rng) for _ in range(N_ENVS)]
        target = vector(node, var_sorts, envs)
    except (Undefined, ZeroDivisionError, OverflowError, KeyError, TypeError):
        return None
    size = cost_of(node)
    # atoms: (node, cost, sort, vector)
    atoms, seen = [], set()

    def add(n, cost, s):
        if cost >= size:
            return
        try:
            v = vector(n, var_sorts, envs)
        except (Undefined, ZeroDivisionError, OverflowError, KeyError, TypeError):
            return
        k = (s, v)
        if k in seen:
            return
        seen.add(k)
        atoms.append((n, cost, s, v))

    sc = smt.node_sorts(node, var_sorts)
    for s in set(var_sorts) | {sort}:
        for lit in literals(s):
            add(lit, 0, s)
    for i, s in enumerate(var_sorts):
        add(('v', i), 0, s)
    for n in subnodes(node, [])[1:]:
        if n[0] not in ('v', 'c') and len(n) > 1:
            add(n, cost_of(n), sc[id(n)])
    best = None
    for n, cost, s, v in atoms:
        if s == sort and v == target and (best is None or cost < best[1]):
            best = (n, cost)
    if best is not None and best[1] == 0:
        return best
    limit = size if best is None else best[1]
    if limit <= 1:
        return best
    by_sort = collections.defaultdict(list)
    for a in atoms:
        if a[1] < limit - 1:
            by_sort[a[2]].append(a)
    cands = []
    # unary
    w = smt.bv_width(sort)
    if sort == 'Int':
        for n, cost, s, v in by_sort.get('String', []):
            cands.append((('str.len', n), cost + 1, [v], [s], 'str.len'))
    for n, cost, s, v in by_sort.get(sort, []):
        if w is not None:
            cands += [(('bvnot', n), cost + 1, [v], [s], 'bvnot'), (('bvneg', n), cost + 1, [v], [s], 'bvneg')]
        elif sort == 'Bool':
            cands.append((('not', n), cost + 1, [v], [s], 'not'))
    for c in cands:
        if c[1] < limit:
            try:
                if apply_vec(c[4], c[2], c[3], sort) == target:
                    best, limit = (c[0], c[1]), c[1]
            except (Undefined, ZeroDivisionError, TypeError):
                pass
    if best is not None and best[1] <= 1:
        return best

    def pairs(group, ops, rsort, commutative=('bvadd', 'bvmul', 'bvand', 'bvor', 'bvxor', 'and', 'or', 'xor', '=', '+', '*')):
        nonlocal best, limit
        for i, (n1, c1, s1, v1) in enumerate(group):
            for j, (n2, c2, s2, v2) in enumerate(group):
                if c1 + c2 + 1 >= limit:
                    continue
                for op in ops:
                    if op in commutative and j <= i:
                        continue
                    if i == j and op not in ('bvadd', 'bvmul', 'bvshl', 'bvlshr', 'bvashr', '+', '*', 'str.++'):
                        continue
                    c = c1 + c2 + cost_of((op, n1, n2)) - cost_of(n1) - cost_of(n2)
                    if c >= limit:
                        continue
                    try:
                        if apply_vec(op, [v1, v2], [s1, s2], rsort) == target:
                            best, limit = ((op, n1, n2), c), c
                            if limit <= 1:
                                return
                    except (Undefined, ZeroDivisionError, TypeError, OverflowError):
                        pass

    if w is not None:
        pairs(by_sort.get(sort, []), BV_BIN, sort)
    elif sort == 'Bool':
        pairs(by_sort.get('Bool', []), BOOL_BIN, 'Bool')
        for s, group in by_sort.items():
            if smt.bv_width(s) is not None:
                pairs(group, BV_REL, 'Bool')
            elif s in ('Int', 'Real'):
                pairs(group, ARITH_REL, 'Bool')
            elif s == 'String':
                pairs(group, ['=', 'str.prefixof', 'str.suffixof', 'str.contains'], 'Bool')
    elif sort in ('Int', 'Real'):
        pairs(by_sort.get(sort, []), ARITH_BIN, sort)
    elif sort == 'String':
        pairs(by_sort.get(sort, []), ['str.++'], sort)
    # ite over a Boolean atom
    if limit > 1 and sort != 'Bool':
        conds = [a for a in by_sort.get('Bool', []) if a[0][0] not in ('true', 'false')]
        vals = by_sort.get(sort, [])
        for nc, cc, _, vc in conds:
            for n1, c1, _, v1 in vals:
                for n2, c2, _, v2 in vals:
                    if n1 is n2 or cc + c1 + c2 + 1 >= limit:
                        continue
                    if all((a if c else b) == t for c, a, b, t in zip(vc, v1, v2, target)):
                        best, limit = (('ite', nc, n1, n2), cc + c1 + c2 + 1), cc + c1 + c2 + 1
    return best


def fix_consts(node, consts):
    if node[0] == 'v':
        v = consts[node[1]]
        return ('c', v) if v is not None else node
    if node[0] == 'c' or len(node) == 1:
        return node
    return (node[0],) + tuple(fix_consts(c, consts) for c in node[1:])


def search_task(item):
    key, node, var_sorts, sort, consts = item
    seed = int(hashlib.sha1(key.encode()).hexdigest()[:8], 16)
    r = search(node, var_sorts, sort, seed)
    if r is not None:
        return key, 'generic', node, var_sorts, r
    if any(c is not None for c in consts):
        fixed = fix_consts(node, consts)
        fixed, sorts2, order = canon(fixed, var_sorts)
        r = search(fixed, sorts2, sort, seed)
        if r is not None:
            return key, 'const', fixed, sorts2, r
    return key, None, None, None, None


# ---------------------------------------------------------------- z3 checks

def names_for(sorts):
    return ['v%d' % i for i in range(len(sorts))]


def verify_batch(z3, items, timeout_ms=3000):
    """items: (pattern node, var sorts, replacement node); returns status per item."""
    out = []
    script = ['(set-option :timeout %d)\n' % timeout_ms]
    for k, (node, sorts, rep) in enumerate(items):
        names = names_for(sorts)
        decl = ''.join('(declare-fun %s () %s)' % (n, smt.sort_sexp(s)) for n, s in zip(names, sorts))
        script.append('(echo "@@%d")(push)%s(assert (not (= %s %s)))(check-sat)(pop)\n' % (k, decl, smt.smt_of(node, names), smt.smt_of(rep, names)))
    script.append('(echo "@@end")\n')
    res = smt.run_z3(z3, ''.join(script), timeout=60 + 4 * len(items))
    if res is None:
        return ['timeout'] * len(items)
    # Each item's answer is read between its marker and the next one: an item may print an
    # error and still a check-sat answer, so answers cannot be aligned by position.
    chunks = re.split(r'^@@(\d+|end)\s*$', res, flags=re.M)
    answer = {}
    for i in range(1, len(chunks) - 1, 2):
        if chunks[i] == 'end':
            continue
        body = chunks[i + 1]
        ls = [l.strip() for l in body.splitlines() if l.strip()]
        if any(l.startswith('(error') for l in ls):
            answer[int(chunks[i])] = 'error'
        else:
            r = [l for l in ls if l in ('sat', 'unsat', 'unknown')]
            answer[int(chunks[i])] = r[0] if len(r) == 1 else 'error'
    for i in range(len(items)):
        l = answer.get(i, 'error')
        out.append('verified' if l == 'unsat' else 'refuted' if l == 'sat' else 'unknown' if l == 'unknown' else 'error')
    return out


ENGINES = [('legacy', 'simplify'), ('arena', 'arena-simplify'),
           ('arena-la', '(using-params arena-simplify :arena_query_lookahead true)')]


def goal_arg_size(text, sorts, sort):
    """DAG size of the argument of the wrapper predicate __g in a printed goal."""
    bank = smt.TermBank()
    for i, s in enumerate(sorts):
        bank.decls['v%d' % i] = ([], s)
    bank.decls['__g'] = ([sort], 'Bool')
    try:
        e = smt.parse(text)
    except ValueError:
        return None
    if not e or not isinstance(e[0], list) or len(e[0]) < 2:
        return None
    g = e[0][1]
    fs = []
    for x in g[1:]:
        if isinstance(x, str) and x.startswith(':'):
            break
        fs.append(x)
    if len(fs) != 1:
        return 0       # decided or split: shrunk
    try:
        t = bank.term(fs[0])
    except (ValueError, KeyError, IndexError):
        return None
    if bank.ops[t] == 'not':
        t = bank.args[t][0]
    if bank.ops[t] == 'uf:__g':
        return bank.size([bank.args[t][0]])
    return 0 if bank.ops[t] in ('true', 'false') else None


def classify_batch(z3, items):
    """items: (pattern node, var sorts, sort); returns {engine: (size before, after)}."""
    script = []
    for node, sorts, sort in items:
        names = names_for(sorts)
        decl = ''.join('(declare-fun %s () %s)' % (n, smt.sort_sexp(s)) for n, s in zip(names, sorts))
        script.append('(push)%s(declare-fun __g (%s) Bool)(assert (__g %s))\n' % (decl, smt.sort_sexp(sort), smt.smt_of(node, names)))
        for tag, tac in ENGINES:
            script.append('(echo "@@C %s")(apply %s)\n' % (tag, tac))
        script.append('(echo "@@C end")(pop)\n')
    res = smt.run_z3(z3, ''.join(script), timeout=60 + 2 * len(items))
    out = [{} for _ in items]
    if res is None:
        return out
    parts = res.split('@@C ')
    k, i = 0, 0
    for part in parts[1:]:
        tag, _, body = part.partition('\n')
        tag = tag.strip()
        if tag == 'end':
            i += 1
            continue
        if i >= len(items):
            break
        node, sorts, sort = items[i]
        bank = smt.TermBank()
        for j, s in enumerate(sorts):
            bank.decls['v%d' % j] = ([], s)
        names = names_for(sorts)
        before = bank.size([bank.term(smt.parse(smt.smt_of(node, names))[0])])
        after = goal_arg_size(body, sorts, sort)
        out[i][tag] = (before, after)
    return out


# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--dump', required=True)
    ap.add_argument('--tag', default='arena')
    ap.add_argument('--z3', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--depth', type=int, default=3)
    ap.add_argument('--max-nodes', type=int, default=13)
    ap.add_argument('--max-bytes', type=int, default=1_000_000)
    ap.add_argument('--min-files', type=int, default=2)
    ap.add_argument('--max-patterns', type=int, default=60000)
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    t0 = time.time()
    runs = [json.loads(l) for l in open(os.path.join(args.dump, 'runs.jsonl'), encoding='utf-8')]
    tasks = []
    for r in runs:
        tr = r.get('tactics', {}).get(args.tag)
        if tr and tr['status'] == 'ok':
            p = os.path.join(args.dump, 'goals', '%s.%s.smt2' % (r['id'], args.tag))
            if os.path.exists(p):
                tasks.append((p, r['corpus'], args.depth, args.max_nodes, args.max_bytes))
    print('files', len(tasks), flush=True)
    pats = {}
    file_of = {}
    with cf.ProcessPoolExecutor(args.jobs) as ex:
        for i, res in enumerate(ex.map(extract_file, tasks, chunksize=8)):
            if res is None:
                continue
            corpus, path, found = res
            src = tasks[i][0]
            for k, (node, vs, sort, cnt, text, consts) in found.items():
                e = pats.get(k)
                if e is None:
                    pats[k] = {'node': node, 'vars': vs, 'sort': sort, 'files': 1, 'occ': cnt,
                               'corpora': collections.Counter({corpus: 1}), 'sample': text,
                               'sample_file': src, 'consts': consts}
                else:
                    e['files'] += 1
                    e['occ'] += cnt
                    e['corpora'][corpus] += 1
            if i % 500 == 0:
                print('extract %d/%d patterns %d %.0fs' % (i, len(tasks), len(pats), time.time() - t0), flush=True)
    print('patterns', len(pats), flush=True)
    cand = [(k, e) for k, e in pats.items() if e['files'] >= args.min_files]
    cand.sort(key=lambda kv: (-kv[1]['files'], -kv[1]['occ']))
    cand = cand[:args.max_patterns]
    print('searching', len(cand), flush=True)
    found = []
    items = [(k, e['node'], e['vars'], e['sort'], e['consts']) for k, e in cand]
    with cf.ProcessPoolExecutor(args.jobs) as ex:
        for i, (k, mode, node, sorts, r) in enumerate(ex.map(search_task, items, chunksize=16)):
            if mode is not None:
                found.append((k, mode, node, sorts, r[0], r[1]))
            if i % 2000 == 0:
                print('search %d/%d found %d %.0fs' % (i, len(items), len(found), time.time() - t0), flush=True)
    print('fingerprint matches', len(found), flush=True)
    # verify
    status = {}
    batch = 150
    vitems = [(node, sorts, rep) for k, mode, node, sorts, rep, cost in found]
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        chunks = [vitems[i:i + batch] for i in range(0, len(vitems), batch)]
        for ci, res in enumerate(ex.map(lambda c: verify_batch(args.z3, c), chunks)):
            for j, s in enumerate(res):
                status[ci * batch + j] = s
    rules = []
    for i, (k, mode, node, sorts, rep, cost) in enumerate(found):
        rules.append({'key': k, 'mode': mode, 'node': node, 'sorts': sorts, 'rep': rep, 'cost': cost,
                      'status': status.get(i, 'error')})
    verified = {r['key'] for r in rules if r['status'] == 'verified' and r['mode'] == 'generic'}
    # minimality: drop patterns that contain a smaller verified generic pattern
    for r in rules:
        e = pats[r['key']]
        r['minimal'] = True
        for sn in subnodes(e['node'], [])[1:]:
            if sn[0] in ('v', 'c') or len(sn) == 1:
                continue
            cn, cs, _ = canon(sn, e['vars'])
            if smt.Pattern(cn, cs, None).key in verified:
                r['minimal'] = False
                break
    keep = [r for r in rules if r['status'] == 'verified' and r['minimal']]
    print('verified %d minimal %d %.0fs' % (sum(r['status'] == 'verified' for r in rules), len(keep), time.time() - t0), flush=True)
    # classify
    citems = [(r['node'], r['sorts'], pats[r['key']]['sort']) for r in keep]
    citems += [(r['rep'], r['sorts'], pats[r['key']]['sort']) for r in keep]
    cls = []
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        chunks = [citems[i:i + 60] for i in range(0, len(citems), 60)]
        for res in ex.map(lambda c: classify_batch(args.z3, c), chunks):
            cls += res
    shrinks = lambda v: v is not None and v[1] is not None and v[1] < v[0]
    grows = lambda v: v is not None and v[1] is not None and v[1] > v[0]
    for r, c, rc in zip(keep, cls[:len(keep)], cls[len(keep):]):
        r['engines'] = {k: shrinks(v) for k, v in c.items()}
        # a replacement the engines rewrite into a bigger term conflicts with their normal form
        r['unstable'] = [k for k, v in rc.items() if grows(v)]
        if shrinks(c.get('arena')):
            r['class'] = 'arena-isolated'
        elif shrinks(c.get('arena-la')):
            r['class'] = 'arena-lookahead'
        elif shrinks(c.get('legacy')):
            r['class'] = 'legacy'
        elif r['unstable']:
            r['class'] = 'nf-conflict'
        else:
            r['class'] = 'new'
    # write
    rows = []
    for r in keep:
        e = pats[r['key']]
        names = names_for(r['sorts'])
        rows.append({
            'pattern': smt.smt_of(r['node'], names), 'replacement': smt.smt_of(r['rep'], names),
            'vars': ' '.join('%s:%s' % (n, s) for n, s in zip(names, r['sorts'])),
            'saved_cost': cost_of(r['node']) - r['cost'], 'mode': r['mode'], 'class': r['class'], 'unstable': r['unstable'],
            'engines': r['engines'], 'files': e['files'], 'occ': e['occ'],
            'corpora': dict(e['corpora']), 'sample': e['sample'], 'sample_file': e['sample_file']})
    rows.sort(key=lambda x: (-x['files'], -x['occ']))
    with open(os.path.join(args.out, 'rules.jsonl'), 'w', encoding='utf-8') as f:
        for x in rows:
            f.write(json.dumps(x) + '\n')
    other = [r for r in rules if r['status'] != 'verified']
    with open(os.path.join(args.out, 'unverified.jsonl'), 'w', encoding='utf-8') as f:
        for r in other:
            names = names_for(r['sorts'])
            f.write(json.dumps({'pattern': smt.smt_of(r['node'], names), 'replacement': smt.smt_of(r['rep'], names),
                                'status': r['status'], 'files': pats[r['key']]['files']}) + '\n')
    summary = {'files': len(tasks), 'patterns': len(pats), 'searched': len(cand), 'matches': len(found),
               'verified': sum(r['status'] == 'verified' for r in rules), 'minimal': len(keep),
               'classes': dict(collections.Counter(r['class'] for r in keep)),
               'seconds': round(time.time() - t0, 1)}
    with open(os.path.join(args.out, 'summary.json'), 'w') as f:
        json.dump(summary, f, indent=1)
    print(json.dumps(summary, indent=1))


if __name__ == '__main__':
    main()
