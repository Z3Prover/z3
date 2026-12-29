"""Delta-reduce a benchmark while a z3 output property holds (ARENA_NEXT.md).

Mined gaps (an unfolded pattern left by one tactic, a second-pass gain) usually come from
large files. This reducer keeps the formula's DAG: every shared node is printed once as a
nullary define-fun, which z3 expands into a hash-consed (shared) term, so sharing-dependent
behaviour (arena_dag_aware) survives reduction. Steps, until no step applies:
  1. drop assertions;
  2. replace a subterm (largest first) by a fresh constant of its sort;
  3. replace a Boolean subterm by true/false, an argument of an application by itself
     (hoisting a same-sorted child).
The property is a regex that must match the output of `(apply <tactic>)`, optionally with
`--absent` regexes that must not match a reference tactic's output (to keep the gap a gap).

    python reduce.py in.smt2 --tactic arena-simplify --pattern "\\(and true (true|false)\\)" --out small.smt2
"""
import argparse
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import smt  # noqa: E402

SIMPLE_SORT = re.compile(r'^(Bool|Int|Real|String|BV\d+)$')


class Reducer:
    def __init__(self, args):
        self.args = args
        self.pattern = re.compile(args.pattern, re.S)
        self.ref_pattern = re.compile(args.ref_pattern, re.S) if args.ref_pattern else None
        self.trials = 0
        self.fresh = 0
        text = smt.read_text(args.input)
        text = text.replace('(check-sat)', '').replace('(exit)', '')
        # Normalize through z3 so that the file is declarations + assertions.
        out = smt.run_z3(args.z3, text + '\n(apply skip :print_benchmark true :print false)\n', timeout=120)
        self.bank = smt.TermBank()
        self.decl_text = []
        for h, s in smt.split_commands(out):
            if h in ('declare-fun', 'declare-const', 'declare-sort', 'declare-datatypes', 'declare-datatype'):
                self.decl_text.append(s)
        self.roots = smt.load_benchmark(self.bank, out)

    # -- printing
    def render(self, roots, subst):
        bank = self.bank
        memo, uses, order = {}, {}, []
        seen = set()

        def image(t):
            return subst.get(t, t)

        stack = [(image(r), False) for r in roots]
        while stack:
            t, done = stack.pop()
            if done:
                order.append(t)
                continue
            if t in seen:
                uses[t] = uses.get(t, 0) + 1
                continue
            seen.add(t)
            uses[t] = 1
            stack.append((t, True))
            if not (isinstance(t, tuple)):
                for a in bank.args[t]:
                    stack.append((image(a), False))
        names, lines = {}, []

        def text(t):
            if isinstance(t, tuple):
                return t[1]
            if t in names:
                return names[t]
            op = bank.ops[t]
            if op == 'var':
                return bank.vals[t]
            if op == 'const':
                return smt.const_text(bank.vals[t])
            if op == 'opaque':
                return bank.vals[t]
            if not bank.args[t]:
                return smt.op_text(op)
            return '(' + smt.op_text(op) + ' ' + ' '.join(text(image(a)) for a in bank.args[t]) + ')'

        for t in order:
            if isinstance(t, tuple) or not bank.args[t] or uses.get(t, 0) < 2:
                continue
            s = bank.sorts[t]
            if not s or not SIMPLE_SORT.match(s):
                continue
            name = '_s%d' % t
            lines.append('(define-fun %s () %s %s)' % (name, smt.sort_sexp(s), text(t)))
            names[t] = name
        body = [d for d in self.decl_text]
        for name, s in sorted(set((v[1], v[2]) for v in subst.values() if isinstance(v, tuple) and v[0] == 'fresh')):
            body.append('(declare-const %s %s)' % (name, smt.sort_sexp(s)))
        body += lines
        body += ['(assert %s)' % text(image(r)) for r in roots]
        return '\n'.join(body) + '\n'

    # -- the property
    def holds(self, script):
        self.trials += 1
        out = smt.run_z3(self.args.z3, script + '(apply %s)\n' % self.args.tactic, timeout=self.args.timeout)
        if '(error' in out or not self.pattern.search(out):
            return False
        if self.ref_pattern is not None:
            ref = smt.run_z3(self.args.z3, script + '(apply %s)\n' % self.args.ref_tactic, timeout=self.args.timeout)
            if '(error' in ref or not self.ref_pattern.search(ref):
                return False
        return True

    def fresh_var(self, s):
        self.fresh += 1
        name = '_r%d' % self.fresh
        return ('fresh', name, s)

    def reachable(self, roots, subst):
        seen, stack = set(), [subst.get(r, r) for r in roots]
        while stack:
            t = stack.pop()
            if isinstance(t, tuple) or t in seen:
                continue
            seen.add(t)
            for a in self.bank.args[t]:
                stack.append(subst.get(a, a))
        return seen

    def subtree_sizes(self, roots, subst):
        size = {}
        for t in self.bank.subterms(roots):
            size[t] = 1 + sum(size.get(a, 1) for a in self.bank.args[t])
        return size

    def run(self):
        roots, subst = list(self.roots), {}
        script = self.render(roots, subst)
        if not self.holds(script):
            raise SystemExit('property does not hold on the input')
        t0 = time.time()
        changed = True
        while changed and time.time() - t0 < self.args.budget:
            changed = False
            # 1. assertions, in halves first
            chunk = max(1, len(roots) // 2)
            while chunk >= 1 and len(roots) > 1:
                i = 0
                while i < len(roots) and len(roots) > 1:
                    trial = roots[:i] + roots[i + chunk:]
                    if trial and self.holds(self.render(trial, subst)):
                        roots = trial
                        changed = True
                    else:
                        i += chunk
                chunk //= 2
            # 2./3. subterms, largest first
            live = self.reachable(roots, subst)
            sizes = self.subtree_sizes(roots, subst)
            cands = sorted((t for t in live if self.bank.args[t] and self.bank.sorts[t] and
                            SIMPLE_SORT.match(self.bank.sorts[t])), key=lambda t: -sizes.get(t, 1))
            for t in cands:
                if time.time() - t0 > self.args.budget:
                    break
                if t not in self.reachable(roots, subst):
                    continue
                s = self.bank.sorts[t]
                options = [self.fresh_var(s)]
                options += [a for a in self.bank.args[t] if self.bank.sorts[a] == s]
                if s == 'Bool':
                    options += [('lit', 'true', s), ('lit', 'false', s)]
                for o in options:
                    trial = dict(subst)
                    trial[t] = o
                    if self.holds(self.render(roots, trial)):
                        subst = trial
                        changed = True
                        break
            print('round: %d assertions, %d live nodes, %d trials, %.0fs' %
                  (len(roots), len(self.reachable(roots, subst)), self.trials, time.time() - t0), flush=True)
        result = self.render(roots, subst)
        with open(self.args.out, 'w', encoding='utf-8') as f:
            f.write(result + '(apply %s)\n' % self.args.tactic)
        return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('input')
    ap.add_argument('--z3', default='z3')
    ap.add_argument('--tactic', default='arena-simplify')
    ap.add_argument('--pattern', required=True, help='regex that must match the tactic output')
    ap.add_argument('--ref-tactic', default='(then arena-simplify arena-simplify)')
    ap.add_argument('--ref-pattern', help='regex that must match the reference tactic output')
    ap.add_argument('--out', required=True)
    ap.add_argument('--timeout', type=int, default=20)
    ap.add_argument('--budget', type=int, default=900, help='seconds')
    args = ap.parse_args()
    Reducer(args).run()


if __name__ == '__main__':
    main()
