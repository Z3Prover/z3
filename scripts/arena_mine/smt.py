"""Small SMT-LIB toolkit for the arena opportunity miners (ARENA_NEXT.md).

- split_commands / strip_to_assertions: keep the declarations and assertions of a file.
- parse: s-expressions (strings, quoted symbols, comments).
- TermBank: hash-consed terms with let/define-fun expansion and sort inference for
  Bool, bit-vectors, Int and Real; everything else becomes an opaque leaf.
- evaluate: concrete semantics of the interpreted operators (SMT-LIB conventions for
  bit-vector division by zero; Int/Real division by zero is left undefined).
- patterns: depth-bounded cuts of a term with canonical variable numbering.
"""
import os
import random
import re
import subprocess
import sys
from fractions import Fraction

if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

# ---------------------------------------------------------------- s-expressions

_TOKEN = re.compile(r'''\s+|;[^\n]*|(\()|(\))|("(?:[^"]|"")*")|(\|[^|]*\|)|([^\s()";|]+)''', re.S)


def tokenize(text):
    pos, n = 0, len(text)
    while pos < n:
        m = _TOKEN.match(text, pos)
        if not m:
            raise ValueError("bad token at %d" % pos)
        pos = m.end()
        if m.group(1):
            yield '('
        elif m.group(2):
            yield ')'
        elif m.group(3):
            yield m.group(3)
        elif m.group(4):
            s = m.group(4)[1:-1]
            yield s if s and not re.search(r'[\s()";]', s) else m.group(4)
        elif m.group(5):
            yield m.group(5)


def parse(text):
    """All s-expressions of text, as nested lists of strings."""
    stack, out = [[]], None
    for t in tokenize(text):
        if t == '(':
            stack.append([])
        elif t == ')':
            if len(stack) == 1:
                raise ValueError("unbalanced )")
            e = stack.pop()
            stack[-1].append(e)
        else:
            stack[-1].append(t)
    if len(stack) != 1:
        raise ValueError("unbalanced (")
    return stack[0]


def split_commands(text):
    """Top-level commands of a script as (head, source text) pairs."""
    out, depth, start, i, n = [], 0, None, 0, len(text)
    while i < n:
        c = text[i]
        if c == ';':
            j = text.find('\n', i)
            i = n if j < 0 else j
            continue
        if c == '"':
            j = i + 1
            while j < n:
                if text[j] == '"':
                    if j + 1 < n and text[j + 1] == '"':
                        j += 2
                        continue
                    break
                j += 1
            i = j + 1
            continue
        if c == '|':
            j = text.find('|', i + 1)
            i = n if j < 0 else j + 1
            continue
        if c == '(':
            if depth == 0:
                start = i
            depth += 1
        elif c == ')':
            depth -= 1
            if depth == 0 and start is not None:
                src = text[start:i + 1]
                m = re.match(r'\(\s*([^\s()]+)', src)
                out.append((m.group(1) if m else '', src))
                start = None
            if depth < 0:
                depth = 0
        i += 1
    return out


KEEP = {'set-logic', 'set-option', 'set-info', 'declare-fun', 'declare-const', 'declare-sort',
        'define-sort', 'define-fun', 'define-funs-rec', 'define-fun-rec', 'declare-datatypes',
        'declare-datatype', 'assert', 'push', 'pop'}


def strip_to_assertions(text):
    """The script without check-sat, get-*, exit, ... (declarations and assertions kept)."""
    cmds = split_commands(text)
    keep = []
    for head, src in cmds:
        if head not in KEEP:
            continue
        if head == 'set-option' and re.search(r':(produce-proofs|produce-unsat-cores|regular-output-channel|diagnostic-output-channel|timeout|rlimit)', src):
            continue
        keep.append(src)
    return '\n'.join(keep) + '\n'


# ---------------------------------------------------------------- sorts

def bv(w):
    return 'BV%d' % w


def bv_width(s):
    return int(s[2:]) if s and s.startswith('BV') and s[2:].isdigit() else None


def sort_of_sexp(s):
    if isinstance(s, str):
        return s
    if len(s) == 3 and s[0] == '_' and s[1] == 'BitVec':
        return bv(int(s[2]))
    return '(' + ' '.join(sort_of_sexp(x) for x in s) + ')'


def sort_sexp(s):
    w = bv_width(s)
    return '(_ BitVec %d)' % w if w is not None else s


BV_SAME = {'bvadd', 'bvsub', 'bvmul', 'bvand', 'bvor', 'bvxor', 'bvnot', 'bvneg', 'bvnand',
           'bvnor', 'bvxnor', 'bvshl', 'bvlshr', 'bvashr', 'bvudiv', 'bvurem', 'bvsdiv',
           'bvsrem', 'bvsmod', 'bvudiv_i', 'bvurem_i', 'bvsdiv_i', 'bvsrem_i', 'bvsmod_i',
           'ext_rotate_left', 'ext_rotate_right'}
BV_CMP = {'bvule', 'bvult', 'bvuge', 'bvugt', 'bvsle', 'bvslt', 'bvsge', 'bvsgt'}
BOOL_OPS = {'not', 'and', 'or', 'xor', '=>', '=', 'distinct'}
ARITH = {'+', '-', '*', 'div', 'mod', 'rem', 'abs', '/'}
ARITH_CMP = {'<=', '<', '>=', '>'}
STR_OPS = {'str.++': 'String', 'str.len': 'Int', 'str.at': 'String', 'str.substr': 'String',
           'str.prefixof': 'Bool', 'str.suffixof': 'Bool', 'str.contains': 'Bool', 'str.indexof': 'Int',
           'str.replace': 'String', 'str.replace_all': 'String', 'str.to_int': 'Int', 'str.to.int': 'Int',
           'str.from_int': 'String', 'int.to.str': 'String', 'str.<': 'Bool', 'str.<=': 'Bool',
           'str.is_digit': 'Bool', 'str.to_code': 'Int', 'str.from_code': 'String'}
COMMUTATIVE = {'bvadd', 'bvmul', 'bvand', 'bvor', 'bvxor', 'and', 'or', 'xor', '=', '+', '*', 'distinct'}
INDEXED = {'extract', 'zero_extend', 'sign_extend', 'rotate_left', 'rotate_right', 'repeat', 'int2bv', 'bit2bool'}


def infer_sort(op, sorts):
    """Sort of op applied to arguments of the given sorts, None if unknown/ill-typed."""
    if op in ('true', 'false') or op in BOOL_OPS or op in BV_CMP or op in ARITH_CMP or op == 'is_int':
        return 'Bool'
    if op == 'ite':
        return sorts[1] if len(sorts) == 3 else None
    if op in STR_OPS:
        return STR_OPS[op]
    if op in BV_SAME:
        return sorts[0] if sorts and bv_width(sorts[0]) else None
    if op == 'concat':
        ws = [bv_width(s) for s in sorts]
        return bv(sum(ws)) if ws and all(w for w in ws) else None
    if op == 'bvcomp':
        return bv(1)
    if op in ('bv2int', 'bv2nat', 'ubv_to_int', 'sbv_to_int'):
        return 'Int'
    if op in ('to_real',):
        return 'Real'
    if op in ('to_int',):
        return 'Int'
    if op in ARITH:
        if op == '/':
            return 'Real'
        if not sorts:
            return None
        return 'Real' if 'Real' in sorts else 'Int'
    if ':' in op:
        name, *idx = op.split(':')
        w = bv_width(sorts[0]) if sorts else None
        try:
            idx = [int(i) for i in idx]
        except ValueError:
            return None
        if name == 'extract' and len(idx) == 2:
            return bv(idx[0] - idx[1] + 1)
        if name == 'int2bv':
            return bv(idx[0])
        if name == 'bit2bool':
            return 'Bool'
        if w is None:
            return None
        if name in ('zero_extend', 'sign_extend'):
            return bv(w + idx[0])
        if name in ('rotate_left', 'rotate_right'):
            return bv(w)
        if name == 'repeat':
            return bv(w * idx[0])
    return None


def interpreted(op):
    base = op.split(':')[0]
    return (op in ('true', 'false', 'ite') or op in BV_SAME or op in BV_CMP or op in BOOL_OPS
            or op in ARITH or op in ARITH_CMP or op == 'concat' or op == 'bvcomp'
            or base in INDEXED or op in ('bv2int', 'bv2nat', 'to_real', 'to_int', 'is_int') or op in STR_OPS)


# ---------------------------------------------------------------- terms

class TermBank:
    """Hash-consed terms. A term is an int; ops/args/sorts/vals are parallel lists.

    Leaves: op 'var' (val = name), 'const' (val = (kind, value): ('bv', v, w), ('int', v),
    ('real', Fraction)), 'true'/'false', and 'opaque' (val = text) for anything outside
    the interpreted fragment. Uninterpreted applications are 'uf:<name>' with arguments.
    """

    def __init__(self):
        self.ops, self.args, self.sorts, self.vals = [], [], [], []
        self.table = {}
        self.decls = {}        # name -> (arg sorts, range sort)

    def mk(self, op, args=(), sort=None, val=None):
        key = (op, args, sort, val)
        t = self.table.get(key)
        if t is None:
            t = len(self.ops)
            self.ops.append(op)
            self.args.append(args)
            self.sorts.append(sort)
            self.vals.append(val)
            self.table[key] = t
        return t

    def declare(self, cmd):
        head = cmd[0]
        if head == 'declare-fun':
            self.decls[cmd[1]] = ([sort_of_sexp(s) for s in cmd[2]], sort_of_sexp(cmd[3]))
        elif head == 'declare-const':
            self.decls[cmd[1]] = ([], sort_of_sexp(cmd[2]))

    # -- conversion from s-expressions
    def term(self, e, env=None, defs=None):
        env = env or {}
        defs = defs if defs is not None else {}
        return self._term(e, env, defs)

    def _opaque(self, e, sort=None):
        return self.mk('opaque', (), sort, _text(e))

    def _term(self, e, env, defs):
        if isinstance(e, str):
            if e in env:
                return env[e]
            if e in defs:
                return defs[e]
            if e in ('true', 'false'):
                return self.mk(e, (), 'Bool')
            if e.startswith('"'):
                return self.mk('const', (), 'String', ('str', unescape(e[1:-1].replace('""', '"'))))
            if e.startswith('#x'):
                return self.mk('const', (), bv(4 * (len(e) - 2)), ('bv', int(e[2:], 16), 4 * (len(e) - 2)))
            if e.startswith('#b'):
                return self.mk('const', (), bv(len(e) - 2), ('bv', int(e[2:], 2), len(e) - 2))
            if re.fullmatch(r'\d+', e):
                return self.mk('const', (), 'Int', ('int', int(e)))
            if re.fullmatch(r'\d+\.\d+', e):
                return self.mk('const', (), 'Real', ('real', Fraction(e)))
            d = self.decls.get(e)
            if d is not None and not d[0]:
                return self.mk('var', (), d[1], e)
            return self._opaque(e)
        if not e:
            return self._opaque(e)
        h = e[0]
        if h == 'let':
            new_env = dict(env)
            for b in e[1]:
                new_env[b[0]] = self._term(b[1], env, defs)
            return self._term(e[2], new_env, defs)
        if h == '!':
            return self._term(e[1], env, defs)
        if h in ('forall', 'exists', 'lambda', 'match', 'as'):
            return self._opaque(e, 'Bool' if h in ('forall', 'exists') else None)
        if isinstance(h, list):
            if len(h) == 3 and h[0] == '_' and h[1].startswith('bv') and h[1][2:].isdigit() and not e[1:]:
                pass
            if h and h[0] == '_' and len(h) >= 3:
                op = h[1] + ':' + ':'.join(h[2:])
                if h[1] in INDEXED:
                    args = tuple(self._term(a, env, defs) for a in e[1:])
                    s = infer_sort(op, [self.sorts[a] for a in args])
                    if s is None:
                        return self._opaque(e)
                    return self.mk(op, args, s)
            return self._opaque(e)
        if h == '_' and len(e) == 3 and e[1].startswith('bv') and e[1][2:].isdigit():
            w = int(e[2])
            return self.mk('const', (), bv(w), ('bv', int(e[1][2:]) % (1 << w), w))
        if h == '-' and len(e) == 2 and isinstance(e[1], str) and re.fullmatch(r'\d+(\.\d+)?', e[1]):
            if '.' in e[1]:
                return self.mk('const', (), 'Real', ('real', -Fraction(e[1])))
            return self.mk('const', (), 'Int', ('int', -int(e[1])))
        if h == '/' and len(e) == 3 and all(isinstance(x, str) and re.fullmatch(r'\d+(\.\d+)?', x) for x in e[1:]) and Fraction(e[2]) != 0:
            return self.mk('const', (), 'Real', ('real', Fraction(e[1]) / Fraction(e[2])))
        args = tuple(self._term(a, env, defs) for a in e[1:])
        if not isinstance(h, str):
            return self._opaque(e)
        if h in defs and callable(defs[h]):
            return defs[h](args)
        d = self.decls.get(h)
        if d is not None:
            return self.mk('uf:' + h, args, d[1])
        if interpreted(h):
            args = self._fix_unknown(h, args)
            s = infer_sort(h, [self.sorts[a] for a in args])
            if s is not None:
                if h == 'ite' and self.sorts[args[1]] != self.sorts[args[2]]:
                    return self._opaque(e)
                return self.mk(h, args, s)
        if h == 'select' and len(args) >= 2:
            s = self.sorts[args[0]]
            if s and s.startswith('(Array'):
                try:
                    parts = parse(s)[0]
                    return self.mk('app:select', args, sort_of_sexp(parts[-1]))
                except ValueError:
                    pass
        return self.mk('app:' + h, args, None)

    def _fix_unknown(self, h, args):
        """Give arguments of unknown sort the sort their siblings require (as leaves)."""
        sorts = [self.sorts[a] for a in args]
        if None not in sorts:
            return args
        want = [None] * len(args)
        if h in ('not', 'and', 'or', 'xor', '=>'):
            want = ['Bool'] * len(args)
        elif h == 'ite' and len(args) == 3:
            other = sorts[1] or sorts[2]
            want = ['Bool', other, other]
        elif h in BV_SAME or h in BV_CMP or h in ('=', 'distinct', 'bvcomp') or h in ARITH or h in ARITH_CMP:
            known = [s for s in sorts if s is not None]
            if known and all(s == known[0] for s in known):
                want = [known[0]] * len(args)
        if None in [w for w, s in zip(want, sorts) if s is None]:
            return args
        return tuple(a if s is not None else self.mk('opaque', (), w, self.text(a))
                     for a, s, w in zip(args, sorts, want))

    def size(self, roots):
        seen, stack = set(), list(roots)
        while stack:
            t = stack.pop()
            if t in seen:
                continue
            seen.add(t)
            stack.extend(self.args[t])
        return len(seen)

    def subterms(self, roots):
        seen, order, stack = set(), [], [(r, False) for r in roots]
        while stack:
            t, done = stack.pop()
            if done:
                order.append(t)
                continue
            if t in seen:
                continue
            seen.add(t)
            stack.append((t, True))
            for a in self.args[t]:
                stack.append((a, False))
        return order

    def text(self, t, limit=400):
        out = []
        self._text(t, out, [0], limit)
        return ''.join(out)

    def _text(self, t, out, n, limit):
        if n[0] > limit:
            out.append('...')
            return
        n[0] += 1
        op = self.ops[t]
        if op == 'var':
            out.append(self.vals[t])
        elif op == 'const':
            out.append(const_text(self.vals[t]))
        elif op == 'opaque':
            out.append(self.vals[t][:60])
        elif not self.args[t]:
            out.append(op_text(op))
        else:
            out.append('(' + op_text(op))
            for a in self.args[t]:
                out.append(' ')
                self._text(a, out, n, limit)
            out.append(')')


def _text(e):
    if isinstance(e, str):
        return e
    return '(' + ' '.join(_text(x) for x in e) + ')'


def op_text(op):
    if op.startswith('uf:'):
        return op[3:]
    if op.startswith('app:'):
        return op[4:]
    if ':' in op:
        parts = op.split(':')
        return '(_ %s %s)' % (parts[0], ' '.join(parts[1:]))
    return op


def unescape(s):
    def sub(m):
        return chr(int(m.group(1) or m.group(2), 16))
    return re.sub(r'\\u\{([0-9a-fA-F]{1,5})\}|\\u([0-9a-fA-F]{4})', sub, s)


def escape(s):
    out = []
    for ch in s:
        if ch == '"':
            out.append('""')
        elif 32 <= ord(ch) < 127 and ch != '\\':
            out.append(ch)
        else:
            out.append('\\u{%x}' % ord(ch))
    return '"' + ''.join(out) + '"'


def const_text(v):
    if v[0] == 'str':
        return escape(v[1])
    if v[0] == 'bv':
        return '(_ bv%d %d)' % (v[1], v[2])
    if v[0] == 'int':
        return str(v[1]) if v[1] >= 0 else '(- %d)' % -v[1]
    q = v[1]
    s = '(/ %d.0 %d.0)' % (abs(q.numerator), q.denominator) if q.denominator != 1 else '%d.0' % abs(q.numerator)
    return s if q >= 0 else '(- %s)' % s


def load_benchmark(bank, text):
    """Declarations and assertion roots of a printed benchmark (z3 :print_benchmark)."""
    roots, defs = [], {}
    for cmd in parse(text):
        if not isinstance(cmd, list) or not cmd:
            continue
        h = cmd[0]
        if h in ('declare-fun', 'declare-const'):
            bank.declare(cmd)
        elif h == 'define-fun' and not cmd[2]:
            defs[cmd[1]] = bank.term(cmd[4], defs=defs)
        elif h == 'assert':
            roots.append(bank.term(cmd[1], defs=defs))
    return roots


# ---------------------------------------------------------------- evaluation

class Undefined(Exception):
    pass


def _signed(v, w):
    return v - (1 << w) if v >> (w - 1) & 1 else v


def eval_op(op, vals, sorts, sort):
    """Value of op on argument values. BV values are ints in [0, 2^w)."""
    w = bv_width(sort)
    m = (1 << w) - 1 if w else None
    if op == 'true':
        return True
    if op == 'false':
        return False
    if op == 'not':
        return not vals[0]
    if op == 'and':
        return all(vals)
    if op == 'or':
        return any(vals)
    if op == 'xor':
        r = False
        for v in vals:
            r ^= v
        return r
    if op == '=>':
        return (not vals[0]) or vals[1]
    if op == '=':
        return all(v == vals[0] for v in vals[1:])
    if op == 'distinct':
        return len(set(vals)) == len(vals)
    if op == 'ite':
        return vals[1] if vals[0] else vals[2]
    if op in BV_SAME:
        a = vals[0]
        if op == 'bvadd':
            return sum(vals) & m
        if op == 'bvmul':
            r = 1
            for v in vals:
                r = r * v & m
            return r
        if op == 'bvand':
            r = m
            for v in vals:
                r &= v
            return r
        if op == 'bvor':
            r = 0
            for v in vals:
                r |= v
            return r
        if op == 'bvxor':
            r = 0
            for v in vals:
                r ^= v
            return r
        if op == 'bvnot':
            return ~a & m
        if op == 'bvneg':
            return -a & m
        b = vals[1]
        if op == 'bvsub':
            return (a - b) & m
        if op == 'bvnand':
            return ~(a & b) & m
        if op == 'bvnor':
            return ~(a | b) & m
        if op == 'bvxnor':
            return ~(a ^ b) & m
        if op == 'bvshl':
            return (a << b) & m if b < w else 0
        if op == 'bvlshr':
            return a >> b if b < w else 0
        if op == 'bvashr':
            return (_signed(a, w) >> min(b, w)) & m
        if op in ('bvudiv', 'bvudiv_i'):
            return m if b == 0 else a // b
        if op in ('bvurem', 'bvurem_i'):
            return a if b == 0 else a % b
        sa, sb = _signed(a, w), _signed(b, w)
        if op in ('bvsdiv', 'bvsdiv_i'):
            if sb == 0:
                return 1 if sa < 0 else m
            q = abs(sa) // abs(sb)
            return (q if (sa < 0) == (sb < 0) else -q) & m
        if op in ('bvsrem', 'bvsrem_i'):
            if sb == 0:
                return a
            r = abs(sa) % abs(sb)
            return (-r if sa < 0 else r) & m
        if op in ('bvsmod', 'bvsmod_i'):
            if sb == 0:
                return a
            r = abs(sa) % abs(sb)
            if r == 0:
                return 0
            if sa < 0 and sb > 0:
                return (sb - r) & m
            if sa > 0 and sb < 0:
                return (sb + r) & m
            if sa < 0 and sb < 0:
                return -r & m
            return r
        raise Undefined(op)
    if op in BV_CMP:
        a, b = vals
        wa = bv_width(sorts[0])
        if op in ('bvsle', 'bvslt', 'bvsge', 'bvsgt'):
            a, b = _signed(a, wa), _signed(b, wa)
        return {'bvule': a <= b, 'bvult': a < b, 'bvuge': a >= b, 'bvugt': a > b,
                'bvsle': a <= b, 'bvslt': a < b, 'bvsge': a >= b, 'bvsgt': a > b}[op]
    if op == 'concat':
        r = 0
        for v, s in zip(vals, sorts):
            r = (r << bv_width(s)) | v
        return r
    if op == 'bvcomp':
        return 1 if vals[0] == vals[1] else 0
    if op in ('bv2int', 'bv2nat', 'ubv_to_int'):
        return vals[0]
    if op == 'sbv_to_int':
        return _signed(vals[0], bv_width(sorts[0]))
    if ':' in op:
        name, *idx = op.split(':')
        idx = [int(i) for i in idx]
        a = vals[0]
        wa = bv_width(sorts[0])
        if name == 'extract':
            return (a >> idx[1]) & ((1 << (idx[0] - idx[1] + 1)) - 1)
        if name == 'zero_extend':
            return a
        if name == 'sign_extend':
            return _signed(a, wa) & m
        if name == 'rotate_left':
            k = idx[0] % wa
            return ((a << k) | (a >> (wa - k))) & m if k else a
        if name == 'rotate_right':
            k = idx[0] % wa
            return ((a >> k) | (a << (wa - k))) & m if k else a
        if name == 'repeat':
            r = 0
            for _ in range(idx[0]):
                r = (r << wa) | a
            return r
        if name == 'int2bv':
            return a % (1 << idx[0])
        if name == 'bit2bool':
            return (a >> idx[0]) & 1 == 1
    if op in STR_OPS:
        return eval_str(op, vals)
    if op in ARITH_CMP:
        a, b = vals
        return {'<=': a <= b, '<': a < b, '>=': a >= b, '>': a > b}[op]
    if op == '+':
        return sum(vals)
    if op == '*':
        r = 1
        for v in vals:
            r *= v
        return r
    if op == '-':
        return -vals[0] if len(vals) == 1 else vals[0] - sum(vals[1:])
    if op == 'abs':
        return abs(vals[0])
    if op == 'to_real':
        return Fraction(vals[0])
    if op == 'to_int':
        return int(vals[0] // 1)
    if op == 'is_int':
        return Fraction(vals[0]).denominator == 1
    if op in ('div', 'mod', 'rem', '/'):
        a, b = vals
        if b == 0:
            raise Undefined(op)
        if op == '/':
            return Fraction(a) / Fraction(b)
        q = a // b if b > 0 else -(a // -b)
        r = a - b * q
        if op == 'div':
            return q
        if op == 'mod':
            return r
        return r if b > 0 else -r
    raise Undefined(op)


def eval_str(op, v):
    if op == 'str.++':
        return ''.join(v)
    if op == 'str.len':
        return len(v[0])
    if op == 'str.at':
        s, i = v
        return s[i] if 0 <= i < len(s) else ''
    if op == 'str.substr':
        s, i, n = v
        return s[i:i + n] if 0 <= i < len(s) and n > 0 else ''
    if op == 'str.prefixof':
        return v[1].startswith(v[0])
    if op == 'str.suffixof':
        return v[1].endswith(v[0])
    if op == 'str.contains':
        return v[1] in v[0]
    if op == 'str.indexof':
        s, t, i = v
        if i < 0 or i > len(s):
            return -1
        return s.find(t, i)
    if op == 'str.replace':
        s, t, u = v
        return u + s if t == '' else s.replace(t, u, 1)
    if op == 'str.replace_all':
        s, t, u = v
        return s if t == '' else s.replace(t, u)
    if op in ('str.to_int', 'str.to.int'):
        return int(v[0]) if v[0] and all('0' <= c <= '9' for c in v[0]) else -1
    if op in ('str.from_int', 'int.to.str'):
        return str(v[0]) if v[0] >= 0 else ''
    if op == 'str.<':
        return v[0] < v[1]
    if op == 'str.<=':
        return v[0] <= v[1]
    if op == 'str.is_digit':
        return len(v[0]) == 1 and '0' <= v[0] <= '9'
    if op == 'str.to_code':
        return ord(v[0]) if len(v[0]) == 1 else -1
    if op == 'str.from_code':
        return chr(v[0]) if 0 <= v[0] <= 196607 else ''
    raise Undefined(op)


def random_env(sorts, rng):
    """Random values for variables of the given sorts; a quarter of the variables copy
    the value of an earlier variable of the same sort, so equalities are exercised."""
    env = []
    for i, s in enumerate(sorts):
        same = [j for j in range(i) if sorts[j] == s]
        if same and rng.random() < 0.25:
            env.append(env[rng.choice(same)])
        else:
            env.append(random_value(s, rng))
    return env


def random_value(sort, rng):
    if sort == 'Bool':
        return rng.random() < 0.5
    w = bv_width(sort)
    if w is not None:
        m = (1 << w) - 1
        r = rng.random()
        if r < 0.08:
            return 0
        if r < 0.14:
            return 1
        if r < 0.2:
            return m
        if r < 0.24:
            return 1 << (w - 1)
        if r < 0.3:
            return rng.randrange(min(w + 2, m + 1))
        return rng.getrandbits(w)
    if sort == 'Int':
        r = rng.random()
        if r < 0.4:
            return rng.randint(-4, 4)
        if r < 0.8:
            return rng.randint(-100, 100)
        return rng.randint(-10 ** 6, 10 ** 6)
    if sort == 'Real':
        return Fraction(rng.randint(-50, 50), rng.choice([1, 1, 2, 3, 7]))
    if sort == 'String':
        return ''.join(rng.choice('ab1') for _ in range(rng.choice([0, 0, 1, 1, 2, 3, 4, 6])))
    raise Undefined(sort)


# ---------------------------------------------------------------- patterns

class Pattern:
    """A tree over operators with variables v<i> (by sort) and literal constants."""
    __slots__ = ('node', 'vars', 'key', 'size', 'sort')

    def __init__(self, node, var_sorts, sort):
        self.node = node              # ('v', i) | ('c', val) | (op, child, ...)
        self.vars = var_sorts         # sorts of v0, v1, ...
        self.sort = sort
        self.key = text_of(node) + ' |' + ','.join(var_sorts)
        self.size = ops_of(node)


def text_of(n):
    if n[0] == 'v':
        return 'v%d' % n[1]
    if n[0] == 'c':
        return const_text(n[1])
    if len(n) == 1:
        return op_text(n[0])
    return '(' + op_text(n[0]) + ' ' + ' '.join(text_of(c) for c in n[1:]) + ')'


def ops_of(n):
    if n[0] in ('v', 'c'):
        return 0
    return 1 + sum(ops_of(c) for c in n[1:])


def nodes_of(n):
    if n[0] in ('v', 'c'):
        return 1
    return 1 + sum(nodes_of(c) for c in n[1:])


def special_const(val):
    if val[0] == 'str':
        return val[1] == ''
    if val[0] == 'bv':
        v, w = val[1], val[2]
        return v in (0, 1, (1 << w) - 1, 1 << (w - 1))
    if val[0] == 'int':
        return -1 <= val[1] <= 2
    return val[1] in (0, 1, -1)


def cut(bank, t, depth, max_arity=6, keep_consts=False):
    """The pattern of t cut at depth; leaves and deeper terms become variables.

    Returns (Pattern, leaf terms in variable order, constant values of the leaves) or
    None if t is outside the fragment or too wide. Non-special constants become
    variables marked in the returned list (their values are kept for instantiation).
    """
    leaves, index = [], {}

    def leaf(x):
        i = index.get(x)
        if i is None:
            i = index[x] = len(leaves)
            leaves.append(x)
        return ('v', i)

    def go(x, d):
        op = bank.ops[x]
        s = bank.sorts[x]
        if s is None:
            raise Undefined('sort')
        if op == 'const':
            if keep_consts or special_const(bank.vals[x]):
                return ('c', bank.vals[x])
            return leaf(x)
        if op in ('true', 'false'):
            return (op,)
        if d == 0 or not interpreted(op) or op in ('var', 'opaque'):
            return leaf(x)
        args = bank.args[x]
        if len(args) > max_arity:
            raise Undefined('arity')
        return (op,) + tuple(go(a, d - 1) for a in args)

    if not interpreted(bank.ops[t]) or bank.sorts[t] is None:
        return None
    try:
        node = go(t, depth)
    except Undefined:
        return None
    if node[0] == 'v':
        return None
    p = Pattern(node, [bank.sorts[x] for x in leaves], bank.sorts[t])
    return p, leaves


def eval_pattern(node, sorts_cache, env):
    """Value of a pattern node; env maps variable index to value."""
    k = node[0]
    if k == 'v':
        return env[node[1]]
    if k == 'c':
        v = node[1]
        return v[1] if v[0] in ('bv', 'int') else v[1]
    vals = [eval_pattern(c, sorts_cache, env) for c in node[1:]]
    return eval_op(k, vals, [sorts_cache[id(c)] for c in node[1:]], sorts_cache[id(node)])


def node_sorts(node, var_sorts, cache=None):
    """id(subnode) -> sort for every node of a pattern."""
    cache = {} if cache is None else cache

    def go(n):
        k = n[0]
        if k == 'v':
            s = var_sorts[n[1]]
        elif k == 'c':
            v = n[1]
            s = bv(v[2]) if v[0] == 'bv' else {'int': 'Int', 'real': 'Real', 'str': 'String'}[v[0]]
        elif k in ('true', 'false'):
            s = 'Bool'
        else:
            s = infer_sort(k, [go(c) for c in n[1:]])
        cache[id(n)] = s
        return s
    go(node)
    return cache


def smt_of(n, names):
    k = n[0]
    if k == 'v':
        return names[n[1]]
    if k == 'c':
        return const_text(n[1])
    if len(n) == 1:
        return op_text(k)
    return '(' + op_text(k) + ' ' + ' '.join(smt_of(c, names) for c in n[1:]) + ')'


# ---------------------------------------------------------------- running z3

def run_z3(z3, script, timeout=60, args=()):
    """stdout+stderr of z3 on script (bytes or str); None on timeout."""
    if isinstance(script, str):
        script = script.encode('utf-8', 'replace')
    try:
        p = subprocess.run([z3, '-in', '-smt2', 'pp.flat_assoc=false'] + list(args), input=script, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, timeout=timeout)
        return p.stdout.decode('utf-8', 'replace')
    except subprocess.TimeoutExpired:
        return None


def read_text(path, limit=None):
    with open(path, 'rb') as f:
        data = f.read() if limit is None else f.read(limit + 1)
    if limit is not None and len(data) > limit:
        return None
    return data.decode('utf-8', 'replace')


def list_files(roots, exts=('.smt2',)):
    out = []
    for r in roots:
        for d, _, fs in os.walk(r):
            for f in fs:
                if f.endswith(exts):
                    out.append(os.path.join(d, f))
    out.sort()
    return out
