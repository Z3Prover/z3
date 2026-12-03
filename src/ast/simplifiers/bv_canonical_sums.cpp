/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    bv_canonical_sums.cpp

Abstract:

    Canonical linear sums and balanced linear equalities for bit-vectors.
    See bv_canonical_sums.h.

    Two passes over the assertions: compute_forms gives every sum (and every
    zero-extended or low-extracted leaf) its linear form, bottom-up; rewrite
    then writes the sums used outside a sum, and the equalities with a sum
    side, from their forms. Sums used only inside other sums are not written.
    The size guard then compares the gates of the linear part before and
    after, and the rewrite is committed for all assertions or for none.

--*/
#include "ast/simplifiers/bv_canonical_sums.h"
#include "ast/ast_util.h"
#include "ast/rewriter/maximize_ac_sharing.h"
#include "ast/rewriter/rewriter_def.h"
#include "ast/rewriter/bit_blaster/bit_blaster_rewriter.h"
#include "util/statistics.h"
#include "util/stopwatch.h"
#include <climits>
#include "ast/ast_translation.h"

namespace bv {

    // The forms, the rewrite and the size guard, in one ast_manager: that of the
    // assertions, or the private manager of the guard.
    struct canonical_sums::imp {
        // a leaf: zext_w(base[eff-1:0]) in a form of width w
        struct leaf {
            expr*    base;
            unsigned eff;
        };
        struct item {
            leaf     l;
            rational k;
        };
        struct form {
            unsigned     w = 0;
            rational     c;
            vector<item> items;  // sorted by leaf, distinct leaves, 0 < k < 2^w
            bool         arith = false;  // built with a bvadd or bvsub
            bool         is_sum = false; // a linear term that is written from its form
        };

        ast_manager&         m;
        bv_util              m_bv;
        vector<form>         m_forms;
        obj_map<expr, unsigned> m_form_of;   // forms of the sums and of the extended or extracted leaves
        obj_map<expr, expr*> m_new;          // rewritten terms
        expr_ref_vector      m_pinned;
        ptr_vector<expr>     m_roots;        // the sums and balanced equalities the rewrite visited
        obj_map<expr, unsigned> m_order;     // translated term -> id of the original
        unsigned             m_num_sums = 0;
        unsigned             m_num_eqs = 0;

        imp(ast_manager& m) : m(m), m_bv(m), m_pinned(m) {}

        unsigned key(expr* e) const;
        bool leaf_lt(leaf const& a, leaf const& b) const;
        void normalize(form& f);
        void add_scaled(form& acc, expr* t, rational const& k);
        void add_scaled(form& acc, form const& f, rational const& k);
        bool is_leaf_like(form const& f) const;
        bool is_neg(rational const& k, unsigned w) const;
        void compute_form(app* e);
        void get_form(expr* t, form& f);
        bool is_sum(expr* t) const;
        bool has_sum() const {
            for (form const& f : m_forms)
                if (f.is_sum)
                    return true;
            return false;
        }
        bool is_balanced_eq(expr* e, expr*& a, expr*& b) const;
        expr* rewritten(expr* t) const { return m_new[t]; }
        expr* mk_leaf(leaf const& l, rational const& k, unsigned w);
        expr* mk_chain(vector<item> const& items, unsigned w);
        expr* mk_sum(form const& f);
        expr* mk_eq(expr* a, expr* b);
        void push_bases(form const& f, ptr_vector<expr>& todo, bool& pending);
        void compute_forms(expr_ref_vector const& fmls);
        expr* rewrite(expr* f);

        // the size guard, see below
        struct guard_side {
            obj_map<expr, expr*> cache;
            expr_ref_vector      outs;
            guard_side(ast_manager& m) : outs(m) {}
        };
        struct guard_state {
            expr_ref_vector      pinned;
            obj_hashtable<expr>  roots;
            expr_mark            rel;        // the roots and their ancestors
            obj_map<expr, expr*> leaves;     // leaf or cut node -> fresh constant
            obj_hashtable<expr>  cut;        // the cut nodes
            obj_map<expr, expr*> new_leaves; // the rewrite of a leaf or cut node -> its fresh constant
            obj_hashtable<expr>  new_cut;    // the rewrites of the cut nodes
            uint64_t             bits = 0;
            bool                 unexpected = false;
            guard_state(ast_manager& m) : pinned(m) {}
        };
        bool m_dry = false;                  // rewrite only finds the roots and builds nothing

        bool is_cheap(expr* t) const;
        void mark_roots(guard_state& g, ptr_vector<expr> const& asserted, ptr_vector<expr>& fmls);
        void guard_translate(guard_state& g, guard_side& side, expr* f, bool before, bool build);
        unsigned guard_gates(expr_ref_vector const& outs, bit_blaster_rewriter& bb);
        decision guard(ptr_vector<expr> const& fmls, unsigned max_bits, unsigned& gb, unsigned& ga, uint64_t& bits);
    };

    // The order of the leaves: by the id of their base in the manager of the
    // assertions (m_order maps a translated base to it), then by width.
    unsigned canonical_sums::imp::key(expr* e) const {
        unsigned k;
        return m_order.find(e, k) ? k : e->get_id();
    }

    bool canonical_sums::imp::leaf_lt(leaf const& a, leaf const& b) const {
        unsigned ka = key(a.base), kb = key(b.base);
        if (ka != kb)
            return ka < kb;
        return a.eff < b.eff;
    }

    // sort by leaf, merge equal leaves, reduce modulo 2^w, drop zero coefficients
    void canonical_sums::imp::normalize(form& f) {
        std::stable_sort(f.items.begin(), f.items.end(),
                  [&](item const& a, item const& b) { return leaf_lt(a.l, b.l); });
        unsigned j = 0;
        for (unsigned i = 0; i < f.items.size(); ++i) {
            if (j > 0 && f.items[j - 1].l.base == f.items[i].l.base && f.items[j - 1].l.eff == f.items[i].l.eff)
                f.items[j - 1].k += f.items[i].k;
            else
                f.items[j++] = f.items[i];
        }
        f.items.shrink(j);
        j = 0;
        for (unsigned i = 0; i < f.items.size(); ++i) {
            rational k = m_bv.norm(f.items[i].k, f.w);
            if (k.is_zero())
                continue;
            f.items[j] = f.items[i];
            f.items[j++].k = k;
        }
        f.items.shrink(j);
        f.c = m_bv.norm(f.c, f.w);
    }

    void canonical_sums::imp::add_scaled(form& acc, form const& f, rational const& k) {
        SASSERT(acc.w == f.w);
        acc.arith |= f.arith;
        acc.c += k * f.c;
        for (item const& it : f.items)
            acc.items.push_back({ it.l, k * it.k });
    }

    void canonical_sums::imp::add_scaled(form& acc, expr* t, rational const& k) {
        unsigned idx;
        rational v;
        if (m_form_of.find(t, idx))
            add_scaled(acc, m_forms[idx], k);
        else if (m_bv.is_numeral(t, v))
            acc.c += k * v;
        else
            acc.items.push_back({ { t, m_bv.get_bv_size(t) }, k });
    }

    bool canonical_sums::imp::is_leaf_like(form const& f) const {
        return f.c.is_zero() && f.items.size() == 1 && f.items[0].k.is_one();
    }

    // k is written as -(2^w - k); the self-negating 2^(w-1) stays positive
    bool canonical_sums::imp::is_neg(rational const& k, unsigned w) const {
        return k > rational::power_of_two(w - 1);
    }

    void canonical_sums::imp::compute_form(app* e) {
        form f;
        f.w = m_bv.get_bv_size(e);
        rational v;
        bool lin = false;
        // 1-bit sums are exclusive ors; the rewriter writes them as bit operations
        if (e->get_family_id() != m_bv.get_fid() || f.w == 1)
            return;
        switch (e->get_decl_kind()) {
        case OP_BADD:
            for (expr* arg : *e)
                add_scaled(f, arg, rational::one());
            lin = f.arith = true;
            break;
        case OP_BSUB:
            for (unsigned i = 0; i < e->get_num_args(); ++i)
                add_scaled(f, e->get_arg(i), i == 0 ? rational::one() : rational::minus_one());
            lin = f.arith = true;
            break;
        case OP_BNEG:
            add_scaled(f, e->get_arg(0), rational::minus_one());
            lin = true;
            break;
        case OP_BNOT:
            // ~t = -t - 1: the form of the output of mk_sum, which is then a fixed point
            add_scaled(f, e->get_arg(0), rational::minus_one());
            f.c -= rational::one();
            lin = true;
            break;
        case OP_BMUL: {
            // (bvmul k t): coefficient k on the leaf t. Over a sum t only k = -1 is
            // read (as a negation); other multiples of sums are leaves, not distributed.
            if (e->get_num_args() != 2)
                return;
            expr* t;
            if (m_bv.is_numeral(e->get_arg(0), v))
                t = e->get_arg(1);
            else if (m_bv.is_numeral(e->get_arg(1), v))
                t = e->get_arg(0);
            else
                return;
            if (m_bv.is_numeral(t))
                return;
            rational all_ones = rational::power_of_two(f.w) - rational::one();
            if (is_sum(t) && v != all_ones)
                return;
            add_scaled(f, t, v);
            lin = true;
            break;
        }
        case OP_EXTRACT: {
            // the low w bits of a form of width >= w
            expr* arg = e->get_arg(0);
            if (m_bv.get_extract_low(e) != 0 || m_bv.is_numeral(arg))
                return;
            unsigned idx;
            if (m_form_of.find(arg, idx)) {
                form const* g = &m_forms[idx];
                // through a zero extension of a sum s: the low bits of s
                unsigned sidx;
                if (!g->is_sum && is_leaf_like(*g) && g->items[0].l.eff >= f.w &&
                    m_form_of.find(g->items[0].l.base, sidx) && m_forms[sidx].is_sum)
                    g = &m_forms[sidx];
                f.c = g->c;
                for (item const& it : g->items)
                    f.items.push_back({ { it.l.base, std::min(it.l.eff, f.w) }, it.k });
                lin = g->is_sum;
                f.arith = g->arith;
            }
            else
                f.items.push_back({ { arg, f.w }, rational::one() });
            break;
        }
        case OP_CONCAT:
        case OP_ZERO_EXT: {
            // zero extension of a leaf: the same leaf at a larger width
            expr* sub;
            if (e->get_decl_kind() == OP_CONCAT) {
                if (e->get_num_args() != 2 || !m_bv.is_numeral(e->get_arg(0), v) || !v.is_zero())
                    return;
                sub = e->get_arg(1);
            }
            else
                sub = e->get_arg(0);
            if (m_bv.is_numeral(sub))
                return;
            unsigned idx;
            if (m_form_of.find(sub, idx) && is_leaf_like(m_forms[idx]))
                f.items.push_back(m_forms[idx].items[0]);
            else
                f.items.push_back({ { sub, m_bv.get_bv_size(sub) }, rational::one() });
            break;
        }
        default:
            return;
        }
        normalize(f);
        // Only a form with a bvadd or bvsub in it is written: a lone bvnot, bvneg or
        // (bvmul k t) on a leaf stays as it is. A sum that reduces to a leaf, such as
        // (bvadd x 0), is written as the leaf.
        f.is_sum = lin && f.arith;
        m_form_of.insert(e, m_forms.size());
        m_forms.push_back(f);
    }

    void canonical_sums::imp::get_form(expr* t, form& f) {
        f = form();
        f.w = m_bv.get_bv_size(t);
        add_scaled(f, t, rational::one());
        normalize(f);
    }

    bool canonical_sums::imp::is_sum(expr* t) const {
        unsigned idx;
        return m_form_of.find(t, idx) && m_forms[idx].is_sum;
    }

    bool canonical_sums::imp::is_balanced_eq(expr* e, expr*& a, expr*& b) const {
        return m.is_eq(e, a, b) && m_bv.is_bv(a) && (is_sum(a) || is_sum(b));
    }

    // k * zext_w(base[eff-1:0]), with base rewritten
    expr* canonical_sums::imp::mk_leaf(leaf const& l, rational const& k, unsigned w) {
        expr* t = rewritten(l.base);
        unsigned bw = m_bv.get_bv_size(l.base);
        SASSERT(l.eff <= bw && l.eff <= w);
        if (l.eff < bw)
            t = m_bv.mk_extract(l.eff - 1, 0, t);
        if (l.eff < w)
            t = m_bv.mk_concat(m_bv.mk_numeral(rational::zero(), w - l.eff), t);
        if (!k.is_one())
            t = m_bv.mk_bv_mul(m_bv.mk_numeral(k, w), t);
        m_pinned.push_back(t);
        return t;
    }

    // the n-ary sum of the leaves, in the order of the form
    expr* canonical_sums::imp::mk_chain(vector<item> const& items, unsigned w) {
        SASSERT(!items.empty());
        ptr_buffer<expr> args;
        for (item const& it : items)
            args.push_back(mk_leaf(it.l, it.k, w));
        if (args.size() == 1)
            return args[0];
        expr* r = m_bv.mk_bv_add(args);
        m_pinned.push_back(r);
        return r;
    }

    expr* canonical_sums::imp::mk_sum(form const& f) {
        vector<item> P, N;
        rational M = rational::power_of_two(f.w);
        for (item const& it : f.items) {
            if (is_neg(it.k, f.w))
                N.push_back({ it.l, M - it.k });
            else
                P.push_back(it);
        }
        rational c = f.c;
        expr* r = P.empty() ? nullptr : mk_chain(P, f.w);
        if (!N.empty()) {
            // -n = ~n + 1
            expr* n = m_bv.mk_bv_not(mk_chain(N, f.w));
            m_pinned.push_back(n);
            r = r ? m_bv.mk_bv_add(r, n) : n;
            m_pinned.push_back(r);
            c = m_bv.norm(c + rational::one(), f.w);
        }
        if (!r)
            r = m_bv.mk_numeral(c, f.w);
        else if (!c.is_zero())
            r = m_bv.mk_bv_add(r, m_bv.mk_numeral(c, f.w));
        m_pinned.push_back(r);
        return r;
    }

    expr* canonical_sums::imp::mk_eq(expr* a, expr* b) {
        form fa, fb;
        get_form(a, fa);
        get_form(b, fb);
        form d;
        d.w = fa.w;
        add_scaled(d, fa, rational::one());
        add_scaled(d, fb, rational::minus_one());
        normalize(d);
        vector<item> P, N;
        rational M = rational::power_of_two(d.w);
        for (item const& it : d.items) {
            if (is_neg(it.k, d.w))
                N.push_back({ it.l, M - it.k });
            else
                P.push_back(it);
        }
        // P - N + c = 0; orient so that P is the larger side
        rational c = d.c;
        if (N.size() > P.size() || (!N.empty() && N.size() == P.size() && leaf_lt(N[0].l, P[0].l))) {
            std::swap(P, N);
            c = m_bv.norm(-c, d.w);
        }
        expr* r;
        if (P.empty())
            r = m.mk_bool_val(c.is_zero());
        else if (N.empty()) {
            expr* rhs = m_bv.mk_numeral(m_bv.norm(-c, d.w), d.w);
            m_pinned.push_back(rhs);
            r = m.mk_eq(mk_chain(P, d.w), rhs);
        }
        else {
            expr* lhs = mk_chain(P, d.w);
            if (!c.is_zero()) {
                lhs = m_bv.mk_bv_add(lhs, m_bv.mk_numeral(c, d.w));
                m_pinned.push_back(lhs);
            }
            r = m.mk_eq(lhs, mk_chain(N, d.w));
        }
        m_pinned.push_back(r);
        return r;
    }

    void canonical_sums::imp::push_bases(form const& f, ptr_vector<expr>& todo, bool& pending) {
        for (item const& it : f.items) {
            if (!m_new.contains(it.l.base)) {
                todo.push_back(it.l.base);
                pending = true;
            }
        }
    }

    void canonical_sums::imp::compute_forms(expr_ref_vector const& fmls) {
        ast_mark visited;
        ptr_vector<expr> todo;
        for (expr* f : fmls)
            todo.push_back(f);
        while (!todo.empty()) {
            expr* e = todo.back();
            if (visited.is_marked(e)) {
                todo.pop_back();
                continue;
            }
            if (!is_app(e)) {
                // quantifiers and variables are leaves; their bodies are not entered
                visited.mark(e, true);
                todo.pop_back();
                continue;
            }
            bool pending = false;
            for (expr* arg : *to_app(e)) {
                if (!visited.is_marked(arg)) {
                    todo.push_back(arg);
                    pending = true;
                }
            }
            if (pending)
                continue;
            todo.pop_back();
            visited.mark(e, true);
            if (m_bv.is_bv(e))
                compute_form(to_app(e));
        }
    }

    expr* canonical_sums::imp::rewrite(expr* root) {
        ptr_vector<expr> todo;
        todo.push_back(root);
        ptr_buffer<expr> args;
        while (!todo.empty()) {
            expr* e = todo.back();
            if (m_new.contains(e)) {
                todo.pop_back();
                continue;
            }
            if (!is_app(e)) {
                m_new.insert(e, e);
                todo.pop_back();
                continue;
            }
            bool pending = false;
            expr *a = nullptr, *b = nullptr;
            unsigned idx = 0;
            bool sum = m_form_of.find(e, idx) && m_forms[idx].is_sum;
            bool eq = !sum && is_balanced_eq(e, a, b);
            if (sum)
                push_bases(m_forms[idx], todo, pending);
            else if (eq) {
                form fa, fb;
                get_form(a, fa);
                get_form(b, fb);
                push_bases(fa, todo, pending);
                push_bases(fb, todo, pending);
            }
            else {
                for (expr* arg : *to_app(e)) {
                    if (!m_new.contains(arg)) {
                        todo.push_back(arg);
                        pending = true;
                    }
                }
            }
            if (pending)
                continue;
            todo.pop_back();
            if (m_dry) {
                if (sum || eq)
                    m_roots.push_back(e);
                m_new.insert(e, e);
                continue;
            }
            expr* r;
            if (sum) {
                r = mk_sum(m_forms[idx]);
                m_roots.push_back(e);
                if (r != e)
                    ++m_num_sums;
            }
            else if (eq) {
                r = mk_eq(a, b);
                m_roots.push_back(e);
                if (r != e)
                    ++m_num_eqs;
            }
            else {
                args.reset();
                bool changed = false;
                for (expr* arg : *to_app(e)) {
                    expr* n = rewritten(arg);
                    changed |= n != arg;
                    args.push_back(n);
                }
                r = e;
                if (changed) {
                    r = m.mk_app(to_app(e)->get_decl(), args.size(), args.data());
                    m_pinned.push_back(r);
                }
            }
            m_new.insert(e, r);
        }
        return rewritten(root);
    }

    // The size guard compares two circuits: the assertions that contain a sum or a
    // balanced equality the rewrite visited (a root), before and after the rewrite,
    // each cut down to the part that the rewrite can change and that is cheap to
    // blast. A node is
    //   copied:  numerals; before, a node with a form, a root, or an ancestor of a
    //            root with a cheap operator (is_cheap); after, any cheap operator,
    //            which covers the sums, equalities and context the rewrite writes;
    //   a leaf:  a term without a root in it, or, before, the first term on a path
    //            from a root to a leaf of its form that has no form. It is a fresh
    //            constant, the same one for the term and its rewrite;
    //   cut:     an ancestor of a root that is not cheap (a multiplier, an
    //            uninterpreted function, ...). It is a fresh constant, and its
    //            arguments are outputs of the circuit, all of their bits used.
    // The context above the roots tells which bits of a sum are used and which are
    // compared with constants: blasted alone, the sums count gates that the
    // bit-blaster never builds or simplifies away.
    // operators that the bit-blaster blasts in about linear size (given their
    // arguments), on Boolean and bit-vector terms
    bool canonical_sums::imp::is_cheap(expr* t) const {
        if (!is_app(t))
            return false;
        app* a = to_app(t);
        if (!m.is_bool(a) && !m_bv.is_bv(a))
            return false;
        for (expr* arg : *a)
            if (!m.is_bool(arg) && !m_bv.is_bv(arg))
                return false;
        if (a->get_family_id() == m.get_basic_family_id())
            return true;
        if (a->get_family_id() != m_bv.get_fid())
            return false;
        switch (a->get_decl_kind()) {
        case OP_BV_NUM:
        case OP_BADD: case OP_BSUB: case OP_BNEG: case OP_BNOT:
        case OP_BAND: case OP_BOR: case OP_BXOR: case OP_BNAND: case OP_BNOR: case OP_BXNOR:
        case OP_EXTRACT: case OP_CONCAT: case OP_ZERO_EXT: case OP_SIGN_EXT: case OP_REPEAT:
        case OP_ROTATE_LEFT: case OP_ROTATE_RIGHT:
        case OP_ULEQ: case OP_SLEQ: case OP_UGEQ: case OP_SGEQ:
        case OP_ULT: case OP_SLT: case OP_UGT: case OP_SGT:
        case OP_BIT2BOOL: case OP_BREDOR: case OP_BREDAND: case OP_BCOMP:
            return true;
        case OP_BMUL:
            return a->get_num_args() == 2 && (m_bv.is_numeral(a->get_arg(0)) || m_bv.is_numeral(a->get_arg(1)));
        case OP_BSHL: case OP_BLSHR: case OP_BASHR:
            return m_bv.is_numeral(a->get_arg(1));
        default:
            return false;
        }
    }

    // The copy of the circuit of the assertion f in side, its outputs in side.outs,
    // and its bits in g.bits. Without build, only the bits of the before side are
    // counted: no term is created, and side.outs is not filled.
    void canonical_sums::imp::guard_translate(guard_state& g, guard_side& side, expr* f, bool before, bool build) {
        SASSERT(build || before);
        enum kind_t { KEEP, COPY, LEAF, CUT };
        ptr_vector<expr> todo;
        ptr_buffer<expr> args;
        todo.push_back(f);
        while (!todo.empty()) {
            expr* e = todo.back();
            if (side.cache.contains(e)) {
                todo.pop_back();
                continue;
            }
            expr* r = nullptr;
            kind_t k;
            if (m_bv.is_numeral(e) || m.is_true(e) || m.is_false(e))
                k = KEEP;
            else if (before) {
                if (m_form_of.contains(e) || g.roots.contains(e))
                    k = COPY;
                else if (g.rel.is_marked(e))
                    k = is_cheap(e) ? COPY : CUT;
                else
                    k = LEAF;
            }
            else if (g.new_leaves.find(e, r))
                k = g.new_cut.contains(e) ? CUT : LEAF;
            else if (is_cheap(e))
                k = COPY;
            else {
                // not built by the rewrite from the terms of the before side
                g.unexpected = true;
                k = LEAF;
            }
            if (k == KEEP || k == LEAF) {
                todo.pop_back();
                if (k == KEEP || !build)
                    r = e;
                else if (!r) {
                    r = m.mk_fresh_const("cs", e->get_sort());
                    g.pinned.push_back(r);
                    if (before)
                        g.leaves.insert(e, r);
                }
                side.cache.insert(e, r);
                continue;
            }
            bool pending = false;
            for (expr* arg : *to_app(e)) {
                if (!side.cache.contains(arg)) {
                    todo.push_back(arg);
                    pending = true;
                }
            }
            if (pending)
                continue;
            todo.pop_back();
            if (k == CUT) {
                if (!build) {
                    side.cache.insert(e, e);
                    continue;
                }
                for (expr* arg : *to_app(e))
                    side.outs.push_back(side.cache[arg]);
                if (!r) {
                    r = m.mk_fresh_const("cs", e->get_sort());
                    g.pinned.push_back(r);
                    g.leaves.insert(e, r);
                    g.cut.insert(e);
                }
                side.cache.insert(e, r);
                continue;
            }
            uint64_t w = m_bv.is_bv(e) ? m_bv.get_bv_size(e) : 1;
            g.bits += m_bv.is_bv_mul(e) ? w * w : w;
            if (!build) {
                side.cache.insert(e, e);
                continue;
            }
            args.reset();
            for (expr* arg : *to_app(e))
                args.push_back(side.cache[arg]);
            r = m.mk_app(to_app(e)->get_decl(), args.size(), args.data());
            g.pinned.push_back(r);
            side.cache.insert(e, r);
        }
        if (build)
            side.outs.push_back(side.cache[f]);
    }

    // The distinct gates of the blasted outputs: Boolean terms with arguments, other
    // than negations, reachable from them (from the bits of a bit-vector). The
    // outputs are first associated by max-bv-sharing, as the preamble does.
    unsigned canonical_sums::imp::guard_gates(expr_ref_vector const& outs, bit_blaster_rewriter& bb) {
        maximize_bv_sharing_rw ms(m);
        expr_ref r1(m), r2(m);
        proof_ref pr(m);
        expr_ref_vector bits(m);
        for (expr* r : outs) {
            ms(r, r1, pr);
            bb(r1, r2, pr);
            if (m_bv.is_mkbv(r2))
                bits.append(to_app(r2)->get_num_args(), to_app(r2)->get_args());
            else
                bits.push_back(r2);
        }
        ast_mark visited;
        ptr_vector<expr> todo;
        for (expr* b : bits)
            todo.push_back(b);
        unsigned n = 0;
        while (!todo.empty()) {
            expr* e = todo.back();
            todo.pop_back();
            if (visited.is_marked(e) || !is_app(e))
                continue;
            visited.mark(e, true);
            if (to_app(e)->get_num_args() == 0)
                continue;
            if (m.is_bool(e) && !m.is_not(e))
                ++n;
            for (expr* arg : *to_app(e))
                todo.push_back(arg);
        }
        return n;
    }

    // Mark the roots g.roots and their ancestors in the assertions, also those below
    // a root (a multiple of a sum in a sum); fmls: the assertions that have a root.
    void canonical_sums::imp::mark_roots(guard_state& g, ptr_vector<expr> const& asserted, ptr_vector<expr>& fmls) {
        ptr_vector<expr> todo;
        ast_mark visited;
        for (expr* f : asserted) {
            todo.push_back(f);
            while (!todo.empty()) {
                expr* e = todo.back();
                if (visited.is_marked(e)) {
                    todo.pop_back();
                    continue;
                }
                bool pending = false;
                if (is_app(e))
                    for (expr* arg : *to_app(e))
                        if (!visited.is_marked(arg)) {
                            todo.push_back(arg);
                            pending = true;
                        }
                if (pending)
                    continue;
                todo.pop_back();
                visited.mark(e, true);
                bool r = g.roots.contains(e);
                if (!r && is_app(e))
                    for (expr* arg : *to_app(e))
                        r |= g.rel.is_marked(arg);
                if (r)
                    g.rel.mark(e, true);
            }
            if (g.rel.is_marked(f))
                fmls.push_back(f);
        }
    }

    // The gates of the circuit of the assertions fmls, which have been rewritten and
    // all have a root, before and after the rewrite; bits: the bits of the circuit.
    // Over the bound max_bits, or for an unexpected term, nothing is blasted.
    canonical_sums::decision canonical_sums::imp::guard(ptr_vector<expr> const& asserted, unsigned max_bits,
                                                        unsigned& gb, unsigned& ga, uint64_t& bits) {
        guard_state g(m);
        for (expr* e : m_roots)
            g.roots.insert(e);
        ptr_vector<expr> fmls;
        mark_roots(g, asserted, fmls);
        guard_side before(m), after(m);
        for (expr* f : fmls)
            guard_translate(g, before, f, true, true);
        // a leaf of the rewrite is the rewrite of a leaf; the first one wins
        for (auto const& [e, fresh] : g.leaves) {
            expr* n;
            if (m_new.find(e, n) && !g.new_leaves.contains(n)) {
                g.new_leaves.insert(n, fresh);
                if (g.cut.contains(e))
                    g.new_cut.insert(n);
            }
        }
        for (expr* f : fmls)
            guard_translate(g, after, rewritten(f), false, true);
        bits = g.bits;
        if (g.unexpected)
            return decision::unexpected;
        if (g.bits > max_bits)
            return decision::over_cap;
        bit_blaster_rewriter bb(m, params_ref());
        gb = guard_gates(before.outs, bb);
        ga = guard_gates(after.outs, bb);
        return ga < gb ? decision::accept : decision::reject;
    }

    static void add_sat(unsigned& acc, uint64_t v) {
        acc = static_cast<unsigned>(std::min<uint64_t>(static_cast<uint64_t>(acc) + v, UINT_MAX));
    }

    // The decision of the size guard for the assertions fmls. It is taken on a copy
    // of the assertions with a root in a private ast_manager, and the manager of the
    // assertions is not changed: no term is created in it, and its resource counter
    // does not move. Created terms take ids that later steps order by, so a rejected
    // rewrite leaves the run as if the step had not run, and an accepted one as if
    // it had run without the guard. The leaves are ordered by the ids of the
    // originals, so the copy is rewritten as the assertions would be.
    canonical_sums::decision canonical_sums::measure(expr_ref_vector const& asserted) {
        stopwatch sw;
        sw.start();
        // In the manager of the assertions, without creating a term: the forms, the
        // roots (a rewrite that builds nothing), the assertions with a root, and the
        // bits of the before side, which bound the bits of the circuit from below.
        imp probe(m);
        probe.compute_forms(asserted);
        if (!probe.has_sum())
            return decision::unchanged;
        probe.m_dry = true;
        for (expr* f : asserted)
            probe.rewrite(f);
        imp::guard_state gp(m);
        for (expr* e : probe.m_roots)
            gp.roots.insert(e);
        ptr_vector<expr> all, fmls;
        for (expr* f : asserted)
            all.push_back(f);
        probe.mark_roots(gp, all, fmls);
        if (fmls.empty())
            return decision::unchanged;
        {
            imp::guard_side side(m);
            for (expr* f : fmls)
                probe.guard_translate(gp, side, f, true, false);
        }
        if (gp.bits > m_guard_max_bits) {
            ++m_num_over_cap;
            add_sat(m_guard_bits, gp.bits);
            IF_VERBOSE(2, verbose_stream() << "(bv-canonical-sums :roots " << probe.m_roots.size() << " :bits " << gp.bits
                       << " :max-bits " << m_guard_max_bits << " :time " << sw.get_current_seconds() << " :over-cap)\n");
            return decision::over_cap;
        }
        reslimit& lim = m.limit();
        if (!lim.not_canceled())
            return decision::unchanged;
        uint64_t mem0 = memory::get_allocation_size();
        unsigned gb = 0, ga = 0, roots = 0;
        uint64_t bits = 0;
        double mb = 0;
        decision d = decision::unchanged;
        try {
            // not ast_manager(m, ...): that one would write to the trace stream of m
            ast_manager m2;
            m2.copy_families_plugins(m);
            m2.update_fresh_id(m);
            // a cancellation of the assertions' manager reaches the copy, and the copy
            // gets the budget the assertions' manager has left; its count is not
            // passed back
            struct scoped_child {
                reslimit& parent;
                reslimit& child;
                scoped_child(reslimit& p, reslimit& c) : parent(p), child(c) { parent.push_child(&child); }
                ~scoped_child() { child.reset_count(); parent.pop_child(&child); }
            } _child(lim, m2.limit());
            ast_translation tr(m, m2, false);
            imp c(m2);
            expr_ref_vector fmls2(m2);
            ptr_vector<expr> todo_s, todo_t;
            ast_mark visited;
            for (expr* f : fmls) {
                expr* t = tr(f);
                fmls2.push_back(t);
                // the copy has the structure of the original: map it pointwise
                todo_s.push_back(f);
                todo_t.push_back(t);
                while (!todo_s.empty()) {
                    expr* a = todo_s.back(), *b = todo_t.back();
                    todo_s.pop_back();
                    todo_t.pop_back();
                    if (visited.is_marked(a))
                        continue;
                    visited.mark(a, true);
                    c.m_order.insert(b, a->get_id());
                    if (!is_app(a))
                        continue;
                    SASSERT(is_app(b) && to_app(a)->get_num_args() == to_app(b)->get_num_args());
                    for (unsigned i = 0; i < to_app(a)->get_num_args(); ++i) {
                        todo_s.push_back(to_app(a)->get_arg(i));
                        todo_t.push_back(to_app(b)->get_arg(i));
                    }
                }
            }
            c.compute_forms(fmls2);
            bool changed = false;
            ptr_vector<expr> fs2;
            for (expr* f : fmls2) {
                changed |= c.rewrite(f) != f;
                fs2.push_back(f);
            }
            if (!changed)
                return decision::unchanged;
            d = c.guard(fs2, m_guard_max_bits, gb, ga, bits);
            roots = c.m_roots.size();
            // what the private manager allocated and still holds, most of it in its
            // allocator: about the memory the guard needs
            uint64_t mem1 = memory::get_allocation_size();
            mb = static_cast<double>(mem1 - std::min(mem0, mem1)) / (1024.0 * 1024.0);
        }
        catch (z3_exception& ex) {
            // the copy ran out of the budget of the assertions' manager: do no harm
            if (!m.limit().not_canceled())
                throw;
            ++m_num_limit;
            IF_VERBOSE(2, verbose_stream() << "(bv-canonical-sums :guard-limit \"" << ex.what() << "\" :unchanged)\n");
            return decision::unchanged;
        }
        add_sat(m_guard_bits, bits);
        switch (d) {
        case decision::accept:
        case decision::reject:
            add_sat(m_gates_before, gb);
            add_sat(m_gates_after, ga);
            ++(d == decision::accept ? m_num_accept : m_num_reject);
            IF_VERBOSE(2, verbose_stream() << "(bv-canonical-sums :roots " << roots << " :bits " << bits
                       << " :gates-before " << gb << " :gates-after " << ga << " :time " << sw.get_current_seconds() << " :mb " << mb
                       << (d == decision::accept ? " :accept" : " :reject") << ")\n");
            break;
        case decision::over_cap:
            ++m_num_over_cap;
            IF_VERBOSE(2, verbose_stream() << "(bv-canonical-sums :roots " << roots << " :bits " << bits
                       << " :max-bits " << m_guard_max_bits << " :time " << sw.get_current_seconds() << " :mb " << mb << " :over-cap)\n");
            break;
        case decision::unexpected:
            ++m_num_unexpected;
            IF_VERBOSE(2, verbose_stream() << "(bv-canonical-sums :guard \"unexpected term in a rewrite\" :unchanged)\n");
            break;
        default:
            break;
        }
        return d;
    }

    // The rewrite of all assertions, in their manager.
    void canonical_sums::rewrite_all() {
        imp c(m);
        expr_ref_vector fmls(m);
        for (unsigned i : indices())
            fmls.push_back(m_fmls[i].fml());
        c.compute_forms(fmls);
        unsigned_vector changed;
        expr_ref_vector nfs(m);
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            expr* nf = c.rewrite(f);
            if (nf != f) {
                changed.push_back(i);
                nfs.push_back(nf);
            }
        }
        m_num_sums += c.m_num_sums;
        m_num_eqs += c.m_num_eqs;
        for (unsigned j = 0; j < changed.size(); ++j) {
            unsigned i = changed[j];
            auto [f, p, d] = m_fmls[i]();
            expr* nf = nfs.get(j);
            proof_ref pr(m);
            if (m.proofs_enabled())
                pr = m.mk_rewrite(f, nf);
            m_fmls.update(i, dependent_expr(m, nf, mp(p, pr), d));
        }
    }

    void canonical_sums::reduce() {
        if (m_guard) {
            // indices() would move the resource counter
            expr_ref_vector fmls(m);
            for (unsigned i = qhead(); i < qtail() && !m_fmls.inconsistent(); ++i)
                fmls.push_back(m_fmls[i].fml());
            if (measure(fmls) != decision::accept)
                return;
        }
        rewrite_all();
    }

    void canonical_sums::updt_params(params_ref const& p) {
        m_guard = p.get_bool("size_guard", true);
        m_guard_max_bits = p.get_uint("size_guard_max_bits", default_guard_max_bits);
    }

    void canonical_sums::collect_param_descrs(param_descrs& r) {
        r.insert("size_guard", CPK_BOOL,
                 "keep the rewrite only if it shrinks the bit-blasted sums and their context (counted in distinct gates)", "true");
        r.insert("size_guard_max_bits", CPK_UINT,
                 "leave the goal unchanged if the size guard would blast more bits than this",
                 // default_guard_max_bits; param_descrs keeps a pointer to the text, so a literal
                 "1000000");
    }

    void canonical_sums::collect_statistics(statistics& st) const {
        st.update("bv-canonical-sums", m_num_sums);
        st.update("bv-canonical-eqs", m_num_eqs);
        st.update("bv-canonical-guard-accept", m_num_accept);
        st.update("bv-canonical-guard-reject", m_num_reject);
        st.update("bv-canonical-guard-over-cap", m_num_over_cap);
        st.update("bv-canonical-guard-limit", m_num_limit);
        st.update("bv-canonical-guard-unexpected", m_num_unexpected);
        st.update("bv-canonical-guard-gates-before", m_gates_before);
        st.update("bv-canonical-guard-gates-after", m_gates_after);
        st.update("bv-canonical-guard-bits", m_guard_bits);
    }

    void canonical_sums::reset_statistics() {
        m_num_sums = m_num_eqs = 0;
        m_num_accept = m_num_reject = m_num_over_cap = m_num_limit = m_num_unexpected = 0;
        m_gates_before = m_gates_after = m_guard_bits = 0;
    }
}
