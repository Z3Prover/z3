/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/arena_linear_bv.h"
#include "ast/arena/arena_bv_rewriter.h"
#include "ast/arena/arena_node_set.h"
#include "ast/ast_translation.h"
#include "ast/rewriter/bv_linear_form.h"
#include "ast/rewriter/bit_blaster/bv_shared_circuit.h"
#include <tuple>
#include <utility>

namespace arena {
namespace {
struct cap {};
struct transaction {
    rewrite_arena& a;
    rewrite_arena::checkpoint saved;
    bool committed = false;
    explicit transaction(rewrite_arena& a): a(a), saved(a.mark()) {}
    ~transaction() { if (!committed) a.rollback(saved); }
};

struct planner {
    using form = bv::linear_form<node_id>;
    using leaf = form::leaf;
    using item = form::item;
    rewrite_builder& b;
    query_view const& view;
    linear_bv::result& stats;
    uint64_t max_entries;
    bool legacy = false;
    unsigned_vector const* order = nullptr;
    vector<form> forms;
    node_index_map<unsigned> form_of;
    node_index_map<node_id> replacement;

    planner(rewrite_builder& b, query_view const& v, linear_bv::result& s, unsigned max_entries):
        b(b), view(v), stats(s), max_entries(max_entries) {}
    void tick() { if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG); }
    unsigned width(node_id n) const { return b.bv.get_bv_size(b.a.get_sort(n)); }
    unsigned key(node_id n) const {
        if (!legacy) return view.sites[view.positions.find(n.index)].canonical;
        if (order && n.index < order->size() && (*order)[n.index] != UINT_MAX) return (*order)[n.index];
        return n.index;
    }
    bool less(leaf const& x, leaf const& y) const {
        return key(x.base) != key(y.base) ? key(x.base) < key(y.base) : x.eff < y.eff;
    }
    void charge(uint64_t entries) {
        if (entries > max_entries - stats.form_entries) throw cap{};
        stats.form_entries += entries;
    }
    void normalize(form& f) {
        tick();
        f.normalize([&](leaf const& x, leaf const& y) { return less(x, y); });
    }
    void add(form& f, form const& g, rational const& k) {
        charge(g.items.size());
        f.add_scaled(g, k);
    }
    void add(form& f, node_id n, rational const& k) {
        unsigned index;
        rational value;
        if (form_of.find(n.index, index)) add(f, forms[index], k);
        else if (b.bv_numeral(n, value)) f.c += k * value;
        else { charge(1); f.items.push_back({{n, width(n)}, k}); }
    }
    bool sum(node_id n) const {
        unsigned i;
        return form_of.find(n.index, i) && forms[i].is_sum;
    }
    node_id number(rational const& value, unsigned w) {
        parameter ps[] = {parameter(b.bv.norm(value, w)), parameter(static_cast<int>(w))};
        return b.mk(b.bv.get_fid(), OP_BV_NUM, {}, 2, ps);
    }
    void compute(node_id n) {
        if (!b.bv.is_bv_sort(b.a.get_sort(n)) || width(n) == 1 ||
            b.a.get_decl(n)->get_family_id() != b.bv.get_fid()) return;
        form f;
        f.w = width(n);
        auto args = b.args_view(n);
        bool lin = false;
        rational value;
        switch (b.a.get_decl(n)->get_decl_kind()) {
        case OP_BADD:
        case OP_BSUB:
            for (unsigned i = 0; i < args.size(); ++i)
                add(f, args[i], b.is_bv(n, OP_BSUB) && i ? rational::minus_one() : rational::one());
            lin = f.arith = true;
            break;
        case OP_BNEG: case OP_BNOT:
            add(f, args[0], rational::minus_one());
            if (b.is_bv(n, OP_BNOT)) f.c -= rational::one();
            lin = true;
            break;
        case OP_BMUL: {
            if (args.size() != 2) return;
            node_id t;
            if (b.bv_numeral(args[0], value)) t = args[1];
            else if (b.bv_numeral(args[1], value)) t = args[0];
            else return;
            rational unused;
            if (b.bv_numeral(t, unused) ||
                (sum(t) && value != pow2(f.w) - rational::one())) return;
            add(f, t, value);
            lin = true;
            break;
        }
        case OP_EXTRACT: {
            if (b.a.get_decl(n)->get_parameter(1).get_int() != 0 || b.bv_numeral(args[0], value)) return;
            unsigned i;
            if (form_of.find(args[0].index, i)) {
                form const* g = &forms[i];
                unsigned j;
                if (!g->is_sum && g->leaf_like() && g->items[0].l.eff >= f.w &&
                    form_of.find(g->items[0].l.base.index, j) && forms[j].is_sum)
                    g = &forms[j];
                charge(g->items.size());
                f.c = g->c;
                for (auto const& it : g->items)
                    f.items.push_back({{it.l.base, std::min(it.l.eff, f.w)}, it.k});
                lin = g->is_sum;
                f.arith = g->arith;
            }
            else { charge(1); f.items.push_back({{args[0], f.w}, rational::one()}); }
            break;
        }
        case OP_CONCAT: case OP_ZERO_EXT: {
            node_id sub = args[0];
            if (b.is_bv(n, OP_CONCAT)) {
                if (args.size() != 2 || !b.bv_numeral(args[0], value) || !value.is_zero()) return;
                sub = args[1];
            }
            if (b.bv_numeral(sub, value)) return;
            unsigned i;
            charge(1);
            if (form_of.find(sub.index, i) && forms[i].leaf_like()) f.items.push_back(forms[i].items[0]);
            else f.items.push_back({{sub, width(sub)}, rational::one()});
            break;
        }
        default: return;
        }
        normalize(f);
        f.is_sum = lin && f.arith;
        form_of.insert(n.index, forms.size());
        forms.push_back(std::move(f));
    }
    node_id mk_leaf(leaf const& l, rational const& k, unsigned w) {
        auto n = replacement.find(l.base.index);
        if (l.eff < width(l.base)) {
            parameter ps[2] = {parameter(l.eff - 1), parameter(0u)};
            n = b.mk(b.bv.get_fid(), OP_EXTRACT, {n}, 2, ps);
        }
        if (l.eff < w) {
            auto zero = number(rational::zero(), w - l.eff);
            n = b.mk(b.bv.get_fid(), OP_CONCAT, {zero, n});
        }
        if (!k.is_one()) {
            auto coefficient = number(k, w);
            n = b.mk(b.bv.get_fid(), OP_BMUL, {coefficient, n});
        }
        return n;
    }
    node_id chain(vector<item> const& items, unsigned w) {
        if (legacy && items.size() > 1) {
            // One n-ary sum, as bv-canonical-sums: max-bv-sharing chooses its association.
            vector<node_id> leaves;
            for (auto const& it : items) {
                tick();
                leaves.push_back(mk_leaf(it.l, it.k, w));
            }
            return b.mk(b.bv.get_fid(), OP_BADD, leaves);
        }
        node_id n;
        for (auto const& it : items) {
            tick();
            auto next = mk_leaf(it.l, it.k, w);
            n = n == node_id{} ? next : b.mk(b.bv.get_fid(), OP_BADD, {n, next});
        }
        return n;
    }
    void split(form const& f, vector<item>& positive, vector<item>& negative) {
        rational modulus = pow2(f.w);
        for (auto const& it : f.items)
            if (form::negative(it.k, f.w)) negative.push_back({it.l, modulus - it.k});
            else positive.push_back(it);
    }
    node_id mk_sum(form const& f) {
        vector<item> positive, negative;
        split(f, positive, negative);
        node_id n = chain(positive, f.w);
        rational c = f.c;
        if (!negative.empty()) {
            auto tail = chain(negative, f.w);
            tail = b.mk(b.bv.get_fid(), OP_BNOT, {tail});
            n = n == node_id{} ? tail : b.mk(b.bv.get_fid(), OP_BADD, {n, tail});
            c = b.bv.norm(c + rational::one(), f.w);
        }
        if (n == node_id{}) return number(c, f.w);
        if (!c.is_zero()) {
            auto constant = number(c, f.w);
            n = b.mk(b.bv.get_fid(), OP_BADD, {n, constant});
        }
        return n;
    }
    node_id mk_eq(node_id x, node_id y) {
        form d;
        d.w = width(x);
        add(d, x, rational::one());
        add(d, y, rational::minus_one());
        normalize(d);
        vector<item> positive, negative;
        split(d, positive, negative);
        if (negative.size() > positive.size() ||
            (!negative.empty() && negative.size() == positive.size() && less(negative[0].l, positive[0].l))) {
            std::swap(positive, negative);
            d.c = b.bv.norm(-d.c, d.w);
        }
        if (positive.empty()) return b.boolean(d.c.is_zero());
        auto lhs = chain(positive, d.w);
        node_id rhs;
        if (negative.empty()) rhs = number(b.bv.norm(-d.c, d.w), d.w);
        else {
            rhs = chain(negative, d.w);
            if (!d.c.is_zero()) {
                auto constant = number(d.c, d.w);
                lhs = b.mk(b.bv.get_fid(), OP_BADD, {lhs, constant});
            }
        }
        return b.mk(b.m.get_basic_family_id(), OP_EQ, {lhs, rhs});
    }
    void build() {
        for (auto const& site : view.sites) { tick(); compute(site.node); }
        // Only forms needed outside other forms are materialized.
        node_set needed;
        vector<node_id> todo;
        for (unsigned i = 0; i < b.a.num_root_slots(); ++i)
            if (auto n = b.a.root(i); n != node_id{}) todo.push_back(n);
        while (!todo.empty()) {
            tick();
            auto n = todo.back(); todo.pop_back();
            if (needed.contains(n)) continue;
            needed.insert(n);
            if (sum(n)) {
                for (auto const& it : forms[form_of.find(n.index)].items) todo.push_back(it.l.base);
            }
            else if (b.is_basic(n, OP_EQ) && b.bv.is_bv_sort(b.a.get_sort(b.a.arg(n, 0))) &&
                     (sum(b.a.arg(n, 0)) || sum(b.a.arg(n, 1)))) {
                for (auto child : b.args_view(n)) {
                    form f; f.w = width(child); add(f, child, rational::one());
                    for (auto const& it : f.items) todo.push_back(it.l.base);
                }
            }
            else for (auto child : b.args_view(n)) todo.push_back(child);
        }
        for (auto const& site : view.sites) {
            tick();
            auto n = site.node;
            if (!needed.contains(n)) continue;
            node_id target;
            if (sum(n)) {
                target = mk_sum(forms[form_of.find(n.index)]);
                if (!b.equal(n, target)) ++stats.sums;
            }
            else if (b.is_basic(n, OP_EQ) && b.bv.is_bv_sort(b.a.get_sort(b.a.arg(n, 0))) &&
                     (sum(b.a.arg(n, 0)) || sum(b.a.arg(n, 1)))) {
                target = mk_eq(b.a.arg(n, 0), b.a.arg(n, 1));
                if (!b.equal(n, target)) ++stats.equalities;
            }
            else {
                auto args = b.copy_args(n);
                bool changed = false;
                for (auto& child : args) {
                    auto next = replacement.find(child.index);
                    changed |= next != child;
                    child = next;
                }
                target = changed ? b.mk_app(b.a.get_decl(n), args) : n;
            }
            replacement.insert(n.index, target);
        }
    }
};

// Analytic AND-gate estimate of a query DAG, after sea-mlir's linear-equation gate: each
// node is priced per bit of its effective width (the bits that are not constant), so the
// cost is linear in the number of nodes and independent of bit widths. Unlike a bit-blast
// it is an estimate: the constants are untuned per-bit adder/equality/xor prices.
struct gate_estimate {
    rewrite_builder& b;
    node_index_map<unsigned> widths;
    // Per-node prices are fixed within one estimate; switching roots revisits shared cones.
    // Dense by node index (UINT64_MAX: not priced yet), as are the reference counts below.
    node_vector<uint64_t> prices{UINT64_MAX};
    explicit gate_estimate(rewrite_builder& b): b(b) {}
    uint64_t price(node_id n) {
        auto& p = prices[n];
        if (p == UINT64_MAX) {
            auto g = gates(n);
            prices[n] = g;
            return g;
        }
        return p;
    }

    bool is_bv(node_id n) const { return b.bv.is_bv_sort(b.a.get_sort(n)); }
    unsigned width(node_id n) const { return b.bv.get_bv_size(b.a.get_sort(n)); }
    static unsigned bit_length(rational const& v) { return v.is_pos() ? v.get_num_bits() : 0; }
    static unsigned ceil_log2(unsigned k) { unsigned r = 0; while ((1ull << r) < k) ++r; return r; }
    bool bv_app(node_id n, decl_kind& k) const {
        if (b.a.get_kind(n) != AST_APP) return false;
        auto* d = b.a.get_decl(n);
        if (d->get_family_id() != b.bv.get_fid()) return false;
        k = d->get_decl_kind();
        return true;
    }
    // bvmul by a numeral: the other operand and the factor reduced modulo 2^w.
    bool mul_by_numeral(node_id n, node_id& x, rational& k) const {
        auto args = b.args_view(n);
        if (args.size() != 2) return false;
        node_id l = args[0], r = args[1];
        if (b.bv_numeral(l, k)) x = r;
        else if (b.bv_numeral(r, k)) x = l;
        else return false;
        k = mod2k(k, width(n));
        return true;
    }
    bool is_ite(node_id n) const {
        if (b.a.get_kind(n) != AST_APP) return false;
        auto* d = b.a.get_decl(n);
        return d->get_family_id() == b.m.get_basic_family_id() && d->get_decl_kind() == OP_ITE;
    }
    unsigned effective_one(node_id n) {
        unsigned w = width(n), e = w;
        rational v;
        if (b.bv_numeral(n, v)) return std::min(w, bit_length(v));
        auto args = b.args_view(n);
        decl_kind k;
        if (is_ite(n)) return std::max(effective(args[1]), effective(args[2]));
        if (!bv_app(n, k)) return w;
        node_id x;
        switch (k) {
        case OP_ZERO_EXT: e = effective(args[0]); break;
        case OP_CONCAT:
            if (args.size() >= 1 && b.bv_numeral(args[0], v)) e = w - width(args[0]) + bit_length(v);
            break;
        case OP_BADD: {
            unsigned m = 0;
            for (auto a : args) m = std::max(m, effective(a));
            e = std::min(w, m + ceil_log2(args.size()));
            break;
        }
        case OP_BMUL:
            if (mul_by_numeral(n, x, v)) e = std::min<uint64_t>(w, uint64_t(effective(x)) + bit_length(v));
            break;
        case OP_BAND:
            for (auto a : args) e = std::min(e, effective(a));
            break;
        case OP_BOR: case OP_BXOR:
            e = 0;
            for (auto a : args) e = std::max(e, effective(a));
            break;
        default: break;
        }
        return std::min(e, w);
    }
    // Effective width; iterative over the children it reads, since sum chains are deep.
    unsigned effective(node_id root) {
        if (!is_bv(root)) return 1;
        unsigned e;
        if (widths.find(root.index, e)) return e;
        vector<node_id> todo{root};
        while (!todo.empty()) {
            auto n = todo.back();
            if (widths.contains(n.index)) { todo.pop_back(); continue; }
            bool pending = false;
            decl_kind k;
            if (is_ite(n) || (bv_app(n, k) && (k == OP_ZERO_EXT || k == OP_BADD || k == OP_BMUL ||
                                                k == OP_BAND || k == OP_BOR || k == OP_BXOR)))
                for (auto a : b.args_view(n))
                    if (is_bv(a) && !widths.contains(a.index)) { todo.push_back(a); pending = true; }
            if (pending) continue;
            todo.pop_back();
            widths.insert(n.index, effective_one(n));
        }
        return widths.find(root.index);
    }
    unsigned significant(node_id n) {
        decl_kind k;
        if (bv_app(n, k) && k == OP_BSUB) {
            auto args = b.args_view(n);
            return std::min(width(n), std::max(effective(args[0]), effective(args[1])) + 1);
        }
        return effective(n);
    }
    uint64_t gates(node_id n) {
        if (b.a.get_kind(n) != AST_APP) return 0;
        auto args = b.args_view(n);
        uint64_t k = args.size();
        if (k == 0) return 0;
        uint64_t w = is_bv(n) ? width(n) : 1;
        auto* d = b.a.get_decl(n);
        rational v;
        node_id x;
        if (d->get_family_id() == b.m.get_basic_family_id()) {
            switch (d->get_decl_kind()) {
            case OP_EQ: {
                node_id l = args[0], r = args[1];
                if (!is_bv(l)) return 3;
                uint64_t wl = width(l);
                if (b.bv_numeral(l, v) || b.bv_numeral(r, v)) {
                    node_id t = b.bv_numeral(l, v) ? r : l;
                    return std::max<uint64_t>(1, std::min<uint64_t>(wl, significant(t)));
                }
                return 4 * std::max<uint64_t>(1, std::min<uint64_t>(wl, std::max(significant(l), significant(r))));
            }
            case OP_ITE: return 3 * w;
            case OP_AND: case OP_OR: return k - 1;
            case OP_NOT: return 0;
            default: return is_bv(n) ? w : 1;
            }
        }
        if (d->get_family_id() != b.bv.get_fid()) return is_bv(n) ? w : 1;
        switch (d->get_decl_kind()) {
        case OP_BADD: {
            bool numeral = false;
            for (auto a : args) numeral |= b.bv_numeral(a, v);
            if (k < 2) return 0;
            return (7 * (k - 1 - numeral) + (numeral ? 4 : 0)) * effective(n);
        }
        case OP_BSUB: return 10 * uint64_t(significant(n));
        case OP_BNEG: return 3 * w;
        case OP_BMUL:
            if (mul_by_numeral(n, x, v)) {
                if (v.is_zero()) return 0;
                uint64_t ones = 0, bits = v.get_num_bits();
                for (unsigned i = 0; i < bits; ++i) ones += v.get_bit(i);
                return (ones - 1) * 7 * (w - v.trailing_zeros());
            }
            return 7 * w * w / 2;
        case OP_EXTRACT: case OP_CONCAT: case OP_ZERO_EXT: case OP_SIGN_EXT: case OP_BNOT: return 0;
        case OP_BAND: case OP_BOR: return (k - 1) * w;
        case OP_BXOR: return 3 * (k - 1) * w;
        default: return w;
        }
    }
    // Sum of the estimates of the distinct nodes reachable from the roots.
    uint64_t total(vector<node_id> const& roots, std::function<void()> const& tick) {
        node_set seen;
        vector<node_id> todo(roots);
        uint64_t sum = 0;
        while (!todo.empty()) {
            auto n = todo.back();
            todo.pop_back();
            if (seen.contains(n)) continue;
            seen.insert(n);
            tick();
            sum += gates(n);
            for (auto a : b.args_view(n))
                if (!seen.contains(a)) todo.push_back(a);
        }
        return sum;
    }
};
}

void linear_bv::get_param_descrs(param_descrs& r) {
    arena_linear_params::collect_param_descrs(r);
}

linear_bv::result linear_bv::run(rewrite_builder& b, params_ref const& p,
        std::function<void()> const& step, unsigned_vector const& frozen, unsigned_vector const* order) {
    result out;
    arena_linear_params params(p);
    if (!params.enabled()) return out;
    out.completion = status::unchanged;
    transaction call(b.a);
    bool guarding = false;
    try {
        ast_ref_vector pins(b.m);
        query_view view(b, params.max_query_nodes(), pins, frozen);
        planner plan(b, view, out, params.max_form_entries());
        plan.legacy = params.legacy_shape();
        plan.order = order;
        plan.build();
        if (!out.sums && !out.equalities) return out;
        // Roots whose canonical version is published; the exact guard decides for all at once.
        node_set publish;
        if (!params.exact_guard()) {
            // As in sea-mlir's gate, each changed root is a switch between its current and its
            // canonical version. Reference counts over the shared DAG price a configuration, so
            // flipping a switch only visits the cones whose counts cross zero. Choices: greedy
            // from none (keep a root if it lowers the estimate), and best response from all
            // (passes to a fixpoint); the cheaper configuration wins.
            gate_estimate estimate(b);
            struct root_switch { node_id from, to; unsigned uses = 0; bool on = false; };
            vector<root_switch> switches;
            node_index_map<unsigned> switch_of;
            node_vector<unsigned> refs;
            int64_t total = 0;
            vector<node_id> work;
            auto inc = [&](node_id n0) {
                work.reset(); work.push_back(n0);
                while (!work.empty()) {
                    auto n = work.back(); work.pop_back();
                    if (refs[n]++) continue;
                    plan.tick();
                    total += int64_t(estimate.price(n));
                    for (auto a : b.args_view(n)) work.push_back(a);
                }
            };
            auto dec = [&](node_id n0) {
                work.reset(); work.push_back(n0);
                while (!work.empty()) {
                    auto n = work.back(); work.pop_back();
                    if (--refs[n]) continue;
                    total -= int64_t(estimate.price(n));
                    for (auto a : b.args_view(n)) work.push_back(a);
                }
            };
            for (unsigned slot = 0; slot < b.a.num_root_slots(); ++slot) {
                auto root = b.a.root(slot);
                if (root == node_id{}) continue;
                inc(root);
                auto target = plan.replacement.find(root.index);
                if (b.equal(root, target)) continue;
                unsigned i;
                if (!switch_of.find(root.index, i)) {
                    i = switches.size();
                    switch_of.insert(root.index, i);
                    switches.push_back({root, target});
                }
                ++switches[i].uses;
            }
            out.gates_before = uint64_t(total);
            auto set = [&](unsigned i, bool on) {
                auto& s = switches[i];
                if (s.on == on) return;
                s.on = on;
                for (unsigned k = 0; k < s.uses; ++k) {
                    inc(on ? s.to : s.from);
                    dec(on ? s.from : s.to);
                }
            };
            // Flips switch i only if that strictly lowers the total. The released side is
            // priced first, so the walk over the other side stops once it cannot pay off:
            // otherwise each trial would re-reference a root's whole cone, which is
            // quadratic when the cones of the roots form a chain.
            vector<node_id> trail;
            auto flip = [&](unsigned i) {
                auto& s = switches[i];
                node_id release = s.on ? s.to : s.from, acquire = s.on ? s.from : s.to;
                auto cost = total;
                for (unsigned k = 0; k < s.uses; ++k) dec(release);
                trail.reset();
                for (unsigned k = 0; k < s.uses && total < cost; ++k) {
                    work.reset(); work.push_back(acquire);
                    while (!work.empty() && total < cost) {
                        auto n = work.back(); work.pop_back();
                        trail.push_back(n);
                        if (refs[n]++) continue;
                        plan.tick();
                        total += int64_t(estimate.price(n));
                        for (auto a : b.args_view(n)) work.push_back(a);
                    }
                }
                if (total < cost) { s.on = !s.on; return; }
                // Undo: each trail entry is one increment, and a node's children were
                // incremented only when its count left zero.
                for (unsigned j = trail.size(); j-- > 0; )
                    if (!--refs[trail[j]]) total -= int64_t(estimate.price(trail[j]));
                for (unsigned k = 0; k < s.uses; ++k) inc(release);
            };
            // Best response from all-on, then greedy from none; the cheaper choice wins.
            for (unsigned i = 0; i < switches.size(); ++i) set(i, true);
            // The legacy shape decides for the goal as a whole, as bv-canonical-sums' guard.
            if (!plan.legacy) {
                for (unsigned pass = 0; pass < 8; ++pass) {
                    auto start = total;
                    for (unsigned i = 0; i < switches.size(); ++i) flip(i);
                    if (total == start) break;
                }
                // Even all-on can be a poor local optimum (sage_app1): compare greedy from none.
                auto global_total = total;
                svector<bool> global_choice;
                for (auto const& s : switches) global_choice.push_back(s.on);
                for (unsigned i = 0; i < switches.size(); ++i) set(i, false);
                for (unsigned i = 0; i < switches.size(); ++i) flip(i);
                if (global_total < total)
                    for (unsigned i = 0; i < switches.size(); ++i) set(i, global_choice[i]);
            }
            out.gates_after = uint64_t(total);
            if (plan.legacy && out.gates_after >= out.gates_before) { out.completion = status::rejected; return out; }
            for (auto const& s : switches) {
                if (s.on) { publish.insert(s.from); ++out.roots_kept; }
                else ++out.roots_gated;
            }
            if (!out.roots_kept) { out.completion = status::rejected; return out; }
        }
        else {
            // The guard materializes only in its private manager, never in the AST facade.
            guarding = true;
            ast_manager shadow;
            shadow.copy_families_plugins(b.m);
            shadow.update_fresh_id(b.m);
            struct child_limit {
                reslimit& parent; reslimit& child;
                child_limit(reslimit& p, reslimit& c): parent(p), child(c) { parent.push_child(&child); }
                ~child_limit() { child.reset_count(); parent.pop_child(&child); }
            } limits(b.m.limit(), shadow.limit());
            ast_translation translate(b.m, shadow, false);
            bv_util bv(shadow);
            expr_ref_vector held(shadow), before(shadow), after(shadow);
            node_index_map<expr*> terms, versions;
            uint64_t materialized = 0;
            uint64_t max_nodes = uint64_t(params.max_query_nodes()) +
                8 * uint64_t(params.max_form_entries());
            auto keep = [&](expr* e) {
                if (!shadow.inc()) throw default_exception(Z3_CANCELED_MSG);
                if (++materialized > max_nodes) throw cap{};
                held.push_back(e);
                return e;
            };
            auto term = [&](node_id root) {
                vector<node_id> todo{root};
                while (!todo.empty()) {
                    auto n = todo.back();
                    if (terms.contains(n.index)) { todo.pop_back(); continue; }
                    bool pending = false;
                    for (auto child : b.args_view(n))
                        if (!terms.contains(child.index)) { todo.push_back(child); pending = true; }
                    if (pending) continue;
                    ptr_buffer<expr> args;
                    for (auto child : b.args_view(n)) args.push_back(terms.find(child.index));
                    auto* decl = translate(b.a.get_decl(n));
                    terms.insert(n.index, keep(shadow.mk_app(decl, args.size(), args.data())));
                    todo.pop_back();
                }
                return terms.find(root.index);
            };
            for (unsigned root : frozen) {
                unsigned_vector todo;
                todo.push_back(root);
                while (!todo.empty()) {
                    unsigned v = todo.back();
                    if (versions.contains(v)) { todo.pop_back(); continue; }
                    auto record = b.a.proof_metadata(v);
                    if (record.tag == rewrite_arena::proof_record::kind::replacement) {
                        if (versions.contains(record.target_version)) {
                            versions.insert(v, versions.find(record.target_version)); todo.pop_back();
                        }
                        else todo.push_back(record.target_version);
                        continue;
                    }
                    bool pending = false;
                    for (unsigned i = 0; i < record.child_count; ++i) {
                        auto c = b.a.proof_child(v, i);
                        if (!versions.contains(c)) { todo.push_back(c); pending = true; }
                    }
                    if (pending) continue;
                    ptr_buffer<expr> args;
                    for (unsigned i = 0; i < record.child_count; ++i) args.push_back(versions.find(b.a.proof_child(v, i)));
                    auto* decl = translate(b.a.proof_decl(v));
                    versions.insert(v, keep(shadow.mk_app(decl, args.size(), args.data())));
                    todo.pop_back();
                }
                before.push_back(versions.find(root));
                after.push_back(versions.find(root));
            }
            for (unsigned slot = 0; slot < b.a.num_root_slots(); ++slot) {
                auto root = b.a.root(slot);
                if (root == node_id{}) continue;
                auto target = plan.replacement.find(root.index);
                // As bv-canonical-sums' guard, the legacy shape blasts only the roots the
                // rewrite changes; the other roots are the same on both sides.
                if (plan.legacy && b.equal(root, target)) continue;
                before.push_back(term(root));
                after.push_back(term(target));
            }
            obj_map<expr, expr*> leaves;
            auto fresh = [&](expr* e) {
                expr* result;
                if (!leaves.find(e, result)) {
                    result = keep(shadow.mk_fresh_const("arena.linear.cut", e->get_sort()));
                    leaves.insert(e, result);
                }
                return result;
            };
            for (auto const& site : view.sites) {
                node_id target;
                if (!plan.replacement.find(site.node.index, target)) continue;
                auto* old = term(site.node);
                if (!bv::cheap_circuit_operator(shadow, bv, old)) {
                    auto* key = fresh(old);
                    auto* next = term(target);
                    if (!leaves.contains(next)) leaves.insert(next, key);
                }
            }
            auto circuit = [&](expr_ref_vector const& roots) {
                expr_ref_vector outputs(shadow);
                obj_map<expr, expr*> cache;
                ptr_vector<expr> todo;
                for (expr* root : roots) {
                    todo.push_back(root);
                    while (!todo.empty()) {
                        if (!shadow.inc()) throw default_exception(Z3_CANCELED_MSG);
                        expr* e = todo.back();
                        if (cache.contains(e)) { todo.pop_back(); continue; }
                        bool pending = false;
                        for (expr* arg : *to_app(e))
                            if (!cache.contains(arg)) { todo.push_back(arg); pending = true; }
                        if (pending) continue;
                        todo.pop_back();
                        bool cheap = bv::cheap_circuit_operator(shadow, bv, e);
                        if (shadow.is_bool(e) || bv.is_bv(e)) {
                            uint64_t w = bv.is_bv(e) ? bv.get_bv_size(e) : 1;
                            out.bits = query_cost::add(out.bits,
                                cheap && bv.is_bv_mul(e) ? query_cost::mul(w, w) : w);
                            if (out.bits > params.size_guard_max_bits()) throw cap{};
                        }
                        if (cheap) {
                            ptr_buffer<expr> args;
                            for (expr* arg : *to_app(e)) args.push_back(cache[arg]);
                            cache.insert(e, keep(shadow.mk_app(to_app(e)->get_decl(), args.size(), args.data())));
                        }
                        else {
                            for (expr* arg : *to_app(e))
                                if (shadow.is_bool(arg) || bv.is_bv(arg)) outputs.push_back(cache[arg]);
                            cache.insert(e, fresh(e));
                        }
                    }
                    if (shadow.is_bool(root) || bv.is_bv(root)) outputs.push_back(cache[root]);
                }
                return outputs;
            };
            auto cb = circuit(before);
            auto ca = circuit(after);
            std::tie(out.gates_before, out.gates_after) = bv::shared_circuit_gates(shadow, cb, ca);
            if (out.gates_after >= out.gates_before) { out.completion = status::rejected; return out; }
            guarding = false;
        }
        // Publish only root replacements; shared interior sums remain immutable recipes.
        vector<std::pair<node_id, node_id>> edits;
        for (unsigned slot = 0; slot < b.a.num_root_slots(); ++slot) {
            auto root = b.a.root(slot);
            if (root == node_id{}) continue;
            auto target = plan.replacement.find(root.index);
            if (!b.equal(root, target) && (params.exact_guard() || publish.contains(root))) edits.push_back({root, target});
        }
        node_set changed;
        for (auto const& [root, target] : edits) {
            if (changed.contains(root)) continue;
            changed.insert(root);
            step();
            b.a.replace(root, target, symbol("arena.bv.linear"));
        }
        out.completion = status::accepted;
        call.committed = true;
    }
    catch (query_view::budget const&) { out.completion = status::over_cap; }
    catch (cap const&) { out.completion = status::over_cap; }
    catch (z3_exception const&) {
        if (!guarding || !b.m.limit().not_canceled()) throw;
        out.completion = status::guard_limit;
    }
    return out;
}
}
