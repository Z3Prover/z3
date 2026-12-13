/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/linear_bv.h"
#include "ast/ast_translation.h"
#include "ast/rewriter/bv_linear_form.h"
#include "ast/rewriter/bit_blaster/bv_shared_circuit.h"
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
    vector<form> forms;
    u_map<unsigned> form_of;
    u_map<node_id> replacement;

    planner(rewrite_builder& b, query_view const& v, linear_bv::result& s, unsigned max_entries):
        b(b), view(v), stats(s), max_entries(max_entries) {}
    void tick() { if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG); }
    unsigned width(node_id n) const { return b.bv.get_bv_size(b.a.get_sort(n)); }
    unsigned key(node_id n) const { return view.sites[view.positions.find(n.index)].canonical; }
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
        return b.mk_shared(b.bv.get_fid(), OP_BV_NUM, {}, 2, ps);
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
                (sum(t) && value != rational::power_of_two(f.w) - rational::one())) return;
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
            n = b.mk_shared(b.bv.get_fid(), OP_EXTRACT, {n}, 2, ps);
        }
        if (l.eff < w) {
            auto zero = number(rational::zero(), w - l.eff);
            n = b.mk_shared(b.bv.get_fid(), OP_CONCAT, {zero, n});
        }
        if (!k.is_one()) {
            auto coefficient = number(k, w);
            n = b.mk_shared(b.bv.get_fid(), OP_BMUL, {coefficient, n});
        }
        return n;
    }
    node_id chain(vector<item> const& items, unsigned w) {
        node_id n;
        for (auto const& it : items) {
            tick();
            auto next = mk_leaf(it.l, it.k, w);
            n = n == node_id{} ? next : b.mk_shared(b.bv.get_fid(), OP_BADD, {n, next});
        }
        return n;
    }
    void split(form const& f, vector<item>& positive, vector<item>& negative) {
        rational modulus = rational::power_of_two(f.w);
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
            tail = b.mk_shared(b.bv.get_fid(), OP_BNOT, {tail});
            n = n == node_id{} ? tail : b.mk_shared(b.bv.get_fid(), OP_BADD, {n, tail});
            c = b.bv.norm(c + rational::one(), f.w);
        }
        if (n == node_id{}) return number(c, f.w);
        if (!c.is_zero()) {
            auto constant = number(c, f.w);
            n = b.mk_shared(b.bv.get_fid(), OP_BADD, {n, constant});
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
                lhs = b.mk_shared(b.bv.get_fid(), OP_BADD, {lhs, constant});
            }
        }
        return b.mk_shared(b.m.get_basic_family_id(), OP_EQ, {lhs, rhs});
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
}

void linear_bv::get_param_descrs(param_descrs& r) {
    r.insert("arena_linear", CPK_BOOL, "canonicalize BV linear forms in the shared pipeline under a whole-query circuit guard", "false");
    r.insert("arena_linear_max_query_nodes", CPK_UINT, "maximum live/retained node entries for arena linear planning", "16384");
    r.insert("arena_linear_max_form_entries", CPK_UINT, "maximum cumulative linear-form entries before abandoning the plan", "65536");
    r.insert("arena_linear_size_guard_max_bits", CPK_UINT, "maximum combined word-bit cost of the before/after linear circuit guard", "1000000");
}

linear_bv::result linear_bv::run(rewrite_builder& b, params_ref const& p,
        std::function<void()> const& step, unsigned_vector const& frozen) {
    result out;
    if (!p.get_bool("arena_linear", false)) return out;
    out.completion = status::unchanged;
    transaction call(b.a);
    bool guarding = false;
    try {
        ast_ref_vector pins(b.m);
        query_view view(b, p.get_uint("arena_linear_max_query_nodes", 16384), pins, frozen);
        planner plan(b, view, out, p.get_uint("arena_linear_max_form_entries", 65536));
        plan.build();
        if (!out.sums && !out.equalities) return out;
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
        u_map<expr*> terms, versions;
        uint64_t materialized = 0;
        uint64_t max_nodes = uint64_t(p.get_uint("arena_linear_max_query_nodes", 16384)) +
            8 * uint64_t(p.get_uint("arena_linear_max_form_entries", 65536));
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
            before.push_back(term(root));
            after.push_back(term(plan.replacement.find(root.index)));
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
                        if (out.bits > p.get_uint("arena_linear_size_guard_max_bits", 1000000)) throw cap{};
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
        out.gates_before = bv::shared_circuit_gates(shadow, cb);
        out.gates_after = bv::shared_circuit_gates(shadow, ca);
        if (out.gates_after >= out.gates_before) { out.completion = status::rejected; return out; }
        guarding = false;
        // Publish only root replacements; shared interior sums remain immutable recipes.
        vector<std::pair<node_id, node_id>> edits;
        for (unsigned slot = 0; slot < b.a.num_root_slots(); ++slot) {
            auto root = b.a.root(slot);
            if (root == node_id{}) continue;
            auto target = plan.replacement.find(root.index);
            if (!b.equal(root, target)) edits.push_back({root, target});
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
