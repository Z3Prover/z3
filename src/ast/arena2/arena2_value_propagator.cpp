/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena2/arena2_value_propagator.h"
#include "ast/arena2/rewrite_arena2.h"
#include "ast/arena2/arena2_builder.h"
#include "util/map.h"
#include <deque>
#include <unordered_map>
#include <vector>

namespace arena2 {

struct value_propagator::imp {
    using node_id = rewrite_arena::node_id;
    struct fact { node_id value; unsigned source; };
    struct signature {
        func_decl* decl;
        std::vector<unsigned> args;
        bool operator==(signature const&) const = default;
    };
    struct signature_hash {
        size_t operator()(signature const& s) const {
            size_t h = std::hash<func_decl*>()(s.decl);
            for (unsigned arg : s.args) h ^= arg + 0x9e3779b9u + (h << 6) + (h >> 2);
            return h;
        }
    };
    rewrite_arena& a;
    assertion_bridge& assertions;
    arena_rewriter& rewriter;
    statistics& stats;
    ast_manager& m;
    rewrite_arena_bridge bridge;
    rewrite_builder b;
    arena_params params;
    unsigned inputs, steps = 0, contradiction = assertion_bridge::none;
    node_set known, queued, dirty, patterns, values;
    std::deque<node_id> todo;
    u_map<unsigned_vector> watches;
    u_map<fact> facts;
    u_map<vector<node_id>> candidates;
    u_map<unsigned> indexed, classes;
    std::unordered_map<signature, unsigned, signature_hash> terms;

    imp(rewrite_arena& a, assertion_bridge& assertions, arena_rewriter& rewriter,
        params_ref const& p, statistics& stats):
        a(a), assertions(assertions), rewriter(rewriter), stats(stats), m(rewriter.m()),
        bridge(a), b(a, p), params(p), inputs(assertions.size()) {}

    bool ground_values(node_id n) {
        if (!a.num_args(n)) return false;
        for (unsigned i = 0; i < a.num_args(n); ++i)
            if (!is_value(a.arg(n, i))) return false;
        return true;
    }

    void step() {
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (steps == params.max_steps()) throw rewriter_exception(Z3_MAX_STEPS_MSG);
        ++steps;
    }

    void enqueue(node_id n) {
        n = a.find(n);
        if (a.query_uses(n) && !queued.contains(n)) {
            queued.insert(n);
            todo.push_back(n);
        }
    }

    void cone(node_id root) {
        vector<std::pair<node_id, bool>> pending;
        pending.push_back({root, false});
        while (!pending.empty()) {
            auto [n, ready] = pending.back();
            pending.pop_back();
            n = a.find(n);
            if (ready) { index(n); dirty.insert(n); enqueue(n); continue; }
            if (known.contains(n)) continue;
            if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            known.insert(n);
            pending.push_back({n, true});
            for (unsigned i = a.num_args(n); i-- > 0;)
                pending.push_back({a.arg(n, i), false});
        }
    }

    void users(node_id n) {
        auto pending = a.parents(n);
        while (!pending.empty()) {
            if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto parent = pending.back();
            pending.pop_back();
            if (a.is_replaced(parent) || !a.query_uses(parent) || dirty.contains(parent)) continue;
            dirty.insert(parent);
            ++stats.user_visits;
            enqueue(parent);
            for (auto grandparent : a.parents(parent)) pending.push_back(grandparent);
        }
    }

    void changed(rewrite_arena::checkpoint const& mark) {
        vector<node_id> changes;
        a.query_changes(mark, changes);
        for (auto n : changes) enqueue(n);
    }

    node_id clone(node_id n) {
        auto args = b.copy_args(n);
        return a.mk_app(a.get_decl(n), args.size(), args.data());
    }

    unsigned term(node_id n) {
        unsigned root = a.proof_version(n);
        unsigned_vector pending;
        pending.push_back(root);
        while (!pending.empty()) {
            unsigned id = pending.back();
            if (classes.contains(id)) { pending.pop_back(); continue; }
            if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto record = a.proof_metadata(id);
            if (record.tag == rewrite_arena::proof_record::kind::replacement) {
                unsigned value;
                if (!classes.find(record.target_version, value)) pending.push_back(record.target_version);
                else { classes.insert(id, value); pending.pop_back(); }
                continue;
            }
            signature key{a.proof_decl(id), {}};
            bool ready = true;
            for (unsigned i = 0; i < record.child_count; ++i) {
                unsigned child = a.proof_child(id, i);
                unsigned value;
                if (!classes.find(child, value)) { pending.push_back(child); ready = false; }
                else key.args.push_back(value);
            }
            if (!ready) continue;
            auto it = terms.try_emplace(std::move(key), static_cast<unsigned>(terms.size())).first;
            classes.insert(id, it->second);
            pending.pop_back();
        }
        return classes.find(root);
    }

    void index(node_id n) {
        unsigned key = term(n);
        unsigned previous;
        if (!indexed.find(n.index, previous) || previous != key) {
            candidates.insert_if_not_there(key, {}).push_back(n);
            indexed.insert(n.index, key);
        }
    }

    bool is_value(node_id n) {
        n = a.find(n);
        if (values.contains(n)) return true;
        auto* decl = a.get_decl(n);
        if (decl->get_family_id() == null_family_id) return false;
        if (decl->get_family_id() == m.get_basic_family_id() && a.num_args(n)) return false;
        // Classification is an AST boundary only for prospective fact endpoints,
        // including compound datatype, sequence and array values.
        if (!m.is_value(bridge.export_expr(n))) return false;
        vector<node_id> pending;
        pending.push_back(n);
        while (!pending.empty()) {
            auto v = a.find(pending.back());
            pending.pop_back();
            if (values.contains(v)) continue;
            if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            values.insert(v);
            for (auto arg : b.args_view(v)) pending.push_back(arg);
        }
        return true;
    }

    bool select(unsigned slot, node_id& variable, node_id& value) {
        auto const& assertion = assertions.at(assertions.current(slot));
        if (assertion.retained) return false;
        auto root = a.find(assertion.node);
        if (b.is_false(root)) { contradiction = slot; return false; }
        if (b.is_true(root)) return false;
        auto shared = [&](node_id n) {
            if (slot >= inputs || a.query_uses(n) > 1) return true;
            unsigned key = term(n);
            auto matches = candidates.find_iterator(key);
            if (matches != candidates.end())
                for (auto other : matches->m_value)
                    if (other != n && !a.is_replaced(other) && a.query_uses(other) && b.equal(n, other))
                        return true;
            return false;
        };
        if (b.is_basic(root, OP_EQ)) {
            auto x = a.arg(root, 0), y = a.arg(root, 1);
            if (is_value(y) && !is_value(x) && shared(x) &&
                (slot < inputs || patterns.contains(x))) { variable = x; value = y; return true; }
            if (is_value(x) && !is_value(y) && shared(y) &&
                (slot < inputs || patterns.contains(y))) { variable = y; value = x; return true; }
        }
        if (b.is_basic(root, OP_NOT) && shared(a.arg(root, 0)) && !is_value(a.arg(root, 0)) &&
            (slot < inputs || patterns.contains(a.arg(root, 0)))) {
            variable = a.arg(root, 0);
            value = b.boolean(false);
            return true;
        }
        if ((slot >= inputs && !patterns.contains(root)) || !shared(root) || is_value(root)) return false;
        variable = root;
        value = b.boolean(true);
        return true;
    }

    void watch(unsigned slot) {
        auto const& v = assertions.at(assertions.current(slot));
        auto n = a.find(v.node);
        watches.insert_if_not_there(n.index, {}).push_back(slot);
        cone(n);
    }

    void replace(node_id n, node_id result, unsigned source, symbol const& rule) {
        step();
        auto mark = a.mark();
        users(n);
        if (patterns.contains(n)) {
            // A fact key must follow changes to its arguments without itself
            // being consumed by the fact it justifies.
            result = clone(result);
            patterns.erase(n);
            patterns.insert(result);
        }
        if (source != assertion_bridge::none) a.replace_asserted(n, result, source);
        else a.replace(n, result, rule);
        auto it = watches.find_iterator(n.index);
        if (it != watches.end()) {
            auto slots = it->m_value;
            watches.erase(n.index);
            for (unsigned slot : slots)
                if (!assertions.at(assertions.current(slot)).retained)
                    watches.insert_if_not_there(a.find(result).index, {}).push_back(slot);
        }
        changed(mark);
        cone(result);
        enqueue(result);
    }

    void learn(unsigned slot) {
        node_id variable, value;
        if (!select(slot, variable, value)) return;
        unsigned key = term(variable);
        fact found;
        if (facts.find(key, found)) {
            if (slot < inputs && !patterns.contains(variable)) {
                replace(variable, found.value, found.source, symbol::null);
                ++stats.substitutions;
            }
            return;
        }
        auto mark = a.mark();
        assertions.refresh(slot);
        unsigned source = assertions.current(slot);
        if (slot < inputs) {
            node_id root = a.find(assertions.at(source).node);
            auto const& seed = assertions.read_version(source);
            node_id pattern = clone(variable);
            node_id template_root = pattern;
            if (root != variable) {
                auto args = b.copy_args(root);
                for (auto& arg : args) if (arg == variable) arg = pattern;
                template_root = a.mk_app(a.get_decl(root), args.size(), args.data());
            }
            assertions.retain(slot);
            unsigned template_slot = assertions.size();
            source = assertions.assert_node(template_root, seed.pr(), seed.dep());
            patterns.insert(pattern);
            watch(template_slot);
        }
        facts.insert(key, fact{value, source});
        auto matches = candidates.find_iterator(key);
        if (matches != candidates.end())
            for (auto match : matches->m_value) {
                if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                if (!a.is_replaced(match)) enqueue(match);
            }
        ++stats.facts;
        changed(mark);
        if (slot < inputs) {
            replace(variable, value, source, symbol::null);
            ++stats.substitutions;
        }
    }

    unsigned run() {
        rewriter.prepare_plugins();
        for (unsigned i = 0; i < inputs; ++i) watch(i);
        // arena2: when clone() returns the variable itself, replacing the variable consumes
        // its template, which then stops following argument changes. Facts on constants are
        // learned first; the other assertions are learned as the loop below visits their
        // normalized roots, once compound variables have their final arguments.
        for (unsigned i = 0; i < inputs; ++i) {
            node_id variable, value;
            if (select(i, variable, value) && !a.num_args(variable)) learn(i);
        }
        if (facts.empty())
            for (unsigned i = 0; i < inputs; ++i) learn(i);
        if (facts.empty()) return contradiction;
        while (!todo.empty() && contradiction == assertion_bridge::none) {
            if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto n = todo.front();
            todo.pop_front();
            queued.erase(n);
            dirty.erase(n);
            if (a.is_replaced(n) || !a.query_uses(n)) continue;
            ++stats.visits;
            index(n);
            auto it = watches.find_iterator(n.index);
            if (it != watches.end()) {
                auto slots = it->m_value;
                for (unsigned slot : slots) learn(slot);
            }
            if (a.is_replaced(n) || !a.query_uses(n)) continue;
            bool template_root = false;
            it = watches.find_iterator(n.index);
            if (it != watches.end())
                for (unsigned slot : it->m_value)
                    template_root |= slot >= inputs;
            // arena2: clone() hash-conses, so a pattern can be the very node that occurs in
            // other assertions (arena1 kept the pattern as an unshared copy). A pattern over
            // values can no longer follow argument changes, so its fact applies to it as well.
            if ((!patterns.contains(n) && !template_root) || ground_values(n)) {
                unsigned key = term(n);
                fact f;
                if (facts.find(key, f)) {
                    auto [value, source] = f;
                    if (a.find(value) != n) {
                        replace(n, value, source, symbol::null);
                        ++stats.substitutions;
                        continue;
                    }
                }
            }
            // Arithmetic equation normalization can hide the value-equality
            // shape needed by a later propagation event.
            if ((watches.contains(n.index) && b.is_basic(n, OP_EQ) &&
                 (!is_value(a.arg(n, 0)) || !is_value(a.arg(n, 1)))) || values.contains(n)) continue;
            auto mark = a.mark();
            node_id result;
            symbol rule;
            if (!rewriter.reduce_node(n, result, rule) || b.equal(n, result)) {
                a.rollback(mark);
                continue;
            }
            replace(n, result, assertion_bridge::none, rule);
            ++stats.rewrites;
        }
        rewriter.check_state();
        return contradiction;
    }
};

unsigned value_propagator::run(rewrite_arena& a, assertion_bridge& assertions,
                              arena_rewriter& rewriter, params_ref const& params, statistics& stats) {
    imp driver(a, assertions, rewriter, params, stats);
    return driver.run();
}

}
