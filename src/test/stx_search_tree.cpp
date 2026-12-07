/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    stx_search_tree.cpp

Abstract:

    Unit test for the domain-agnostic `stx::search_tree` engine
    (util/stx_search_tree.h), exercising propagation, branching search,
    conflict detection, satisfied-node detection, the transposition/unsat
    cache, and the depth-bound ("unknown") path with a small toy facet: a
    single integer counter that is incremented by 1 or 2 per branch, with an
    optional set of forbidden intermediate totals.

    This exercises the trail/iterator-based engine: there is one live node,
    mutated in place by `counter_facet::add()`, which registers a
    `value_trail<int>` undo object rather than being cloned; `step_split`
    materializes its first branch ("+1") immediately (mutating and pushing
    one trail scope) and returns a `split_iterator_i` that produces the
    second branch ("+2") on resumption.

Author:

    Nikolaj Bjorner (nbjorner) 2026

--*/
#include "util/stx_search_tree.h"
#include "util/util.h"
#include "util/trail.h"
#include <iostream>
#include <unordered_set>

namespace {

    using tree_t = stx::search_tree<unsigned>;

    struct counter_config {
        int                       m_target;
        std::unordered_set<int>   m_forbidden;
    };

    // Toy facet: a single non-negative integer counter, mutated in place.
    class counter_facet : public stx::facet_i {
        counter_config const* m_cfg;
        int                    m_total;
    public:
        counter_facet(trail_stack& trail, counter_config const* cfg, int total) :
            facet_i(trail), m_cfg(cfg), m_total(total) {}
        int total() const { return m_total; }

        // Mutate in place and register a trail undo for backtracking.
        void add(int delta) {
            m_trail.push(value_trail<int>(m_total));
            m_total += delta;
        }

        facet_i* clone(trail_stack& trail) const override { return alloc(counter_facet, trail, m_cfg, m_total); }
        bool is_satisfied() const override { return m_total == m_cfg->m_target; }
    };

    // Propagation: fail as soon as the total overshoots the target or lands
    // on a forbidden value; otherwise a no-op (satisfaction is handled by
    // counter_facet::is_satisfied(), consulted generically by the engine).
    class overshoot_propagation : public tree_t::propagation_plugin_i {
        stx::facet_id          m_id;
        counter_config const*  m_cfg;
    public:
        overshoot_propagation(stx::facet_id id, counter_config const* cfg) : m_id(id), m_cfg(cfg) {}
        char const* name() const override { return "overshoot"; }
        stx::simplify_result propagate(tree_t::node& n) override {
            auto& f = n.facet_as<counter_facet>(m_id);
            if (f.total() > m_cfg->m_target || m_cfg->m_forbidden.count(f.total())) {
                n.set_conflict(stx::br_plugin_base, nullptr);
                return stx::simplify_result::conflict;
            }
            if (f.total() == m_cfg->m_target)
                return stx::simplify_result::satisfied;
            return stx::simplify_result::noop;
        }
    };

    // Split: branch into "+1" and "+2" as two alternative edges at cost 0.
    // The first branch is materialized immediately by `split()`; the
    // second is produced lazily, on resumption, by `iterator::next()`.
    class step_split : public tree_t::split_plugin_i {
        stx::facet_id           m_id;
        counter_config const*   m_cfg;

        class iterator : public tree_t::split_iterator_i {
            tree_t::node&  m_n;
            stx::facet_id  m_id;
            bool           m_done = false;
        public:
            iterator(tree_t::node& n, stx::facet_id id) : m_n(n), m_id(id) {}
            bool next(tree_t::edge& out) override {
                if (m_done)
                    return false;
                m_done = true;
                auto& f = m_n.facet_as<counter_facet>(m_id);
                f.add(2);
                out = tree_t::edge("+2", nullptr, false, 0); // a counting step: consumes depth
                return true;
            }
        };

    public:
        step_split(stx::facet_id id, counter_config const* cfg) : m_id(id), m_cfg(cfg) {}
        char const* name() const override { return "step"; }
        scoped_ptr<tree_t::split_iterator_i> split(tree_t::node& n, unsigned cost, tree_t::edge& out, bool& has_more, bool& committed) override {
            has_more = false;
            committed = false;
            if (cost != 0)
                return nullptr;
            auto& f = n.facet_as<counter_facet>(m_id);
            if (f.total() >= m_cfg->m_target)
                return nullptr;
            f.add(1);
            out = tree_t::edge("+1", nullptr, false, 0);
            committed = true;
            return alloc(iterator, n, m_id);
        }
    };

    class conflict_split : public tree_t::split_plugin_i {
        stx::facet_id m_id;
        tree_t::dep_tracker m_dep;
        unsigned& m_calls;
    public:
        conflict_split(stx::facet_id id, tree_t::dep_tracker dep, unsigned& calls) :
            m_id(id), m_dep(dep), m_calls(calls) {}
        char const* name() const override { return "conflict"; }
        scoped_ptr<tree_t::split_iterator_i> split(tree_t::node& n, unsigned, tree_t::edge&, bool& has_more, bool& committed) override {
            ++m_calls;
            n.facet_as<counter_facet>(m_id).add(1);
            n.set_conflict(stx::br_plugin_base, m_dep);
            has_more = true;
            committed = false;
            return nullptr;
        }
    };

    // Build a fresh engine and root for the given configuration.
    tree_t::node* mk_root(tree_t& tree, stx::facet_id& id, counter_config const* cfg) {
        tree_t::node* root = tree.mk_root();
        id = tree.register_facet<counter_facet>(*root, cfg, 0);
        return root;
    }

    static void tst_cancellation_dispatch() {
        struct propagation : tree_t::propagation_plugin_i {
            reslimit& lim;
            unsigned& calls;
            bool cancel;
            propagation(reslimit& lim, unsigned& calls, bool cancel) : lim(lim), calls(calls), cancel(cancel) {}
            char const* name() const override { return "cancellation-propagation"; }
            stx::simplify_result propagate(tree_t::node&) override {
                ++calls;
                if (cancel) { cancel = false; lim.cancel(); }
                return stx::simplify_result::noop;
            }
        };
        struct cancellation_split : tree_t::split_plugin_i {
            reslimit& lim;
            unsigned& calls;
            bool cancel;
            cancellation_split(reslimit& lim, unsigned& calls, bool cancel) : lim(lim), calls(calls), cancel(cancel) {}
            char const* name() const override { return "cancellation-split"; }
            scoped_ptr<tree_t::split_iterator_i> split(tree_t::node&, unsigned, tree_t::edge&,
                                                      bool& has_more, bool& committed) override {
                ++calls;
                has_more = committed = false;
                if (cancel) { cancel = false; lim.cancel(); }
                return nullptr;
            }
        };
        for (unsigned phase : {0u, 1u, 2u}) {
            counter_config cfg{1, {}};
            trail_stack trail;
            reslimit limit;
            tree_t tree(trail, limit);
            stx::facet_id id;
            mk_root(tree, id, &cfg);
            unsigned first = 0, later = 0;
            if (phase == 0) {
                tree.add_propagation_plugin(alloc(propagation, limit, first, true));
                tree.add_propagation_plugin(alloc(propagation, limit, later, false));
            }
            else if (phase == 1) {
                tree.add_split_plugin(alloc(cancellation_split, limit, first, true));
                tree.add_split_plugin(alloc(cancellation_split, limit, later, false));
            }
            else {
                tree.add_completion_plugin(alloc(cancellation_split, limit, first, true));
                tree.add_completion_plugin(alloc(cancellation_split, limit, later, false));
            }
            ENSURE(tree.solve() == stx::search_result::unknown);
            ENSURE(first == 1 && later == 0 && !tree.sat_snapshot());
            ENSURE(trail.get_num_scopes() == 0);
            limit.reset_cancel();
            tree.add_split_plugin(alloc(step_split, id, &cfg));
            ENSURE(tree.solve() == stx::search_result::sat);
        }
    }

    static void tst_canceled_iterator_is_not_exhausted() {
        struct cancel_on_pop : trail {
            reslimit& lim;
            cancel_on_pop(reslimit& lim) : lim(lim) {}
            void undo() override { lim.cancel(); }
        };
        struct cancel_refutation : tree_t::propagation_plugin_i {
            trail_stack& tr;
            reslimit& lim;
            stx::facet_id id;
            bool pending = true;
            cancel_refutation(trail_stack& tr, reslimit& lim, stx::facet_id id) : tr(tr), lim(lim), id(id) {}
            char const* name() const override { return "cancel-refutation"; }
            stx::simplify_result propagate(tree_t::node& n) override {
                if (pending && n.facet_as<counter_facet>(id).total() == 1) {
                    pending = false;
                    tr.push(cancel_on_pop(lim));
                    n.set_conflict(stx::br_plugin_base, nullptr);
                    return stx::simplify_result::conflict;
                }
                return stx::simplify_result::noop;
            }
        };
        counter_config cfg{2, {1}};
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        stx::facet_id id;
        mk_root(tree, id, &cfg);
        tree.add_propagation_plugin(alloc(cancel_refutation, tr, lim, id));
        tree.add_propagation_plugin(alloc(overshoot_propagation, id, &cfg));
        tree.add_split_plugin(alloc(step_split, id, &cfg));
        ENSURE(tree.solve() == stx::search_result::unknown);
        ENSURE(tr.get_num_scopes() == 0 && !tree.sat_snapshot());
        lim.reset_cancel();
        ENSURE(tree.solve() == stx::search_result::sat);
    }

    // An iterator that stops early (gave_up()) leaves branches unexplored,
    // so the failure of the branches it did produce must not refute the
    // node: here the "+2" branch it never produces would reach the target.
    static void tst_gave_up_iterator_is_not_exhausted() {
        struct giveup_split : tree_t::split_plugin_i {
            struct iterator : tree_t::split_iterator_i {
                bool next(tree_t::edge&) override { return false; }
                bool gave_up() const override { return true; }
            };
            stx::facet_id id;
            explicit giveup_split(stx::facet_id id) : id(id) {}
            char const* name() const override { return "giveup"; }
            scoped_ptr<tree_t::split_iterator_i> split(tree_t::node& n, unsigned cost, tree_t::edge& out,
                                                      bool& has_more, bool& committed) override {
                has_more = committed = false;
                if (cost != 0)
                    return nullptr;
                n.facet_as<counter_facet>(id).add(1);
                out = tree_t::edge("+1", nullptr, false, 0);
                committed = true;
                return alloc(iterator);
            }
        };
        counter_config cfg{ 3, { 1 } };
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        stx::facet_id id;
        mk_root(tree, id, &cfg);
        tree.add_propagation_plugin(alloc(overshoot_propagation, id, &cfg));
        tree.add_split_plugin(alloc(giveup_split, id));
        tree.set_max_search_depth(10);
        ENSURE(tree.solve() == stx::search_result::unknown);
        ENSURE(tr.get_num_scopes() == 0 && !tree.sat_snapshot());
    }

    static void tst_sat() {
        counter_config cfg{ 5, { 3 } };
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        stx::facet_id id;
        mk_root(tree, id, &cfg);
        tree.add_propagation_plugin(alloc(overshoot_propagation, id, &cfg));
        tree.add_split_plugin(alloc(step_split, id, &cfg));
        tree.set_max_search_depth(10);
        stx::search_result r = tree.solve();
        ENSURE(r == stx::search_result::sat);
        ENSURE(tree.get_stats().m_num_sat == 1);
        ENSURE(tree.sat_snapshot() != nullptr);
        ENSURE(tree.sat_snapshot()->facet_as<counter_facet>(id).total() == 5);
        // solve() restores the live root to base level; the satisfying
        // assignment is available only through sat_snapshot().
        ENSURE(tree.root()->facet_as<counter_facet>(id).total() == 0);
    }

    static void tst_unsat() {
        // target itself is forbidden: every path to reach it conflicts, and
        // overshooting past it (target=3, step +2 from total=2) also
        // conflicts, so the whole tree is UNSAT.
        counter_config cfg{ 3, { 3 } };
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        stx::facet_id id;
        mk_root(tree, id, &cfg);
        tree.add_propagation_plugin(alloc(overshoot_propagation, id, &cfg));
        tree.add_split_plugin(alloc(step_split, id, &cfg));
        tree.set_max_search_depth(10);
        stx::search_result r = tree.solve();
        ENSURE(r == stx::search_result::unsat);
        ENSURE(tree.get_stats().m_num_unsat == 1);
        ENSURE(tree.root()->facet_as<counter_facet>(id).total() == 0);
    }

    static void tst_depth_cutoff() {
        // Unreachable within the depth bound (target requires >2 steps),
        // and not otherwise refutable, so the search reports depth_cutoff.
        counter_config cfg{ 100, {} };
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        stx::facet_id id;
        mk_root(tree, id, &cfg);
        tree.add_propagation_plugin(alloc(overshoot_propagation, id, &cfg));
        tree.add_split_plugin(alloc(step_split, id, &cfg));
        tree.set_max_search_depth(2);
        stx::search_result r = tree.solve();
        ENSURE(r == stx::search_result::depth_cutoff);
        ENSURE(tree.get_stats().m_num_unknown == 0);
        ENSURE(tree.get_stats().m_num_depth_cutoff == 1);
        ENSURE(tree.root()->facet_as<counter_facet>(id).total() == 0);
    }

    // An unsatisfied leaf with no applicable split cannot be resolved by
    // increasing the depth bound and is therefore a genuine unknown.
    static void tst_irreducible_leaf_unknown() {
        counter_config cfg{ 1, {} };
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        stx::facet_id id;
        mk_root(tree, id, &cfg);
        tree.add_propagation_plugin(alloc(overshoot_propagation, id, &cfg));
        tree.set_max_search_depth(2);
        stx::search_result r = tree.solve();
        ENSURE(r == stx::search_result::unknown);
        ENSURE(tree.get_stats().m_num_unknown == 1);
        ENSURE(tree.get_stats().m_num_depth_cutoff == 0);
    }

    static void tst_trivially_satisfied_root() {
        counter_config cfg{ 0, {} };
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        stx::facet_id id;
        mk_root(tree, id, &cfg);
        tree.add_propagation_plugin(alloc(overshoot_propagation, id, &cfg));
        tree.add_split_plugin(alloc(step_split, id, &cfg));
        tree.set_max_search_depth(5);
        stx::search_result r = tree.solve();
        ENSURE(r == stx::search_result::sat);
    }

    // A second solve() call should start from the restored base state and
    // find the same result.
    static void tst_resolve_after_sat_resumes_base_level() {
        counter_config cfg{ 5, { 3 } };
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        stx::facet_id id;
        mk_root(tree, id, &cfg);
        tree.add_propagation_plugin(alloc(overshoot_propagation, id, &cfg));
        tree.add_split_plugin(alloc(step_split, id, &cfg));
        tree.set_max_search_depth(10);

        ENSURE(tree.solve() == stx::search_result::sat);
        ENSURE(tree.root()->facet_as<counter_facet>(id).total() == 0);

        ENSURE(tree.solve() == stx::search_result::sat);
        ENSURE(tree.root()->facet_as<counter_facet>(id).total() == 0);
    }

    static void tst_split_conflict(bool completion, bool later_split) {
        counter_config cfg{ 1, {} };
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        stx::facet_id id;
        mk_root(tree, id, &cfg);
        unsigned calls = 0;
        auto dep = tree.dep_mgr().mk_leaf(17);
        if (completion)
            tree.add_completion_plugin(alloc(conflict_split, id, dep, calls));
        else
            tree.add_split_plugin(alloc(conflict_split, id, dep, calls));
        if (later_split && !completion)
            tree.add_split_plugin(alloc(step_split, id, &cfg));
        tree.add_completion_plugin(alloc(step_split, id, &cfg));

        for (unsigned attempt = 1; attempt <= 2; ++attempt) {
            ENSURE(tree.solve() == stx::search_result::unsat);
            ENSURE(calls == attempt);
            ENSURE(tree.get_stats().m_num_dfs_nodes == attempt);
            ENSURE(tree.get_stats().m_split_counts.find("step") == tree.get_stats().m_split_counts.end());
            ENSURE(tree.root()->conflict_dep() == dep);
            ENSURE(tree.root()->facet_as<counter_facet>(id).total() == 0);
            ENSURE(tr.get_num_scopes() == 0);
        }
    }

    class proof_recorder : public tree_t::proof_tracker_i {
        stx::facet_id m_id;
    public:
        unsigned depth = 0, branches = 0, conflicts = 0, resets = 0;
        int conflict_total = -1;
        explicit proof_recorder(stx::facet_id id) : m_id(id) {}
        void reset() override { depth = branches = conflicts = 0; conflict_total = -1; ++resets; }
        void begin(tree_t::node const&, char const* rule) override {
            ++depth;
            if (rule)
                ++branches;
        }
        void propagate(tree_t::node const& n, char const*) override {
            if (n.is_conflict()) {
                ++conflicts;
                conflict_total = n.facet_as<counter_facet>(m_id).total();
            }
        }
        void end(tree_t::node const&, stx::search_result) override {
            ENSURE(depth > 0);
            --depth;
        }
    };

    static void tst_proof_callbacks(bool split_conflict) {
        counter_config cfg{ 3, { 1, 2 } };
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        stx::facet_id id;
        mk_root(tree, id, &cfg);
        proof_recorder recorder(id);
        tree.set_proof_tracker(&recorder);
        unsigned calls = 0;
        if (split_conflict)
            tree.add_split_plugin(alloc(conflict_split, id, nullptr, calls));
        else {
            tree.add_propagation_plugin(alloc(overshoot_propagation, id, &cfg));
            tree.add_split_plugin(alloc(step_split, id, &cfg));
        }
        for (unsigned attempt = 0; attempt < 2; ++attempt) {
            ENSURE(tree.solve() == stx::search_result::unsat);
            ENSURE(recorder.depth == 0);
            ENSURE(recorder.conflicts == (split_conflict ? 1 : 2));
            ENSURE(recorder.branches == (split_conflict ? 0 : 2));
            ENSURE(recorder.conflict_total == (split_conflict ? 1 : 2));
            ENSURE(tree.root()->facet_as<counter_facet>(id).total() == 0);
            ENSURE(tr.get_num_scopes() == 0);
        }
        ENSURE(recorder.resets >= 2);
    }

} // namespace

void tst_stx_search_tree() {
    tst_cancellation_dispatch();
    tst_canceled_iterator_is_not_exhausted();
    tst_gave_up_iterator_is_not_exhausted();
    tst_sat();
    tst_unsat();
    tst_depth_cutoff();
    tst_irreducible_leaf_unknown();
    tst_trivially_satisfied_root();
    tst_resolve_after_sat_resumes_base_level();
    tst_split_conflict(false, false);
    tst_split_conflict(false, true);
    tst_split_conflict(true, true);
    tst_proof_callbacks(false);
    tst_proof_callbacks(true);
    std::cout << "stx_search_tree: all tests passed\n";
}
