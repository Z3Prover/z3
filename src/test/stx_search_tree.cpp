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
#include <cstring>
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
        // Nodes entered with a verdict left over from an earlier visit.
        // Not cleared by reset(): it spans solve() calls.
        unsigned stale = 0;
        int conflict_total = -1;
        explicit proof_recorder(stx::facet_id id) : m_id(id) {}
        void reset() override { depth = branches = conflicts = 0; conflict_total = -1; ++resets; }
        void begin(tree_t::node const& n, char const* rule) override {
            ++depth;
            if (rule)
                ++branches;
            if (n.status() != tree_t::node_status::unevaluated)
                ++stale;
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
        // The second solve() reenters the root after an unsat verdict; the
        // tracker must not see it (it would read the old conflict's deps).
        ENSURE(recorder.stale == 0);
    }

    // --- unsat cache vs. state outside the signature ---
    //
    // `atom_facet` contributes a set of atoms to the cache signature;
    // `hidden_facet` holds branch-local state `h` that does not, like the
    // arithmetic backend behind seq::solver_facet. The root branches on
    // h := 1 and h := 2, giving two children with the same signature {A}.

    enum toy_atom : unsigned { ATOM_BAD = 1, ATOM_A = 2, ATOM_DONE = 3, ATOM_M = 4, ATOM_N = 5, ATOM_T = 6 };

    class atom_constraint : public stx::constraint_i {
        unsigned            m_atom;
        tree_t::dep_tracker m_dep;
    public:
        atom_constraint(unsigned atom, tree_t::dep_tracker dep) : m_atom(atom), m_dep(dep) {}
        unsigned atom() const { return m_atom; }
        tree_t::dep_tracker dep() const { return m_dep; }
        uint64_t hash() const override { return m_atom; }
        bool equals(stx::constraint_i const& other) const override {
            return m_atom == static_cast<atom_constraint const&>(other).m_atom;
        }
        stx::constraint_i* clone() const override { return alloc(atom_constraint, m_atom, m_dep); }
        void* dep_handle() const override { return m_dep; }
    };

    class atom_facet : public stx::facet_i {
        scoped_ptr_vector<atom_constraint> m_pool;  // every atom ever added
        ptr_vector<atom_constraint>        m_atoms; // live atoms, trailed
        void add_untrailed(unsigned atom, tree_t::dep_tracker dep) {
            m_pool.push_back(alloc(atom_constraint, atom, dep));
            m_atoms.push_back(m_pool.back());
        }
    public:
        explicit atom_facet(trail_stack& trail) : facet_i(trail) {}
        atom_facet(trail_stack& trail, unsigned atom, tree_t::dep_tracker dep) : facet_i(trail) {
            add_untrailed(atom, dep);
        }
        atom_constraint const* find(unsigned atom) const {
            for (auto* c : m_atoms)
                if (c->atom() == atom)
                    return c;
            return nullptr;
        }
        bool has(unsigned atom) const { return find(atom) != nullptr; }
        void add(unsigned atom, tree_t::dep_tracker dep) {
            add_untrailed(atom, dep);
            m_trail.push(push_back_vector<ptr_vector<atom_constraint>>(m_atoms));
        }
        facet_i* clone(trail_stack& trail) const override {
            auto* f = alloc(atom_facet, trail);
            for (auto* c : m_atoms)
                f->add_untrailed(c->atom(), c->dep());
            return f;
        }
        bool is_satisfied() const override { return has(ATOM_DONE); }
        bool contributes_to_signature() const override { return true; }
        // Ascending atom order, so a cached core {BAD, A} watches BAD.
        void append_constraints(vector<stx::constraint_i const*>& out) const override {
            for (unsigned atom : { ATOM_BAD, ATOM_A, ATOM_DONE, ATOM_M, ATOM_N, ATOM_T })
                if (auto* c = find(atom))
                    out.push_back(c);
        }
    };

    // Consistent unless the probe is set while h == 1. entails() counts
    // positive answers, as seq::solver_facet::implies() does.
    class hidden_facet : public stx::facet_i {
        int              m_h = 0;
        bool             m_probe = false;
        mutable unsigned m_entailments = 0;
    public:
        explicit hidden_facet(trail_stack& trail) : facet_i(trail) {}
        int h() const { return m_h; }
        void set_h(int v) { m_trail.push(value_trail<int>(m_h)); m_h = v; }
        void set_probe() { m_trail.push(value_trail<bool>(m_probe)); m_probe = true; }
        bool entails(int v) const {
            if (m_h != v)
                return false;
            ++m_entailments;
            return true;
        }
        facet_i* clone(trail_stack& trail) const override {
            auto* f = alloc(hidden_facet, trail);
            f->m_h = m_h;
            f->m_probe = m_probe;
            f->m_entailments = m_entailments;
            return f;
        }
        bool is_satisfied() const override { return !(m_probe && m_h == 1); }
        unsigned num_hidden_entailments() const override { return m_entailments; }
    };

    // At the root only: branch h := 1, then h := 2.
    class choose_h_split : public tree_t::split_plugin_i {
        stx::facet_id m_hid;
        class iterator : public tree_t::split_iterator_i {
            tree_t::node&  m_n;
            stx::facet_id  m_hid;
            bool           m_done = false;
        public:
            iterator(tree_t::node& n, stx::facet_id hid) : m_n(n), m_hid(hid) {}
            bool next(tree_t::edge& out) override {
                if (m_done)
                    return false;
                m_done = true;
                m_n.facet_as<hidden_facet>(m_hid).set_h(2);
                out = tree_t::edge("h:=2", nullptr, false, 0);
                return true;
            }
        };
    public:
        explicit choose_h_split(stx::facet_id hid) : m_hid(hid) {}
        char const* name() const override { return "choose-h"; }
        scoped_ptr<tree_t::split_iterator_i> split(tree_t::node& n, unsigned cost, tree_t::edge& out, bool& has_more, bool& committed) override {
            has_more = committed = false;
            auto& hf = n.facet_as<hidden_facet>(m_hid);
            if (cost != 0 || hf.h() != 0)
                return nullptr;
            hf.set_h(1);
            out = tree_t::edge("h:=1", nullptr, false, 0);
            committed = true;
            return alloc(iterator, n, m_hid);
        }
    };

    // Refutes every node holding BAD, with BAD's dependency.
    class bad_propagation : public tree_t::propagation_plugin_i {
        stx::facet_id m_aid;
    public:
        explicit bad_propagation(stx::facet_id aid) : m_aid(aid) {}
        char const* name() const override { return "bad"; }
        stx::simplify_result propagate(tree_t::node& n) override {
            auto const* bad = n.facet_as<atom_facet>(m_aid).find(ATOM_BAD);
            if (!bad)
                return stx::simplify_result::noop;
            n.set_conflict(stx::br_plugin_base, bad->dep());
            return stx::simplify_result::conflict;
        }
    };

    // Given A: commits BAD if `visible`, or if h == 1 is entailed;
    // otherwise commits DONE if h == 2 is entailed.
    class commit_split : public tree_t::split_plugin_i {
        stx::facet_id          m_aid, m_hid;
        bool                   m_visible;
        tree_t::dep_tracker    m_bad_dep;
        tree_t::dep_manager_t& m_dm;
    public:
        commit_split(stx::facet_id aid, stx::facet_id hid, bool visible, tree_t::dep_tracker bad_dep, tree_t::dep_manager_t& dm) :
            m_aid(aid), m_hid(hid), m_visible(visible), m_bad_dep(bad_dep), m_dm(dm) {}
        char const* name() const override { return "commit"; }
        scoped_ptr<tree_t::split_iterator_i> split(tree_t::node& n, unsigned cost, tree_t::edge& out, bool& has_more, bool& committed) override {
            has_more = committed = false;
            auto& af = n.facet_as<atom_facet>(m_aid);
            auto const& hf = n.facet_as<hidden_facet>(m_hid);
            atom_constraint const* a = af.find(ATOM_A);
            if (cost != 0 || !a)
                return nullptr;
            if (m_visible || hf.entails(1)) {
                af.add(ATOM_BAD, m_dm.mk_join(a->dep(), m_bad_dep));
                out = tree_t::edge("bad", nullptr, false, 0);
            }
            else if (hf.entails(2)) {
                af.add(ATOM_DONE, a->dep());
                out = tree_t::edge("done", nullptr, false, 0);
            }
            else
                return nullptr;
            committed = true;
            return nullptr;
        }
    };

    // Given A: checks for a clash inside its own scope and refutes the
    // node there; otherwise commits DONE. Unless `visible`, it first sets
    // the probe, so the clash lives in hidden state that the scope pop
    // undoes.
    class probe_split : public tree_t::split_plugin_i {
        stx::facet_id m_aid, m_hid;
        bool          m_visible;
    public:
        probe_split(stx::facet_id aid, stx::facet_id hid, bool visible) : m_aid(aid), m_hid(hid), m_visible(visible) {}
        char const* name() const override { return "probe"; }
        scoped_ptr<tree_t::split_iterator_i> split(tree_t::node& n, unsigned cost, tree_t::edge& out, bool& has_more, bool& committed) override {
            has_more = committed = false;
            auto& af = n.facet_as<atom_facet>(m_aid);
            auto& hf = n.facet_as<hidden_facet>(m_hid);
            atom_constraint const* a = af.find(ATOM_A);
            if (cost != 0 || !a)
                return nullptr;
            if (!m_visible)
                hf.set_probe();
            if (m_visible || !hf.is_satisfied()) {
                n.set_conflict(stx::br_plugin_base, a->dep());
                return nullptr;
            }
            af.add(ATOM_DONE, a->dep());
            out = tree_t::edge("done", nullptr, false, 0);
            committed = true;
            return nullptr;
        }
    };

    // The h := 1 child is refuted, by a child's propagation conflict or by
    // a conflict raised inside its own split. If the refutation used only
    // A (`visible`), it is cached and prunes the h := 2 child. Otherwise it
    // used `h` and must not be cached: the h := 2 child is satisfiable.
    static void tst_cache_hidden_state(bool split_conflict, bool visible) {
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        tree_t::node* root = tree.mk_root();
        auto& dm = tree.dep_mgr();
        stx::facet_id aid = tree.register_facet<atom_facet>(*root, ATOM_A, dm.mk_leaf(1));
        stx::facet_id hid = tree.register_facet<hidden_facet>(*root);
        tree.add_split_plugin(alloc(choose_h_split, hid));
        if (split_conflict)
            tree.add_split_plugin(alloc(probe_split, aid, hid, visible));
        else {
            tree.add_propagation_plugin(alloc(bad_propagation, aid));
            tree.add_split_plugin(alloc(commit_split, aid, hid, visible, visible ? nullptr : dm.mk_leaf(2), dm));
        }
        tree.set_max_search_depth(10);
        ENSURE(tree.solve() == (visible ? stx::search_result::unsat : stx::search_result::sat));
        ENSURE(tree.get_stats().m_num_cache_hits == (visible ? 1u : 0u));
        ENSURE(tr.get_num_scopes() == 0);
    }

    // --- dependencies of unsat-cache hits ---
    //
    // A hit matches a cached core by content. Its conflict must depend on
    // the leaves of the hit node's own matching facts and on those of the
    // refutation the core was taken from.

    // While neither atom is present: branch atom1, then atom2.
    class choose_atoms_split : public tree_t::split_plugin_i {
        stx::facet_id       m_aid;
        unsigned            m_atom1, m_atom2;
        tree_t::dep_tracker m_dep1, m_dep2;
        class iterator : public tree_t::split_iterator_i {
            tree_t::node&       m_n;
            stx::facet_id       m_aid;
            unsigned            m_atom;
            tree_t::dep_tracker m_dep;
            bool                m_done = false;
        public:
            iterator(tree_t::node& n, stx::facet_id aid, unsigned atom, tree_t::dep_tracker dep) :
                m_n(n), m_aid(aid), m_atom(atom), m_dep(dep) {}
            bool next(tree_t::edge& out) override {
                if (m_done)
                    return false;
                m_done = true;
                m_n.facet_as<atom_facet>(m_aid).add(m_atom, m_dep);
                out = tree_t::edge("atom2", nullptr, false, 0);
                return true;
            }
        };
    public:
        choose_atoms_split(stx::facet_id aid, unsigned atom1, tree_t::dep_tracker dep1, unsigned atom2, tree_t::dep_tracker dep2) :
            m_aid(aid), m_atom1(atom1), m_atom2(atom2), m_dep1(dep1), m_dep2(dep2) {}
        char const* name() const override { return "choose-atoms"; }
        scoped_ptr<tree_t::split_iterator_i> split(tree_t::node& n, unsigned cost, tree_t::edge& out, bool& has_more, bool& committed) override {
            has_more = committed = false;
            auto& af = n.facet_as<atom_facet>(m_aid);
            if (cost != 0 || af.has(m_atom1) || af.has(m_atom2))
                return nullptr;
            af.add(m_atom1, m_dep1);
            out = tree_t::edge("atom1", nullptr, false, 0);
            committed = true;
            return alloc(iterator, n, m_aid, m_atom2, m_dep2);
        }
    };

    // Refutes A together with an outer leaf that no fact carries, like a
    // plugin querying a bound literal, but only once M is present. M
    // itself is not used.
    class late_clash_propagation : public tree_t::propagation_plugin_i {
        stx::facet_id          m_aid;
        tree_t::dep_tracker    m_outer;
        tree_t::dep_manager_t& m_dm;
    public:
        late_clash_propagation(stx::facet_id aid, tree_t::dep_tracker outer, tree_t::dep_manager_t& dm) :
            m_aid(aid), m_outer(outer), m_dm(dm) {}
        char const* name() const override { return "late-clash"; }
        stx::simplify_result propagate(tree_t::node& n) override {
            auto const& af = n.facet_as<atom_facet>(m_aid);
            auto const* a = af.find(ATOM_A);
            if (!a || !af.has(ATOM_M))
                return stx::simplify_result::noop;
            n.set_conflict(stx::br_plugin_base, m_dm.mk_join(a->dep(), m_outer));
            return stx::simplify_result::conflict;
        }
    };

    // The root branches A{1} | A{2}. Under A{1}, BAD is committed and
    // refuted, caching the core {A}, which prunes the A{2} child. The
    // root's conflict therefore rests on leaf 2 as well.
    static void tst_cache_hit_fact_dependency() {
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        tree_t::node* root = tree.mk_root();
        auto& dm = tree.dep_mgr();
        stx::facet_id aid = tree.register_facet<atom_facet>(*root);
        stx::facet_id hid = tree.register_facet<hidden_facet>(*root);
        tree.add_propagation_plugin(alloc(bad_propagation, aid));
        tree.add_split_plugin(alloc(choose_atoms_split, aid, ATOM_A, dm.mk_leaf(1), ATOM_A, dm.mk_leaf(2)));
        tree.add_split_plugin(alloc(commit_split, aid, hid, true, nullptr, dm));
        tree.set_max_search_depth(10);
        ENSURE(tree.solve() == stx::search_result::unsat);
        ENSURE(tree.get_stats().m_num_cache_hits == 1);
        ENSURE(dm.contains(root->conflict_dep(), 1u));
        ENSURE(dm.contains(root->conflict_dep(), 2u));
        ENSURE(tr.get_num_scopes() == 0);
    }

    // The root holds A{1} and branches N | M. The first round cuts N off
    // at the depth bound and refutes M by A and outer leaf 5, caching the
    // core {A}. The second round prunes the root itself, so its conflict
    // must carry leaf 5 from the stored refutation.
    static void tst_cache_hit_stored_dependency() {
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        tree_t::node* root = tree.mk_root();
        auto& dm = tree.dep_mgr();
        stx::facet_id aid = tree.register_facet<atom_facet>(*root, ATOM_A, dm.mk_leaf(1));
        tree.add_propagation_plugin(alloc(late_clash_propagation, aid, dm.mk_leaf(5), dm));
        tree.add_split_plugin(alloc(choose_atoms_split, aid, ATOM_N, dm.mk_leaf(6), ATOM_M, dm.mk_leaf(7)));
        tree.set_max_search_depth(10);
        ENSURE(tree.solve() == stx::search_result::unsat);
        ENSURE(tree.get_stats().m_num_cache_hits == 1);
        ENSURE(dm.contains(root->conflict_dep(), 1u));
        ENSURE(dm.contains(root->conflict_dep(), 5u));
        ENSURE(tr.get_num_scopes() == 0);
    }

    // --- conflicts on facts a node does not store ---
    //
    // A step may refute a node by a fact it derives and consumes itself,
    // so the node's stored constraints need not entail the conflict;
    // seq::eq_facet refutes a split-off element equation this way. Here
    // the value of `h` set by the incoming edge plays that fact: it is
    // part of the child's state before propagation, but not of its
    // signature. Such a step marks the node uncacheable.

    // Given A, refutes the node by A's dependency alone while h == 1, or,
    // if `any_h`, while h != 0. It reads h itself, without an entailment
    // query.
    class unstored_clash_propagation : public tree_t::propagation_plugin_i {
        stx::facet_id m_aid, m_hid;
        bool          m_any_h;
    public:
        unstored_clash_propagation(stx::facet_id aid, stx::facet_id hid, bool any_h) : m_aid(aid), m_hid(hid), m_any_h(any_h) {}
        char const* name() const override { return "unstored-clash"; }
        stx::simplify_result propagate(tree_t::node& n) override {
            auto const* a = n.facet_as<atom_facet>(m_aid).find(ATOM_A);
            int h = n.facet_as<hidden_facet>(m_hid).h();
            if (!a || (m_any_h ? h == 0 : h != 1))
                return stx::simplify_result::noop;
            n.mark_uncacheable();
            n.set_conflict(stx::br_plugin_base, a->dep());
            return stx::simplify_result::conflict;
        }
    };

    // Given A: refutes the node inside its own scope while h == 1, like
    // unstored_clash_propagation; commits DONE while h == 2.
    class unstored_clash_split : public tree_t::split_plugin_i {
        stx::facet_id m_aid, m_hid;
    public:
        unstored_clash_split(stx::facet_id aid, stx::facet_id hid) : m_aid(aid), m_hid(hid) {}
        char const* name() const override { return "unstored-clash"; }
        scoped_ptr<tree_t::split_iterator_i> split(tree_t::node& n, unsigned cost, tree_t::edge& out, bool& has_more, bool& committed) override {
            has_more = committed = false;
            auto& af = n.facet_as<atom_facet>(m_aid);
            atom_constraint const* a = af.find(ATOM_A);
            int h = n.facet_as<hidden_facet>(m_hid).h();
            if (cost != 0 || !a || h == 0)
                return nullptr;
            if (h == 1) {
                n.mark_uncacheable();
                n.set_conflict(stx::br_plugin_base, a->dep());
                return nullptr;
            }
            af.add(ATOM_DONE, a->dep());
            out = tree_t::edge("done", nullptr, false, 0);
            committed = true;
            return nullptr;
        }
    };

    static unsigned get_stat(tree_t const& tree, char const* key) {
        ::statistics st;
        tree.collect_statistics(st);
        unsigned value = 0;
        for (unsigned i = 0; i < st.size(); ++i)
            if (st.is_uint(i) && strcmp(st.get_key(i), key) == 0)
                value += st.get_uint_value(i);
        return value;
    }

    // The h := 1 child is refuted, by its propagation or inside its own
    // split, while its signature {A} is satisfiable: the h := 2 child,
    // with the same signature, must not be pruned.
    static void tst_cache_uncacheable_conflict(bool split_conflict) {
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        tree_t::node* root = tree.mk_root();
        auto& dm = tree.dep_mgr();
        stx::facet_id aid = tree.register_facet<atom_facet>(*root, ATOM_A, dm.mk_leaf(1));
        stx::facet_id hid = tree.register_facet<hidden_facet>(*root);
        if (!split_conflict)
            tree.add_propagation_plugin(alloc(unstored_clash_propagation, aid, hid, false));
        tree.add_split_plugin(alloc(choose_h_split, hid));
        tree.add_split_plugin(alloc(unstored_clash_split, aid, hid));
        tree.set_max_search_depth(10);
        ENSURE(tree.solve() == stx::search_result::sat);
        ENSURE(tree.get_stats().m_num_cache_hits == 0);
        ENSURE(tr.get_num_scopes() == 0);
    }

    // Both children of the h split are refuted that way. Neither is
    // cached, but the root is: its state before propagation is refuted,
    // and the mark does not make it impure.
    static void tst_cache_uncacheable_parent() {
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        tree_t::node* root = tree.mk_root();
        auto& dm = tree.dep_mgr();
        stx::facet_id aid = tree.register_facet<atom_facet>(*root, ATOM_A, dm.mk_leaf(1));
        stx::facet_id hid = tree.register_facet<hidden_facet>(*root);
        tree.add_propagation_plugin(alloc(unstored_clash_propagation, aid, hid, true));
        tree.add_split_plugin(alloc(choose_h_split, hid));
        tree.set_max_search_depth(10);
        ENSURE(tree.solve() == stx::search_result::unsat);
        ENSURE(tree.get_stats().m_num_cache_hits == 0);
        ENSURE(get_stat(tree, "seq-stx unsat-cache size") == 1);
        ENSURE(tr.get_num_scopes() == 0);
    }

    // --- cores of several facts ---
    //
    // A lookup matches each literal of a core by content, and scans the
    // whole bucket of an active fact, also past a core whose watch moves.

    struct atom_dep {
        unsigned            atom;
        tree_t::dep_tracker dep;
    };
    using atom_branch = vector<atom_dep>;

    // At a node holding none of the branches' atoms: branches over the
    // atom sets in order. The edges are progress edges, so the children
    // are searched below the first depth bound.
    class atom_branches_split : public tree_t::split_plugin_i {
        stx::facet_id       m_aid;
        vector<atom_branch> m_branches;
        static void add_branch(tree_t::node& n, stx::facet_id aid, atom_branch const& b, tree_t::edge& out) {
            auto& af = n.facet_as<atom_facet>(aid);
            for (auto const& ad : b)
                af.add(ad.atom, ad.dep);
            out = tree_t::edge("branch", nullptr, true, 0);
        }
        class iterator : public tree_t::split_iterator_i {
            tree_t::node&              m_n;
            stx::facet_id              m_aid;
            vector<atom_branch> const& m_branches;
            unsigned                   m_next = 1;
        public:
            iterator(tree_t::node& n, stx::facet_id aid, vector<atom_branch> const& branches) :
                m_n(n), m_aid(aid), m_branches(branches) {}
            bool next(tree_t::edge& out) override {
                if (m_next >= m_branches.size())
                    return false;
                add_branch(m_n, m_aid, m_branches[m_next++], out);
                return true;
            }
        };
    public:
        atom_branches_split(stx::facet_id aid, vector<atom_branch> const& branches) : m_aid(aid), m_branches(branches) {}
        char const* name() const override { return "atom-branches"; }
        scoped_ptr<tree_t::split_iterator_i> split(tree_t::node& n, unsigned cost, tree_t::edge& out, bool& has_more, bool& committed) override {
            has_more = committed = false;
            auto const& af = n.facet_as<atom_facet>(m_aid);
            if (cost != 0 || m_branches.empty())
                return nullptr;
            for (auto const& b : m_branches)
                for (auto const& ad : b)
                    if (af.has(ad.atom))
                        return nullptr;
            add_branch(n, m_aid, m_branches[0], out);
            committed = true;
            return alloc(iterator, n, m_aid, m_branches);
        }
    };

    // Refutes a node holding A, T and M (or else N) by the dependencies of
    // A and M (or N) alone: T only triggers the refutation.
    class triggered_clash_propagation : public tree_t::propagation_plugin_i {
        stx::facet_id          m_aid;
        tree_t::dep_manager_t& m_dm;
    public:
        triggered_clash_propagation(stx::facet_id aid, tree_t::dep_manager_t& dm) : m_aid(aid), m_dm(dm) {}
        char const* name() const override { return "triggered-clash"; }
        stx::simplify_result propagate(tree_t::node& n) override {
            auto const& af = n.facet_as<atom_facet>(m_aid);
            auto const* a = af.find(ATOM_A);
            if (!a || !af.has(ATOM_T))
                return stx::simplify_result::noop;
            for (unsigned atom : { ATOM_M, ATOM_N }) {
                if (auto const* x = af.find(atom)) {
                    n.set_conflict(stx::br_plugin_base, m_dm.mk_join(a->dep(), x->dep()));
                    return stx::simplify_result::conflict;
                }
            }
            return stx::simplify_result::noop;
        }
    };

    // The root holds A{1} and branches {M{6}, T} | {N{7}, T} | {N{8}}.
    // The first two children are refuted, caching the cores {A, M} and
    // {A, N}, which both watch A. Nothing refutes the third child but the
    // cache: there {A, M} moves its watch to M, and {A, N} hits.
    static void tst_cache_hit_multi_literal() {
        trail_stack tr;
        reslimit lim;
        tree_t tree(tr, lim);
        tree_t::node* root = tree.mk_root();
        auto& dm = tree.dep_mgr();
        stx::facet_id aid = tree.register_facet<atom_facet>(*root, ATOM_A, dm.mk_leaf(1));
        tree.add_propagation_plugin(alloc(triggered_clash_propagation, aid, dm));
        vector<atom_branch> branches;
        branches.push_back(atom_branch{ { ATOM_M, dm.mk_leaf(6) }, { ATOM_T, dm.mk_leaf(9) } });
        branches.push_back(atom_branch{ { ATOM_N, dm.mk_leaf(7) }, { ATOM_T, dm.mk_leaf(9) } });
        branches.push_back(atom_branch{ { ATOM_N, dm.mk_leaf(8) } });
        tree.add_split_plugin(alloc(atom_branches_split, aid, branches));
        tree.set_max_search_depth(10);
        ENSURE(tree.solve() == stx::search_result::unsat);
        ENSURE(tree.get_stats().m_num_cache_hits == 1);
        ENSURE(dm.contains(root->conflict_dep(), 8u));
        ENSURE(tr.get_num_scopes() == 0);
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
    tst_cache_hidden_state(false, true);
    tst_cache_hidden_state(false, false);
    tst_cache_hidden_state(true, true);
    tst_cache_hidden_state(true, false);
    tst_cache_hit_fact_dependency();
    tst_cache_hit_stored_dependency();
    tst_cache_uncacheable_conflict(false);
    tst_cache_uncacheable_conflict(true);
    tst_cache_uncacheable_parent();
    tst_cache_hit_multi_literal();
    std::cout << "stx_search_tree: all tests passed\n";
}
