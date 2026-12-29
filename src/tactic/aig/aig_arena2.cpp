/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    aig_arena2.cpp

Abstract:

    And-inverter graph simplification on arena2 (see AIG_ARENA.md, section 8).

    Unlike aig_arena.cpp, which keeps its own node store and estimates gains from
    maximum fanout-free cones, this version represents the AIG as binary `and` and
    `not` terms inside an arena::rewrite_arena and measures every local rewrite:

    - a candidate (two-level rule, constant/projection or duplicate found through cut
      truth tables, re-association, or cut re-synthesis) is applied inside a trial
      (rewrite_arena::mark / rollback) with rewrite_arena::replace;
    - the parents of each replaced node are re-reduced with aig.cpp's two-level rules,
      which cascades replacements up the graph;
    - rewrite_arena::query_transitions then reports exactly which query nodes became
      live (born) or dead (died), so the cost is measured, not estimated;
    - the trial is committed only when the AND count and the node count do not grow
      and the measured cost strictly decreases; otherwise it is rolled back.
      Follow-up candidates at the nodes a trial creates may make a non-improving
      step pay off (the joint chains of arena2's query lookahead).

    Every replacement is an equivalence over the inputs, so it is valid for all
    assertions of the goal.

Notes:

    Registered as aig-arena2 (aig_arena_tactic.h); the QF_BV tactic uses it
    after bit-blasting when qfbv.aig_engine is 2.

--*/
#include "ast/arena/rewrite_arena.h"
#include "ast/arena/arena_builder.h"
#include "ast/ast_util.h"
#include "ast/for_each_expr.h"
#include "tactic/tactical.h"
#include "tactic/goal.h"
#include "util/statistics.h"
#include <algorithm>
#include <climits>
#include <cstdint>
#include <functional>
#include <unordered_map>
#include <vector>

#include "tactic/aig/aig_arena_tactic.h"

namespace {

    using arena::node_id;
    using arena::rewrite_arena;
    using arena::rewrite_builder;

    constexpr unsigned max_cut = 6;

    // ------------------------------------------------------------------ truth tables
    // Same 64-bit replicated tables as aig_arena.cpp.

    constexpr uint64_t var_mask[max_cut] = {
        0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull,
        0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull };

    inline uint64_t cofactor0(uint64_t t, unsigned v) {
        uint64_t lo = t & ~var_mask[v];
        return lo | (lo << (1u << v));
    }

    inline uint64_t cofactor1(uint64_t t, unsigned v) {
        uint64_t hi = t & var_mask[v];
        return hi | (hi >> (1u << v));
    }

    inline bool depends_on(uint64_t t, unsigned v) { return cofactor0(t, v) != cofactor1(t, v); }

    struct cube {
        uint8_t pos = 0, neg = 0;
    };

    // Minato-Morreale irredundant sum of products of the interval [L, U].
    uint64_t isop(uint64_t L, uint64_t U, unsigned nvars, std::vector<cube>& cover) {
        if (L == 0)
            return 0;
        if (U == ~0ull) {
            cover.push_back(cube());
            return ~0ull;
        }
        unsigned v = nvars;
        while (v > 0 && !depends_on(L, v - 1) && !depends_on(U, v - 1))
            --v;
        SASSERT(v > 0);
        --v;
        uint64_t L0 = cofactor0(L, v), L1 = cofactor1(L, v);
        uint64_t U0 = cofactor0(U, v), U1 = cofactor1(U, v);
        size_t s0 = cover.size();
        uint64_t R0 = isop(L0 & ~U1, U0, v, cover);
        for (size_t i = s0; i < cover.size(); ++i)
            cover[i].neg |= static_cast<uint8_t>(1u << v);
        size_t s1 = cover.size();
        uint64_t R1 = isop(L1 & ~U0, U1, v, cover);
        for (size_t i = s1; i < cover.size(); ++i)
            cover[i].pos |= static_cast<uint8_t>(1u << v);
        uint64_t Rs = isop((L0 & ~R0) | (L1 & ~R1), U0 & U1, v, cover);
        return (R0 & ~var_mask[v]) | (R1 & var_mask[v]) | Rs;
    }

    unsigned cover_literals(uint64_t tt, unsigned k) {
        std::vector<cube> cover;
        isop(tt, tt, k, cover);
        unsigned n = 0;
        for (cube const& c : cover)
            for (unsigned i = 0; i < k; ++i)
                n += ((c.pos >> i) & 1) + ((c.neg >> i) & 1);
        return n + static_cast<unsigned>(cover.size());
    }

    struct cut {
        unsigned size = 0;
        unsigned leaves[max_cut] = {};   // sorted node indices
        uint64_t tt = 0;
    };

    bool same_leaves(cut const& a, cut const& b) {
        if (a.size != b.size)
            return false;
        for (unsigned i = 0; i < a.size; ++i)
            if (a.leaves[i] != b.leaves[i])
                return false;
        return true;
    }

    bool subset(cut const& a, cut const& b) {
        unsigned j = 0;
        for (unsigned i = 0; i < a.size; ++i) {
            while (j < b.size && b.leaves[j] < a.leaves[i])
                ++j;
            if (j == b.size || b.leaves[j] != a.leaves[i])
                return false;
            ++j;
        }
        return true;
    }

    bool merge_leaves(cut const& a, cut const& b, unsigned K, cut& r) {
        unsigned i = 0, j = 0, k = 0;
        while (i < a.size || j < b.size) {
            unsigned x;
            if (j == b.size || (i < a.size && a.leaves[i] < b.leaves[j]))
                x = a.leaves[i++];
            else if (i == a.size || b.leaves[j] < a.leaves[i])
                x = b.leaves[j++];
            else {
                x = a.leaves[i];
                ++i;
                ++j;
            }
            if (k == K)
                return false;
            r.leaves[k++] = x;
        }
        r.size = k;
        return true;
    }

    uint64_t stretch(cut const& from, cut const& to) {
        if (from.size == to.size)
            return from.tt;
        unsigned pos[max_cut];
        unsigned j = 0;
        for (unsigned i = 0; i < from.size; ++i) {
            while (to.leaves[j] != from.leaves[i])
                ++j;
            pos[i] = j;
        }
        uint64_t r = 0;
        for (unsigned m = 0; m < 64; ++m) {
            unsigned src = 0;
            for (unsigned i = 0; i < from.size; ++i)
                if ((m >> pos[i]) & 1)
                    src |= 1u << i;
            if ((from.tt >> src) & 1)
                r |= 1ull << m;
        }
        return r;
    }

    void compact(cut& c) {
        unsigned keep[max_cut];
        unsigned k = 0;
        for (unsigned i = 0; i < c.size; ++i)
            if (depends_on(c.tt, i))
                keep[k++] = i;
        if (k == c.size)
            return;
        uint64_t r = 0;
        for (unsigned m = 0; m < 64; ++m) {
            unsigned src = 0;
            for (unsigned j = 0; j < k; ++j)
                if ((m >> j) & 1)
                    src |= 1u << keep[j];
            if ((c.tt >> src) & 1)
                r |= 1ull << m;
        }
        for (unsigned j = 0; j < k; ++j)
            c.leaves[j] = c.leaves[keep[j]];
        c.size = k;
        c.tt = r;
    }

    struct fkey {
        unsigned size = 0;
        unsigned leaves[max_cut] = {};
        uint64_t tt = 0;
        bool operator==(fkey const& o) const {
            if (size != o.size || tt != o.tt)
                return false;
            for (unsigned i = 0; i < size; ++i)
                if (leaves[i] != o.leaves[i])
                    return false;
            return true;
        }
    };

    struct fkey_hash {
        size_t operator()(fkey const& k) const {
            uint64_t h = k.tt * 0x9E3779B97F4A7C15ull + k.size;
            for (unsigned i = 0; i < k.size; ++i)
                h = (h ^ k.leaves[i]) * 0xBF58476D1CE4E5B9ull;
            return static_cast<size_t>(h ^ (h >> 31));
        }
    };

    // ------------------------------------------------------------------ configuration

    struct config {
        unsigned           m_passes = 2;
        unsigned           m_cut_size = 6;
        unsigned           m_rewrite_cut_size = 4;
        unsigned           m_cuts_per_node = 8;
        unsigned           m_max_candidates = 24;   // per node
        unsigned           m_depth = 2;             // length of a joint chain of steps
        unsigned           m_max_steps = 256;       // replacements per trial
        unsigned           m_max_trials = 200000;
        unsigned           m_shannon_max = 5;
        bool               m_pareto = true;         // neither ANDs nor nodes may grow
        bool               m_gate_encoding = true;
        unsigned long long m_max_memory = UINT64_MAX;
    };

    struct aig_stats {
        unsigned m_ands_before = 0, m_ands_after = 0;
        unsigned m_trials = 0, m_commits = 0, m_joint = 0, m_rejected = 0, m_over_budget = 0;
        unsigned m_const = 0, m_proj = 0, m_dup = 0, m_share = 0, m_resynth = 0;
        unsigned m_replacements = 0;
    };

    // Measured change of the query, as born minus died.
    struct cost {
        int64_t ands = 0, nodes = 0, edges = 0;
        bool operator<(cost const& o) const {
            if (ands != o.ands) return ands < o.ands;
            if (nodes != o.nodes) return nodes < o.nodes;
            return edges < o.edges;
        }
    };

    struct budget_exceeded {};

    // ------------------------------------------------------------------ arena AIG

    class aig_arena2 {
        // A literal over the arena: a representative node and a sign. Negation is a
        // `not` term in the arena; views strip it.
        struct lit {
            node_id node;
            bool    sign = false;
            bool operator==(lit const& o) const { return node == o.node && sign == o.sign; }
            lit operator~() const { return {node, !sign}; }
            uint64_t key() const { return 2ull * node.index + (sign ? 1 : 0); }
        };

        enum class kind : uint8_t { constant, projection, duplicate, share, isop_pos, isop_neg, xor_split, shannon };

        struct candidate {
            kind     k;
            unsigned cut_index = 0;
            unsigned var = 0;
            unsigned side = 0, swap = 0;
            lit      target;
            node_id  site;     // node to replace when not the node that produced the candidate
        };

        struct cut_entry {
            expr*            term = nullptr;   // validates the cached node
            std::vector<cut> cuts;
        };

        ast_manager&         m;
        config               m_cfg;
        aig_stats            m_stats;
        rewrite_arena        m_arena;
        rewrite_builder      b;
        func_decl_ref        m_and_decl, m_not_decl;
        node_id              m_true, m_false;
        obj_map<expr, lit>   m_expr2lit;
        unsigned_vector      m_slots;
        unsigned             m_trial_depth = 0;
        unsigned             m_steps = 0;
        u_map<cut_entry>     m_cuts;          // committed nodes, per pass
        u_map<cut_entry>     m_trial_cuts;    // nodes seen inside a trial
        std::unordered_map<fkey, lit, fkey_hash> m_fhash;

        class trial {
            aig_arena2&             g;
            rewrite_arena::checkpoint m_saved;
            bool                    m_committed = false;
        public:
            explicit trial(aig_arena2& g): g(g), m_saved(g.m_arena.mark()) { ++g.m_trial_depth; }
            ~trial() {
                if (!m_committed) {
                    g.m_arena.rollback(m_saved);
                    // rolled-back node ids may be reused by later terms
                    g.m_trial_cuts.reset();
                }
                if (--g.m_trial_depth == 0)
                    g.m_trial_cuts.reset();
            }
            rewrite_arena::checkpoint const& saved() const { return m_saved; }
            void commit() { m_committed = true; }
        };

        void checkpoint() {
            if (memory::get_allocation_size() > m_cfg.m_max_memory)
                throw tactic_exception(TACTIC_MAX_MEMORY_MSG);
            if (!m.inc())
                throw tactic_exception(m.limit().get_cancel_msg());
        }

        // ------------------------------------------------------------ literal views

        bool is_not_node(node_id n) const { return b.is_basic(n, OP_NOT); }
        bool is_and(node_id n) const { return b.is_basic(n, OP_AND) && m_arena.num_args(n) == 2; }

        lit view(node_id n) const {
            lit r{m_arena.find(n), false};
            while (is_not_node(r.node)) {
                r.node = m_arena.arg(r.node, 0);
                r.sign = !r.sign;
            }
            if (b.is_false(r.node)) {
                r.node = m_true;
                r.sign = !r.sign;
            }
            return r;
        }

        lit child(node_id n, unsigned i) const { return view(m_arena.arg(n, i)); }

        bool is_true(lit l) const { return l.node == m_true && !l.sign; }
        bool is_false(lit l) const { return l.node == m_true && l.sign; }
        static bool is_not_eq(lit a, lit b) { return a.node == b.node && a.sign != b.sign; }

        node_id to_node(lit l) {
            if (l.node == m_true)
                return l.sign ? m_false : m_true;
            if (!l.sign)
                return l.node;
            return b.mk_basic(OP_NOT, {l.node});
        }

        // The node of l if it exists, without building anything.
        bool find_node(lit l, node_id& r) const {
            if (l.node == m_true) {
                r = l.sign ? m_false : m_true;
                return true;
            }
            if (!l.sign) {
                r = l.node;
                return true;
            }
            r = m_arena.find_app(m_not_decl, {l.node});
            return r.valid();
        }

        // ------------------------------------------------------------ aig.cpp two-level rules

        // Port of aig_manager::imp::mk_node over arena literal views.
        bool reduce(lit& l, lit& r, lit& result) const {
        start:
            if (l.node == m_true) {
                result = l.sign ? lit{m_true, true} : r;
                return true;
            }
            if (r.node == m_true) {
                result = r.sign ? lit{m_true, true} : l;
                return true;
            }
            if (l.node == r.node) {
                result = l.sign == r.sign ? l : lit{m_true, true};
                return true;
            }
            if (is_and(l.node)) {
                lit a = child(l.node, 0), bb = child(l.node, 1);
                if (is_not_eq(a, r) || is_not_eq(bb, r)) {
                    result = l.sign ? r : lit{m_true, true};
                    return true;
                }
                if (a == r) {
                    if (l.sign) { l = ~bb; goto start; }
                    result = l;
                    return true;
                }
                if (bb == r) {
                    if (l.sign) { l = ~a; goto start; }
                    result = l;
                    return true;
                }
                if (is_and(r.node)) {
                    lit c = child(r.node, 0), d = child(r.node, 1);
                    bool cross = is_not_eq(a, c) || is_not_eq(a, d) || is_not_eq(bb, c) || is_not_eq(bb, d);
                    if (!l.sign && !r.sign) {
                        if (cross) { result = lit{m_true, true}; return true; }
                        if (a == c || bb == c) { r = d; goto start; }
                        if (bb == c || bb == d) { l = a; goto start; }
                        if (a == d || bb == d) { r = c; goto start; }
                        if (a == c || a == d) { l = bb; goto start; }
                    }
                    if (l.sign && !r.sign) {
                        if (cross) { result = r; return true; }
                        if (bb == c || bb == d) { l = ~a; goto start; }
                        if (a == c || a == d) { l = ~bb; goto start; }
                    }
                    if (!l.sign && r.sign) {
                        if (cross) { result = l; return true; }
                        if (c == a || c == bb) { r = ~d; goto start; }
                        if (d == a || d == bb) { r = ~c; goto start; }
                    }
                    if (l.sign && r.sign) {
                        // the arena's child order is not aig.cpp's, so test both pairings
                        if ((a == c && is_not_eq(bb, d)) || (a == d && is_not_eq(bb, c))) { result = ~a; return true; }
                        if ((bb == d && is_not_eq(a, c)) || (bb == c && is_not_eq(a, d))) { result = ~bb; return true; }
                    }
                }
            }
            if (is_and(r.node)) {
                lit a = child(r.node, 0), bb = child(r.node, 1);
                if (is_not_eq(l, a) || is_not_eq(l, bb)) {
                    result = r.sign ? l : lit{m_true, true};
                    return true;
                }
                if (a == l) {
                    if (r.sign) { r = ~bb; goto start; }
                    result = r;
                    return true;
                }
                if (bb == l) {
                    if (r.sign) { r = ~a; goto start; }
                    result = r;
                    return true;
                }
            }
            if (r.key() < l.key())
                std::swap(l, r);
            return false;
        }

        lit mk_and(lit l, lit r) {
            lit res;
            if (reduce(l, r, res))
                return res;
            node_id x = to_node(l), y = to_node(r);
            return {b.mk_basic(OP_AND, {x, y}), false};
        }

        bool lookup_and(lit l, lit r, lit& res) const {
            if (reduce(l, r, res))
                return true;
            node_id x, y;
            if (!find_node(l, x) || !find_node(r, y))
                return false;
            node_id n = m_arena.find_app(m_and_decl, {x, y});
            if (!n.valid())
                return false;
            res = view(n);
            return true;
        }

        lit mk_or(lit a, lit c) { return ~mk_and(~a, ~c); }

        lit mk_ite(lit c, lit t, lit e) {
            if (m_cfg.m_gate_encoding)
                return mk_and(~mk_and(c, ~t), ~mk_and(~c, ~e));
            return ~mk_and(~mk_and(c, t), ~mk_and(~c, e));
        }

        lit mk_iff(lit x, lit y) {
            if (m_cfg.m_gate_encoding)
                return mk_and(~mk_and(x, ~y), ~mk_and(~x, y));
            return ~mk_and(~mk_and(x, y), ~mk_and(~x, ~y));
        }

        lit mk_xor(lit x, lit y) { return mk_iff(~x, y); }

        lit mk_and_chain(std::vector<lit>& args) {
            if (args.empty())
                return {m_true, false};
            std::sort(args.begin(), args.end(), [](lit const& x, lit const& y) {
                if (x.node.index != y.node.index)
                    return x.node.index < y.node.index;
                return x.sign && !y.sign;
            });
            lit r = args[0];
            for (unsigned i = 1; i < args.size(); ++i)
                r = mk_and(r, args[i]);
            return r;
        }

        // Conjunction that combines pairs already present in the arena first.
        lit mk_and_tree(std::vector<lit> v) {
            if (v.empty())
                return {m_true, false};
            while (v.size() > 1) {
                bool found = false;
                for (unsigned i = 0; i < v.size() && !found; ++i)
                    for (unsigned j = i + 1; j < v.size() && !found; ++j) {
                        lit r;
                        if (lookup_and(v[i], v[j], r)) {
                            v[i] = r;
                            v.erase(v.begin() + j);
                            found = true;
                        }
                    }
                if (!found) {
                    lit y = v.back(); v.pop_back();
                    lit x = v.back(); v.pop_back();
                    v.push_back(mk_and(x, y));
                }
            }
            return v[0];
        }

        // ------------------------------------------------------------ synthesis

        lit mk_sop(uint64_t tt, unsigned k, lit const* leaves) {
            std::vector<cube> cover;
            isop(tt, tt, k, cover);
            std::vector<lit> terms;
            for (cube const& c : cover) {
                std::vector<lit> ls;
                for (unsigned i = 0; i < k; ++i) {
                    if (c.pos & (1u << i)) ls.push_back(leaves[i]);
                    if (c.neg & (1u << i)) ls.push_back(~leaves[i]);
                }
                terms.push_back(~mk_and_tree(ls));
            }
            return ~mk_and_tree(terms);
        }

        bool trivial(uint64_t tt, unsigned k, lit const* leaves, lit& r) const {
            if (tt == 0) { r = {m_true, true}; return true; }
            if (tt == ~0ull) { r = {m_true, false}; return true; }
            for (unsigned v = 0; v < k; ++v) {
                if (tt == var_mask[v]) { r = leaves[v]; return true; }
                if (tt == ~var_mask[v]) { r = ~leaves[v]; return true; }
            }
            return false;
        }

        // Inner functions: the cover of tt or of its complement with fewer literals.
        // The outer trial measures the result, so no inner trials are needed.
        lit mk_simple(uint64_t tt, unsigned k, lit const* leaves) {
            lit r;
            if (trivial(tt, k, leaves, r))
                return r;
            if (cover_literals(~tt, k) < cover_literals(tt, k))
                return ~mk_sop(~tt, k, leaves);
            return mk_sop(tt, k, leaves);
        }

        // ------------------------------------------------------------ cuts

        void leaf_lits(cut const& c, lit* leaves) const {
            for (unsigned i = 0; i < c.size; ++i)
                leaves[i] = {node_id{c.leaves[i]}, false};
        }

        bool live_cut(cut const& c) const {
            for (unsigned i = 0; i < c.size; ++i) {
                node_id x{c.leaves[i]};
                if (!m_arena.contains(x) || m_arena.find(x) != x)
                    return false;
            }
            return true;
        }

        void add_cut(std::vector<cut>& cuts, cut const& c) {
            for (cut const& d : cuts)
                if (d.size <= c.size && subset(d, c) && (d.size < c.size || same_leaves(d, c)))
                    return;
            cuts.erase(std::remove_if(cuts.begin() + 1, cuts.end(),
                                      [&](cut const& d) { return c.size < d.size && subset(c, d); }),
                       cuts.end());
            cuts.push_back(c);
        }

        u_map<cut_entry>& cache() { return m_trial_depth > 0 ? m_trial_cuts : m_cuts; }

        bool cached(node_id n) {
            cut_entry* e = nullptr;
            if (m_trial_depth > 0 && m_trial_cuts.find_core(n.index))
                e = &m_trial_cuts.find_core(n.index)->get_data().m_value;
            else if (m_cuts.find_core(n.index))
                e = &m_cuts.find_core(n.index)->get_data().m_value;
            if (!e || e->term != m_arena.get_expr(n))
                return false;
            for (cut const& c : e->cuts)
                if (!live_cut(c))
                    return false;
            return true;
        }

        std::vector<cut> const& cuts_of(node_id n) {
            if (m_trial_depth > 0 && m_trial_cuts.find_core(n.index))
                return m_trial_cuts.find_core(n.index)->get_data().m_value.cuts;
            return m_cuts.find_core(n.index)->get_data().m_value.cuts;
        }

        std::vector<cut> leaf_cuts(lit l) {
            std::vector<cut> r;
            cut c;
            if (l.node == m_true) {
                c.size = 0;
                c.tt = l.sign ? 0 : ~0ull;
            }
            else {
                c.size = 1;
                c.leaves[0] = l.node.index;
                c.tt = l.sign ? ~var_mask[0] : var_mask[0];
            }
            r.push_back(c);
            return r;
        }

        void compute_cuts(node_id n) {
            std::vector<cut> cuts;
            cut triv;
            triv.size = 1;
            triv.leaves[0] = n.index;
            triv.tt = var_mask[0];
            cuts.push_back(triv);
            lit f0 = child(n, 0), f1 = child(n, 1);
            std::vector<cut> c0 = is_and(f0.node) ? cuts_of(f0.node) : leaf_cuts({f0.node, false});
            std::vector<cut> c1 = is_and(f1.node) ? cuts_of(f1.node) : leaf_cuts({f1.node, false});
            for (cut const& x : c0)
                for (cut const& y : c1) {
                    cut r;
                    if (!merge_leaves(x, y, m_cfg.m_cut_size, r))
                        continue;
                    uint64_t t0 = stretch(x, r) ^ (f0.sign ? ~0ull : 0ull);
                    uint64_t t1 = stretch(y, r) ^ (f1.sign ? ~0ull : 0ull);
                    r.tt = t0 & t1;
                    compact(r);
                    add_cut(cuts, r);
                }
            std::stable_sort(cuts.begin() + 1, cuts.end(),
                             [](cut const& x, cut const& y) { return x.size < y.size; });
            if (cuts.size() > m_cfg.m_cuts_per_node + 1)
                cuts.resize(m_cfg.m_cuts_per_node + 1);
            cut_entry e;
            e.term = m_arena.get_expr(n);
            e.cuts = std::move(cuts);
            cache().insert(n.index, std::move(e));
        }

        std::vector<cut> const& get_cuts(node_id n) {
            svector<node_id> todo;
            todo.push_back(n);
            while (!todo.empty()) {
                checkpoint();
                node_id v = todo.back();
                if (cached(v)) {
                    todo.pop_back();
                    continue;
                }
                bool ready = true;
                for (unsigned i = 0; i < 2; ++i) {
                    node_id u = child(v, i).node;
                    if (is_and(u) && !cached(u)) {
                        todo.push_back(u);
                        ready = false;
                    }
                }
                if (ready) {
                    compute_cuts(v);
                    todo.pop_back();
                }
            }
            return cuts_of(n);
        }

        // ------------------------------------------------------------ replacement with cascade

        // The node u's arguments re-reduced with the two-level rules.
        node_id renormalize(node_id u) {
            if (is_not_node(u))
                return to_node(view(u));
            if (!is_and(u))
                return u;
            lit l = child(u, 0), r = child(u, 1), res;
            if (reduce(l, r, res))
                return to_node(res);
            return b.mk_basic(OP_AND, {to_node(l), to_node(r)});
        }

        void charge() {
            ++m_stats.m_replacements;
            if (++m_steps > m_cfg.m_max_steps)
                throw budget_exceeded();
        }

        /**
           Height replaces the occurs check. rewrite_arena::depth is the height of a node's
           stored term, fixed when the term is created. Every replacement here satisfies
           depth(to) <= depth(from), so the current argument of any node (the representative
           of its stored child) is never taller than that child and strictly shorter than the
           node: every edge of the current network descends in height. A path from `to` to
           `from` would then need depth(to) > depth(from), so the condition rules out a cycle
           without a traversal, and rejecting taller replacements keeps the invariant and
           never increases the network's depth. The two-level cascade satisfies it by
           construction: a re-reduced parent is built from its current arguments.
        */
        bool acyclic(node_id to, node_id from) const {
            return m_arena.depth(to) <= m_arena.depth(from);
        }

        void replace(node_id from, node_id to, symbol const& rule) {
            svector<std::pair<node_id, node_id>> todo;
            todo.push_back({from, to});
            symbol two_level("aig.two_level");
            bool first = true;
            while (!todo.empty()) {
                checkpoint();
                auto [x, y] = todo.back();
                todo.pop_back();
                if (!m_arena.contains(x) || m_arena.find(x) != x)
                    continue;
                y = m_arena.find(y);
                if (y == x || !acyclic(y, x))
                    continue;
                vector<node_id> users = m_arena.parents(x);
                m_arena.replace(x, y, first ? rule : two_level);
                first = false;
                charge();
                for (node_id u : users) {
                    u = m_arena.find(u);
                    if (!m_arena.query_uses(u))
                        continue;
                    node_id r = renormalize(u);
                    if (m_arena.find(r) != u)
                        todo.push_back({u, r});
                }
            }
        }

        cost measure(rewrite_arena::checkpoint const& since) const {
            vector<node_id> born, died;
            m_arena.query_transitions(since, born, died);
            cost c;
            auto add = [&](node_id n, int s) {
                expr* e = m_arena.get_expr(n);
                c.nodes += s;
                c.edges += s * static_cast<int64_t>(arena::num_children(e));
                if (m.is_and(e) && to_app(e)->get_num_args() == 2)
                    c.ands += s;
            };
            for (node_id n : born) add(n, 1);
            for (node_id n : died) add(n, -1);
            return c;
        }

        // The network may not grow: never more AND gates; with pareto never more nodes.
        bool improves(cost const& d) const {
            if (!(d < cost()) || d.ands > 0)
                return false;
            return !m_cfg.m_pareto || d.nodes <= 0;
        }

        // ------------------------------------------------------------ candidates

        bool live(node_id n) const {
            return m_arena.contains(n) && m_arena.find(n) == n && m_arena.query_uses(n) > 0 && is_and(n);
        }

        void candidates(node_id n, std::vector<candidate>& out, bool cheap_only) {
            out.clear();
            std::vector<cut> const cuts = get_cuts(n);
            for (unsigned i = 1; i < cuts.size(); ++i) {
                cut const& c = cuts[i];
                if (!live_cut(c))
                    continue;
                if (c.size == 0) {
                    out.push_back({kind::constant, i, 0, 0, 0, {m_true, (c.tt & 1) == 0}});
                    continue;
                }
                if (c.size == 1 && (c.tt == var_mask[0] || c.tt == ~var_mask[0])) {
                    out.push_back({kind::projection, i, 0, 0, 0, {node_id{c.leaves[0]}, c.tt != var_mask[0]}});
                    continue;
                }
                bool phase = (c.tt & 1) != 0;
                fkey k;
                k.size = c.size;
                std::copy(c.leaves, c.leaves + c.size, k.leaves);
                k.tt = phase ? ~c.tt : c.tt;
                auto it = m_fhash.find(k);
                if (it == m_fhash.end()) {
                    if (m_trial_depth == 0)
                        m_fhash.emplace(k, lit{n, phase});
                }
                else {
                    lit other = it->second;   // a literal with function k.tt
                    if (live(other.node) && other.node != n) {
                        // n == other xor s; replace the taller of the two by the other one
                        bool s = other.sign != phase;
                        if (m_arena.depth(other.node) <= m_arena.depth(n))
                            out.push_back({kind::duplicate, i, 0, 0, 0, {other.node, s}});
                        else
                            out.push_back({kind::duplicate, i, 0, 0, 0, {n, s}, other.node});
                    }
                }
            }
            for (unsigned side = 0; side < 2; ++side) {
                lit inner = child(n, side), c = child(n, 1 - side);
                if (inner.sign || !is_and(inner.node))
                    continue;
                for (unsigned swap = 0; swap < 2; ++swap) {
                    lit pair = child(inner.node, swap ? 0 : 1), pc;
                    if (lookup_and(pair, c, pc) && pc.node != n && pc.node != inner.node)
                        out.push_back({kind::share, 0, 0, side, swap, {}});
                }
            }
            if (cheap_only)
                return;
            for (unsigned i = 1; i < cuts.size() && out.size() < m_cfg.m_max_candidates; ++i) {
                cut const& c = cuts[i];
                if (c.size < 2 || c.size > m_cfg.m_rewrite_cut_size || !live_cut(c))
                    continue;
                out.push_back({kind::isop_pos, i});
                out.push_back({kind::isop_neg, i});
                for (unsigned v = 0; v < c.size; ++v) {
                    if (!depends_on(c.tt, v))
                        continue;
                    if (cofactor1(c.tt, v) == ~cofactor0(c.tt, v))
                        out.push_back({kind::xor_split, i, v});
                    else if (c.size <= m_cfg.m_shannon_max)
                        out.push_back({kind::shannon, i, v});
                }
            }
            if (out.size() > m_cfg.m_max_candidates)
                out.resize(m_cfg.m_max_candidates);
        }

        lit build(node_id n, candidate const& cand, std::vector<cut> const& cuts, symbol& rule) {
            switch (cand.k) {
            case kind::constant:   rule = symbol("aig.constant"); return cand.target;
            case kind::projection: rule = symbol("aig.projection"); return cand.target;
            case kind::duplicate:  rule = symbol("aig.duplicate"); return cand.target;
            case kind::share: {
                // (keep and pair) and c --> keep and (pair and c)
                rule = symbol("aig.share");
                lit inner = child(n, cand.side), c = child(n, 1 - cand.side);
                lit keep = child(inner.node, cand.swap ? 1 : 0);
                lit pair = child(inner.node, cand.swap ? 0 : 1);
                return mk_and(keep, mk_and(pair, c));
            }
            default:
                break;
            }
            cut const& c = cuts[cand.cut_index];
            lit leaves[max_cut];
            leaf_lits(c, leaves);
            switch (cand.k) {
            case kind::isop_pos:
                rule = symbol("aig.isop");
                return mk_sop(c.tt, c.size, leaves);
            case kind::isop_neg:
                rule = symbol("aig.isop_neg");
                return ~mk_sop(~c.tt, c.size, leaves);
            case kind::xor_split:
                rule = symbol("aig.xor");
                return mk_xor(leaves[cand.var], mk_simple(cofactor0(c.tt, cand.var), c.size, leaves));
            case kind::shannon: {
                rule = symbol("aig.shannon");
                lit t = mk_simple(cofactor1(c.tt, cand.var), c.size, leaves);
                lit e = mk_simple(cofactor0(c.tt, cand.var), c.size, leaves);
                return mk_ite(leaves[cand.var], t, e);
            }
            default:
                UNREACHABLE();
                return {m_true, false};
            }
        }

        // ------------------------------------------------------------ lookahead

        void follow_sites(rewrite_arena::checkpoint const& since, vector<node_id>& sites) {
            vector<node_id> born, died;
            m_arena.query_transitions(since, born, died);
            sites.reset();
            uint_set seen;
            auto add = [&](node_id x) {
                x = m_arena.find(x);
                if (live(x) && !seen.contains(x.index)) {
                    seen.insert(x.index);
                    sites.push_back(x);
                }
            };
            for (node_id x : born) {
                add(x);
                if (!m_arena.has_ge_parents(x, 65))
                    for (node_id u : m_arena.parents(x))
                        add(u);
            }
        }

        // Applies cand at n within a trial; returns true when committed. The cost is
        // measured from `base`, the start of the chain, so follow-up steps are judged jointly.
        bool try_candidate(node_id n, candidate const& cand, unsigned depth, rewrite_arena::checkpoint const* base) {
            if (m_stats.m_trials >= m_cfg.m_max_trials)
                return false;
            ++m_stats.m_trials;
            bool resynth = cand.k != kind::constant && cand.k != kind::projection &&
                           cand.k != kind::duplicate && cand.k != kind::share;
            std::vector<cut> const cuts = resynth ? get_cuts(n) : std::vector<cut>();
            node_id at = cand.site.valid() ? cand.site : n;
            trial t(*this);
            rewrite_arena::checkpoint const& origin = base ? *base : t.saved();
            if (depth == 1)
                m_steps = 0;   // the step budget covers one whole chain
            try {
                symbol rule;
                lit target = build(n, cand, cuts, rule);
                node_id tn = to_node(target);
                bool applicable = live(at) && m_arena.find(tn) != at && acyclic(tn, at);
                if (applicable)
                    replace(at, tn, rule);
                if (applicable && improves(measure(origin))) {
                    t.commit();
                    count(cand.k);
                    return true;
                }
                if (applicable && depth < m_cfg.m_depth) {
                    vector<node_id> sites;
                    follow_sites(t.saved(), sites);
                    std::vector<candidate> next;
                    for (node_id s : sites) {
                        candidates(s, next, true);
                        for (candidate const& c2 : next)
                            if (try_candidate(s, c2, depth + 1, &origin)) {
                                t.commit();
                                count(cand.k);
                                ++m_stats.m_joint;
                                return true;
                            }
                    }
                }
            }
            catch (budget_exceeded const&) {
                ++m_stats.m_over_budget;
                if (depth > 1)
                    throw;
            }
            if (depth == 1)
                ++m_stats.m_rejected;
            return false;
        }

        void count(kind k) {
            ++m_stats.m_commits;
            switch (k) {
            case kind::constant:   ++m_stats.m_const; break;
            case kind::projection: ++m_stats.m_proj; break;
            case kind::duplicate:  ++m_stats.m_dup; break;
            case kind::share:      ++m_stats.m_share; break;
            default:               ++m_stats.m_resynth; break;
            }
        }

        void topo_order(vector<node_id>& order) {
            order.reset();
            uint_set seen;
            svector<std::pair<node_id, bool>> todo;
            for (unsigned s : m_slots)
                todo.push_back({view(m_arena.root(s)).node, false});
            while (!todo.empty()) {
                auto [v, expanded] = todo.back();
                todo.pop_back();
                if (expanded) {
                    order.push_back(v);
                    continue;
                }
                if (!is_and(v) || seen.contains(v.index))
                    continue;
                seen.insert(v.index);
                todo.push_back({v, true});
                todo.push_back({child(v, 0).node, false});
                todo.push_back({child(v, 1).node, false});
            }
        }

        unsigned count_ands() {
            vector<node_id> order;
            topo_order(order);
            return order.size();
        }

        // ------------------------------------------------------------ export

        // Rebuilds an n-ary, readable formula: and/or flattening of single-use gates and
        // ite/iff detection, as aig2expr does.
        expr_ref tidy(expr* root) {
            obj_map<expr, unsigned> uses;
            ptr_vector<expr> todo;
            ast_mark visited;
            todo.push_back(root);
            while (!todo.empty()) {
                expr* e = todo.back();
                todo.pop_back();
                if (!m.is_and(e) && !m.is_not(e))
                    continue;
                for (expr* arg : *to_app(e)) {
                    uses.insert_if_not_there(arg, 0)++;
                    if (!visited.is_marked(arg)) {
                        visited.mark(arg, true);
                        todo.push_back(arg);
                    }
                }
            }
            auto single = [&](expr* e) { unsigned n = 0; return !uses.find(e, n) || n <= 1; };
            auto neg = [&](expr* e) { return mk_not(m, e); };

            // ite(c, t, e) as and(not(and(x, lo)), not(and(not x, ro))) = ite(x, not lo, not ro)
            auto ite_parts = [&](expr* e, expr*& c, expr*& t, expr*& el) {
                expr *l, *r, *l1, *l2, *r1, *r2;
                if (!m.is_and(e) || to_app(e)->get_num_args() != 2)
                    return false;
                l = to_app(e)->get_arg(0);
                r = to_app(e)->get_arg(1);
                if (!m.is_not(l, l) || !m.is_not(r, r) || !m.is_and(l) || !m.is_and(r) ||
                    to_app(l)->get_num_args() != 2 || to_app(r)->get_num_args() != 2)
                    return false;
                l1 = to_app(l)->get_arg(0); l2 = to_app(l)->get_arg(1);
                r1 = to_app(r)->get_arg(0); r2 = to_app(r)->get_arg(1);
                auto compl_ = [&](expr* x, expr* y) {
                    expr* z;
                    return (m.is_not(x, z) && z == y) || (m.is_not(y, z) && z == x);
                };
                expr *x = nullptr, *lo = nullptr, *ro = nullptr;
                if (compl_(l1, r1)) { x = l1; lo = l2; ro = r2; }
                else if (compl_(l1, r2)) { x = l1; lo = l2; ro = r1; }
                else if (compl_(l2, r1)) { x = l2; lo = l1; ro = r2; }
                else if (compl_(l2, r2)) { x = l2; lo = l1; ro = r1; }
                else return false;
                expr* z;
                if (m.is_not(x, z)) { c = z; t = ro; el = lo; }
                else { c = x; t = lo; el = ro; }
                return true;   // ite(c, not t, not el)
            };

            obj_map<expr, expr*> done;
            expr_ref_vector pins(m);
            auto result_of = [&](expr* e) -> expr* {
                expr* r = nullptr;
                return done.find(e, r) ? r : e;
            };
            svector<std::pair<expr*, bool>> stack;
            stack.push_back({root, false});
            while (!stack.empty()) {
                checkpoint();
                auto [e, expanded] = stack.back();
                stack.pop_back();
                if (done.contains(e) || (!m.is_and(e) && !m.is_not(e)))
                    continue;
                if (!expanded) {
                    stack.push_back({e, true});
                    // post order: every and/not descendant, including ite operands, is done first
                    for (expr* arg : *to_app(e))
                        if (m.is_and(arg) || m.is_not(arg))
                            stack.push_back({arg, false});
                    continue;
                }
                expr_ref r(m);
                expr *c, *t, *el;
                if (ite_parts(e, c, t, el)) {
                    expr_ref tc(result_of(c), m), tt(neg(result_of(t)), m), te(neg(result_of(el)), m);
                    expr* inner;
                    if ((m.is_not(tt, inner) && inner == te) || (m.is_not(te, inner) && inner == tt))
                        r = m.mk_eq(tc, tt);
                    else
                        r = m.mk_ite(tc, tt, te);
                }
                else if (m.is_and(e)) {
                    ptr_vector<expr> conj;
                    for (expr* arg : *to_app(e)) {
                        expr* ta = result_of(arg);
                        if (m.is_and(arg) && single(arg) && m.is_and(ta))
                            conj.append(to_app(ta)->get_num_args(), to_app(ta)->get_args());
                        else
                            conj.push_back(ta);
                    }
                    r = ::mk_and(m, conj.size(), conj.data());
                }
                else {
                    expr* arg = to_app(e)->get_arg(0);
                    expr* ta = result_of(arg);
                    if (m.is_and(ta) && single(arg)) {
                        ptr_vector<expr> disj;
                        for (expr* x : *to_app(ta))
                            disj.push_back(neg(x));
                        r = m.mk_or(disj.size(), disj.data());
                    }
                    else
                        r = neg(ta);
                }
                pins.push_back(r);
                done.insert(e, r);
            }
            return expr_ref(result_of(root), m);
        }

    public:
        aig_arena2(ast_manager& m, config const& cfg):
            m(m), m_cfg(cfg), m_arena(m), b(m_arena), m_and_decl(m), m_not_decl(m) {
            m_cfg.m_cut_size = std::min(std::max(m_cfg.m_cut_size, 2u), max_cut);
            m_cfg.m_rewrite_cut_size = std::min(m_cfg.m_rewrite_cut_size, m_cfg.m_cut_size);
            m_cfg.m_depth = std::max(m_cfg.m_depth, 1u);
            sort* bools[2] = {m.mk_bool_sort(), m.mk_bool_sort()};
            m_and_decl = m.mk_func_decl(m.get_basic_family_id(), OP_AND, 0, nullptr, 2, bools);
            m_not_decl = m.mk_func_decl(m.get_basic_family_id(), OP_NOT, 0, nullptr, 1, bools);
            m_true = m_arena.import_expr(m.mk_true());
            m_false = m_arena.import_expr(m.mk_false());
        }

        aig_stats const& stats() const { return m_stats; }

        static bool is_gate(ast_manager& m, expr* e) {
            if (!is_app(e) || to_app(e)->get_family_id() != m.get_basic_family_id())
                return false;
            app* a = to_app(e);
            switch (a->get_decl_kind()) {
            case OP_TRUE: case OP_FALSE: case OP_NOT: case OP_AND: case OP_OR:
            case OP_XOR: case OP_IMPLIES:
                return true;
            case OP_ITE:
                return m.is_bool(e);
            case OP_EQ:
                return m.is_bool(a->get_arg(0));
            default:
                return false;
            }
        }

        // Port of aig.cpp's expr2aig, building directly in the arena. Imports are
        // permanent, so the undo journal is suspended.
        unsigned add_root(expr* root) {
            m_arena.suspend_undo(true);
            ptr_vector<expr> todo;
            todo.push_back(root);
            while (!todo.empty()) {
                checkpoint();
                expr* e = todo.back();
                if (m_expr2lit.contains(e)) {
                    todo.pop_back();
                    continue;
                }
                if (!is_gate(m, e)) {
                    m_expr2lit.insert(e, view(m_arena.import_expr(e)));
                    todo.pop_back();
                    continue;
                }
                app* a = to_app(e);
                bool ready = true;
                for (expr* arg : *a)
                    if (!m_expr2lit.contains(arg)) {
                        todo.push_back(arg);
                        ready = false;
                    }
                if (!ready)
                    continue;
                todo.pop_back();
                std::vector<lit> args;
                for (expr* arg : *a)
                    args.push_back(m_expr2lit[arg]);
                lit r{m_true, false};
                switch (a->get_decl_kind()) {
                case OP_TRUE:  r = {m_true, false}; break;
                case OP_FALSE: r = {m_true, true}; break;
                case OP_NOT:   r = ~args[0]; break;
                case OP_AND:   r = mk_and_chain(args); break;
                case OP_OR:
                    for (lit& x : args) x = ~x;
                    r = ~mk_and_chain(args);
                    break;
                case OP_XOR:
                    r = {m_true, true};
                    for (lit x : args) r = is_false(r) ? x : mk_xor(r, x);
                    break;
                case OP_IMPLIES: r = mk_or(~args[0], args[1]); break;
                case OP_ITE:     r = mk_ite(args[0], args[1], args[2]); break;
                case OP_EQ:
                    if (args.size() != 2)
                        throw default_exception("aig conversion assumes expressions have been simplified");
                    r = mk_iff(args[0], args[1]);
                    break;
                default:
                    UNREACHABLE();
                }
                m_expr2lit.insert(e, r);
            }
            unsigned slot = m_arena.add_root(to_node(m_expr2lit[root]));
            m_arena.suspend_undo(false);
            m_slots.push_back(slot);
            return slot;
        }

        void simplify() {
            m_stats.m_ands_before = count_ands();
            vector<node_id> order;
            std::vector<candidate> cands;
            for (unsigned pass = 0; pass < m_cfg.m_passes; ++pass) {
                unsigned commits = m_stats.m_commits;
                m_cuts.reset();
                m_fhash.clear();
                topo_order(order);
                for (node_id n : order) {
                    if (m_stats.m_trials >= m_cfg.m_max_trials)
                        break;
                    if (!live(n))
                        continue;
                    candidates(n, cands, false);
                    for (candidate const& c : cands)
                        if (try_candidate(n, c, 1, nullptr))
                            break;
                }
                // committed work is permanent: drop the journal it accumulated
                m_arena.forget_undo();
                if (m_stats.m_commits == commits)
                    break;
            }
            m_stats.m_ands_after = count_ands();
        }

        expr_ref to_formula(unsigned slot) {
            expr_ref raw = m_arena.export_term(m_arena.root(slot));
            return tidy(raw);
        }
    };

    class aig_arena2_tactic : public tactic {
        params_ref m_params;
        config     m_cfg;
        statistics m_stats;

    public:
        aig_arena2_tactic(params_ref const& p) { updt_params(p); }

        char const* name() const override { return "aig-arena2"; }

        tactic* translate(ast_manager& m) override { return alloc(aig_arena2_tactic, m_params); }

        void updt_params(params_ref const& p) override {
            m_params.append(p);
            m_cfg.m_max_memory       = megabytes_to_bytes(m_params.get_uint("max_memory", UINT_MAX));
            m_cfg.m_gate_encoding    = m_params.get_bool("aig_default_gate_encoding", true);
            m_cfg.m_passes           = m_params.get_uint("aig_arena2_passes", 2);
            m_cfg.m_cut_size         = m_params.get_uint("aig_arena2_cut_size", 6);
            m_cfg.m_rewrite_cut_size = m_params.get_uint("aig_arena2_rewrite_cut_size", 4);
            m_cfg.m_cuts_per_node    = m_params.get_uint("aig_arena2_cuts", 8);
            m_cfg.m_max_candidates   = m_params.get_uint("aig_arena2_max_candidates", 24);
            m_cfg.m_depth            = m_params.get_uint("aig_arena2_depth", 2);
            m_cfg.m_max_steps        = m_params.get_uint("aig_arena2_max_steps", 256);
            m_cfg.m_max_trials       = m_params.get_uint("aig_arena2_max_trials", 200000);
            m_cfg.m_pareto           = m_params.get_bool("aig_arena2_pareto", true);
        }

        void collect_param_descrs(param_descrs& r) override {
            insert_max_memory(r);
            r.insert("aig_default_gate_encoding", CPK_BOOL, "(default: true) encode ite/iff as a conjunction of two negated ANDs.");
            r.insert("aig_arena2_passes", CPK_UINT, "(default: 2) passes over the AIG.");
            r.insert("aig_arena2_cut_size", CPK_UINT, "(default: 6) largest cut (at most 6) used for functional hashing.");
            r.insert("aig_arena2_rewrite_cut_size", CPK_UINT, "(default: 4) largest cut (at most 6) re-synthesized.");
            r.insert("aig_arena2_cuts", CPK_UINT, "(default: 8) cuts kept per node.");
            r.insert("aig_arena2_max_candidates", CPK_UINT, "(default: 24) candidates tried per node.");
            r.insert("aig_arena2_depth", CPK_UINT, "(default: 2) steps in a jointly measured chain.");
            r.insert("aig_arena2_max_steps", CPK_UINT, "(default: 256) replacements per trial.");
            r.insert("aig_arena2_max_trials", CPK_UINT, "(default: 200000) trials per goal.");
            r.insert("aig_arena2_pareto", CPK_BOOL, "(default: true) reject trials that add nodes even when AND gates decrease.");
        }

        void collect_statistics(statistics& st) const override { st.copy(m_stats); }
        void reset_statistics() override { m_stats.reset(); }

        void operator()(goal_ref const& g, goal_ref_buffer& result) override {
            fail_if_proof_generation("aig-arena2", g);
            tactic_report report("aig-arena2", *g);
            ast_manager& m = g->m();
            aig_arena2 a(m, m_cfg);

            expr_ref_vector nodeps(m);
            svector<std::pair<unsigned, unsigned>> slots;
            for (unsigned i = 0; i < g->size(); ++i) {
                if (!g->dep(i)) {
                    nodeps.push_back(g->form(i));
                    g->update(i, m.mk_true());
                }
                else
                    slots.push_back({i, a.add_root(g->form(i))});
            }
            expr_ref conj(m);
            unsigned conj_slot = UINT_MAX;
            if (!nodeps.empty()) {
                conj = ::mk_and(nodeps);
                conj_slot = a.add_root(conj);
            }

            a.simplify();

            for (auto [i, slot] : slots) {
                expr_ref new_f = a.to_formula(slot);
                if (get_num_exprs(new_f) <= 1.2 * get_num_exprs(g->form(i)))
                    g->update(i, new_f, nullptr, g->dep(i));
            }
            if (conj_slot != UINT_MAX) {
                expr_ref new_f = a.to_formula(conj_slot);
                if (get_num_exprs(new_f) > 1.2 * get_num_exprs(conj))
                    new_f = conj;
                g->assert_expr(new_f);
            }
            g->elim_true();

            auto const& s = a.stats();
            m_stats.update("aig-arena2.ands-before", s.m_ands_before);
            m_stats.update("aig-arena2.ands-after", s.m_ands_after);
            m_stats.update("aig-arena2.trials", s.m_trials);
            m_stats.update("aig-arena2.commits", s.m_commits);
            m_stats.update("aig-arena2.joint", s.m_joint);
            m_stats.update("aig-arena2.rejected", s.m_rejected);
            m_stats.update("aig-arena2.over-budget", s.m_over_budget);
            m_stats.update("aig-arena2.constants", s.m_const);
            m_stats.update("aig-arena2.projections", s.m_proj);
            m_stats.update("aig-arena2.duplicates", s.m_dup);
            m_stats.update("aig-arena2.shared", s.m_share);
            m_stats.update("aig-arena2.resynthesized", s.m_resynth);
            m_stats.update("aig-arena2.replacements", s.m_replacements);

            g->inc_depth();
            result.push_back(g.get());
        }

        void cleanup() override {}
    };
}

tactic* mk_aig_arena2_tactic(params_ref const& p) {
    return clean(alloc(aig_arena2_tactic, p));
}
