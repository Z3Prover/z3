/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    aig_arena.cpp

Abstract:

    And-inverter graph simplification in an undoable arena, with cut-based
    lookahead (see AIG_ARENA.md).

    The arena stores AND nodes densely (a literal is 2 * node id + sign, node 0
    is the constant true), keeps a structural hash table, fanout use cells and
    reference counts, and journals updates so that a trial can be rolled back.

    Simplifications:
    - the two-level rules of aig.cpp (mk_node), ported unchanged; they run when
      a node is built and again whenever a replacement changes a fanin;
    - the sharing step of aig.cpp's max_sharing, as a local rewrite;
    - functional hashing over cuts of at most 6 leaves: a cut's function is a
      64-bit truth table; nodes with equal (leaves, function) up to complement
      are merged, and constant or single-literal functions replace their node;
    - lookahead rewriting: for each cut of at most `rewrite_cut_size` leaves,
      re-synthesize the function (ISOP of either polarity, XOR decomposition,
      Shannon expansion) inside a trial and commit it when the nodes freed in
      the maximum fanout-free cone exceed the nodes it adds.

    Every replacement is a functional equivalence over the inputs, so it is
    valid for every assertion of the goal.

Notes:

    Registered as aig-arena (aig_arena_tactic.h); the QF_BV tactic uses it
    after bit-blasting when qfbv.aig_engine is 1.

--*/
#include "ast/ast_util.h"
#include "ast/for_each_expr.h"
#include "tactic/tactical.h"
#include "tactic/goal.h"
#include "util/obj_hashtable.h"
#include "util/statistics.h"
#include <algorithm>
#include <climits>
#include <cstdint>
#include <unordered_map>
#include <vector>

#include "tactic/aig/aig_arena_tactic.h"

namespace {

    using lit = unsigned;
    constexpr lit null_lit = UINT_MAX;
    constexpr unsigned null_cell = UINT_MAX;
    constexpr lit true_lit = 0;
    constexpr lit false_lit = 1;
    constexpr unsigned max_cut = 6;

    inline unsigned node_of(lit l) { return l >> 1; }
    inline bool sign_of(lit l) { return (l & 1) != 0; }
    inline lit neg(lit l) { return l ^ 1; }
    inline lit mk_lit(unsigned n, bool s = false) { return 2 * n + (s ? 1 : 0); }
    inline bool is_not_eq(lit a, lit b) { return (a ^ b) == 1; }

    // Truth tables over at most 6 variables, replicated to 64 bits, so that a
    // function of k < 6 variables does not depend on variables k..5.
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

    // Minato-Morreale irredundant sum of products: returns R with L <= R <= U
    // and appends the cubes of R.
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

    // A cut: sorted leaf node ids and the function of the node over them.
    struct cut {
        unsigned size = 0;
        unsigned leaves[max_cut] = {};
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

    // a's leaves are a subset of b's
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

    // The function of `from` re-expressed over the leaves of `to` (from's leaves are a subset).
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

    // Drop leaves the function does not depend on.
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

    // Functional hash key: leaves plus the function normalized so that bit 0 is 0.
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

    struct config {
        unsigned           m_passes = 2;
        unsigned           m_cut_size = 6;           // functional hashing, at most 6
        unsigned           m_rewrite_cut_size = 4;   // lookahead rewriting, at most 6
        unsigned           m_cuts_per_node = 8;
        unsigned           m_reach_budget = 1024;
        unsigned           m_synthesis_depth = 1;    // nesting of XOR/Shannon decompositions
        unsigned           m_shannon_max = 5;        // largest cut tried with Shannon expansion
        bool               m_zero_gain = false;
        bool               m_check = false;          // compare root signatures by simulation
        bool               m_gate_encoding = true;   // aig_default_gate_encoding
        unsigned long long m_max_memory = UINT64_MAX;
    };

    struct arena_stats {
        unsigned m_nodes_before = 0, m_nodes_after = 0;
        unsigned m_replacements = 0, m_merges = 0, m_constants = 0, m_projections = 0;
        unsigned m_shared = 0, m_rewrites = 0, m_trials = 0, m_deleted = 0;
        uint64_t m_gain = 0;
    };

    class aig_arena {
        struct node {
            lit      fanin[2];
            unsigned refs;
            unsigned uses;      // head of the use-cell list
            unsigned roots;     // number of root slots pointing at the node
            unsigned var;       // input index, UINT_MAX for AND nodes and the constant
            bool     dead;
        };
        struct use_cell {
            unsigned parent;
            unsigned next;
        };
        enum class undo_kind : uint8_t { strash, refs, head };
        struct undo {
            undo_kind kind;
            unsigned  node;
            unsigned  old;
            uint64_t  key;
        };
        struct trial_mark {
            unsigned nodes, cells, journal, counted, cost;
        };

        ast_manager&                           m;
        config                                 m_cfg;
        arena_stats                            m_stats;
        svector<node>                          m_nodes;
        svector<use_cell>                      m_uses;
        std::unordered_map<uint64_t, unsigned> m_strash;
        svector<undo>                          m_journal;
        unsigned                               m_trial_depth = 0;
        svector<lit>                           m_roots;
        expr_ref_vector                        m_var2expr;
        obj_map<expr, lit>                     m_expr2lit;

        // per-node side columns, grown on demand
        svector<lit>                           m_repl;
        svector<unsigned>                      m_visit;
        svector<unsigned>                      m_cut_stamp;
        svector<unsigned>                      m_leaf_stamp;
        svector<bool>                          m_counted_flag;
        std::vector<std::vector<cut>>          m_cuts;
        unsigned                               m_visit_epoch = 0;
        unsigned                               m_pass = 0;
        unsigned                               m_leaf_epoch = 0;

        // cost tracking for lookahead
        bool                                   m_tracking = false;
        unsigned                               m_eval_base = 0;
        unsigned                               m_cost = 0;
        svector<unsigned>                      m_counted;

        std::unordered_map<fkey, lit, fkey_hash> m_fhash;
        bool                                   m_changed = false;

        // ---------------------------------------------------------------- basics

        void checkpoint() {
            if (memory::get_allocation_size() > m_cfg.m_max_memory)
                throw tactic_exception(TACTIC_MAX_MEMORY_MSG);
            if (!m.inc())
                throw tactic_exception(m.limit().get_cancel_msg());
        }

        bool is_and(unsigned n) const { return n != 0 && m_nodes[n].fanin[0] != null_lit; }
        lit fanin0(unsigned n) const { return m_nodes[n].fanin[0]; }
        lit fanin1(unsigned n) const { return m_nodes[n].fanin[1]; }
        bool alive(unsigned n) const { return !m_nodes[n].dead; }
        static uint64_t key(lit a, lit b) { return (static_cast<uint64_t>(a) << 32) | b; }

        void grow_columns(unsigned id) {
            if (m_repl.size() <= id) {
                unsigned sz = std::max(id + 1, 2 * m_repl.size());
                m_repl.resize(sz, null_lit);
                m_visit.resize(sz, 0);
                m_cut_stamp.resize(sz, 0);
                m_leaf_stamp.resize(sz, 0);
                m_counted_flag.resize(sz, false);
                m_cuts.resize(sz);
            }
            m_repl[id] = null_lit;
            m_visit[id] = 0;
            m_cut_stamp[id] = 0;
            m_leaf_stamp[id] = 0;
            m_counted_flag[id] = false;
            m_cuts[id].clear();
        }

        void set_refs(unsigned n, unsigned v) {
            if (m_trial_depth > 0)
                m_journal.push_back({undo_kind::refs, n, m_nodes[n].refs, 0});
            m_nodes[n].refs = v;
        }

        void add_use(unsigned child, unsigned parent) {
            if (m_trial_depth > 0)
                m_journal.push_back({undo_kind::head, child, m_nodes[child].uses, 0});
            m_uses.push_back({parent, m_nodes[child].uses});
            m_nodes[child].uses = m_uses.size() - 1;
        }

        void strash_insert(uint64_t k, unsigned n) {
            m_strash[k] = n;
            if (m_trial_depth > 0)
                m_journal.push_back({undo_kind::strash, n, 0, k});
        }

        void strash_erase(unsigned n) {
            SASSERT(m_trial_depth == 0);
            auto it = m_strash.find(key(fanin0(n), fanin1(n)));
            if (it != m_strash.end() && it->second == n)
                m_strash.erase(it);
        }

        unsigned new_node(lit a, lit b) {
            SASSERT(a < b);
            checkpoint();
            unsigned id = m_nodes.size();
            m_nodes.push_back({{a, b}, 0, null_cell, 0, UINT_MAX, false});
            grow_columns(id);
            for (lit f : {a, b}) {
                unsigned c = node_of(f);
                set_refs(c, m_nodes[c].refs + 1);
                add_use(c, id);
            }
            strash_insert(key(a, b), id);
            if (m_tracking)
                ++m_cost;
            return id;
        }

        unsigned mk_var(expr* e) {
            unsigned id = m_nodes.size();
            m_nodes.push_back({{null_lit, null_lit}, 0, null_cell, 0, m_var2expr.size(), false});
            grow_columns(id);
            m_var2expr.push_back(e);
            return id;
        }

        // ---------------------------------------------------------------- trials

        trial_mark begin_trial() {
            ++m_trial_depth;
            ++m_stats.m_trials;
            return {m_nodes.size(), m_uses.size(), m_journal.size(), m_counted.size(), m_cost};
        }

        void rollback(trial_mark const& mk) {
            SASSERT(m_trial_depth > 0);
            while (m_journal.size() > mk.journal) {
                undo u = m_journal.back();
                m_journal.pop_back();
                switch (u.kind) {
                case undo_kind::strash: m_strash.erase(u.key); break;
                case undo_kind::refs:   m_nodes[u.node].refs = u.old; break;
                case undo_kind::head:   m_nodes[u.node].uses = u.old; break;
                }
            }
            m_nodes.shrink(mk.nodes);
            m_uses.shrink(mk.cells);
            while (m_counted.size() > mk.counted) {
                m_counted_flag[m_counted.back()] = false;
                m_counted.pop_back();
            }
            m_cost = mk.cost;
            --m_trial_depth;
        }

        // An existing node reused by a candidate costs a node only if the
        // candidate's evaluation freed it (it lies in the dereferenced MFFC).
        void note_reuse(unsigned n) {
            if (!m_tracking || n >= m_eval_base || !is_and(n) || m_counted_flag[n] || m_nodes[n].refs != 0)
                return;
            m_counted_flag[n] = true;
            m_counted.push_back(n);
            ++m_cost;
        }

        void protect(unsigned n) {
            if (m_counted_flag[n])
                return;
            m_counted_flag[n] = true;
            m_counted.push_back(n);
        }

        void clear_counted() {
            for (unsigned n : m_counted)
                m_counted_flag[n] = false;
            m_counted.reset();
        }

        // ---------------------------------------------------------------- aig.cpp two-level rules

        /**
           Port of aig_manager::imp::mk_node. Returns true with `result` when
           (l and r) simplifies to an existing literal. Otherwise l and r are the
           (possibly rewritten) arguments, ordered l < r.
        */
        bool reduce(lit& l, lit& r, lit& result) const {
        start:
            bool sign1 = sign_of(l);
            unsigned n1 = node_of(l);
            bool sign2 = sign_of(r);
            unsigned n2 = node_of(r);

            if (n1 == 0) {
                result = sign1 ? false_lit : r;          // false and r, true and r
                return true;
            }
            if (n2 == 0) {
                result = sign2 ? false_lit : l;          // l and false, l and true
                return true;
            }
            if (n1 == n2) {
                result = sign1 == sign2 ? l : false_lit; // l and l, l and not l
                return true;
            }
            if (is_and(n1)) {
                lit a = fanin0(n1), b = fanin1(n1);
                if (is_not_eq(a, r) || is_not_eq(b, r)) {
                    // (not (a and b)) and r --> r; (a and b) and r --> false   IF a = not r or b = not r
                    result = sign1 ? r : false_lit;
                    return true;
                }
                if (a == r) {
                    if (sign1) { l = neg(b); goto start; }  // not (a and b) and a --> (not b) and a
                    result = l;                             // (a and b) and a --> (a and b)
                    return true;
                }
                if (b == r) {
                    if (sign1) { l = neg(a); goto start; }  // not (a and b) and b --> (not a) and b
                    result = l;
                    return true;
                }
                if (is_and(n2)) {
                    lit c = fanin0(n2), d = fanin1(n2);
                    bool cross = is_not_eq(a, c) || is_not_eq(a, d) || is_not_eq(b, c) || is_not_eq(b, d);
                    if (!sign1 && !sign2) {
                        if (cross) { result = false_lit; return true; }   // contradiction
                        if (a == c || b == c) { r = d; goto start; }      // idempotence
                        if (b == c || b == d) { l = a; goto start; }
                        if (a == d || b == d) { r = c; goto start; }
                        if (a == c || a == d) { l = b; goto start; }
                    }
                    if (sign1 && !sign2) {
                        if (cross) { result = r; return true; }           // subsumption
                        if (b == c || b == d) { l = neg(a); goto start; } // substitution
                        if (a == c || a == d) { l = neg(b); goto start; }
                    }
                    if (!sign1 && sign2) {
                        if (cross) { result = l; return true; }           // subsumption
                        if (c == a || c == b) { r = neg(d); goto start; } // substitution
                        if (d == a || d == b) { r = neg(c); goto start; }
                    }
                    if (sign1 && sign2) {
                        // resolution: not (a and b) and not (a and not b) --> not a
                        if (a == c && is_not_eq(b, d)) { result = neg(a); return true; }
                        if (is_not_eq(a, c) && b == d) { result = neg(b); return true; }
                    }
                }
            }
            if (is_and(n2)) {
                lit a = fanin0(n2), b = fanin1(n2);
                if (is_not_eq(l, a) || is_not_eq(l, b)) {
                    result = sign2 ? l : false_lit;
                    return true;
                }
                if (a == l) {
                    if (sign2) { r = neg(b); goto start; }
                    result = r;
                    return true;
                }
                if (b == l) {
                    if (sign2) { r = neg(a); goto start; }
                    result = r;
                    return true;
                }
            }
            if (l > r)
                std::swap(l, r);
            return false;
        }

        // ---------------------------------------------------------------- construction

        lit mk_and(lit a, lit b) {
            lit r;
            if (reduce(a, b, r)) {
                note_reuse(node_of(r));
                return r;
            }
            auto it = m_strash.find(key(a, b));
            if (it != m_strash.end()) {
                note_reuse(it->second);
                return mk_lit(it->second);
            }
            return mk_lit(new_node(a, b));
        }

        // An existing literal for (a and b), without building anything.
        bool lookup(lit a, lit b, lit& r) const {
            if (reduce(a, b, r))
                return true;
            auto it = m_strash.find(key(a, b));
            if (it == m_strash.end())
                return false;
            r = mk_lit(it->second);
            return true;
        }

        lit mk_or(lit a, lit b) { return neg(mk_and(neg(a), neg(b))); }

        lit mk_ite(lit c, lit t, lit e) {
            if (m_cfg.m_gate_encoding) {
                lit n1 = mk_and(c, neg(t));        // c and (not t)
                lit n2 = mk_and(neg(c), neg(e));   // (not c) and (not e)
                return mk_and(neg(n1), neg(n2));
            }
            lit n1 = mk_and(c, t);
            lit n2 = mk_and(neg(c), e);
            return neg(mk_and(neg(n1), neg(n2)));
        }

        lit mk_iff(lit a, lit b) {
            if (m_cfg.m_gate_encoding) {
                lit n1 = mk_and(a, neg(b));
                lit n2 = mk_and(neg(a), b);
                return mk_and(neg(n1), neg(n2));
            }
            lit n1 = mk_and(a, b);
            lit n2 = mk_and(neg(a), neg(b));
            return neg(mk_and(neg(n1), neg(n2)));
        }

        lit mk_xor(lit a, lit b) { return mk_iff(neg(a), b); }

        // n-ary AND as in aig_manager::imp::mk_and: sorted, then a left-deep chain.
        lit mk_and_chain(std::vector<lit>& args) {
            if (args.empty())
                return true_lit;
            std::sort(args.begin(), args.end(), [](lit x, lit y) {
                if (node_of(x) != node_of(y))
                    return node_of(x) < node_of(y);
                return sign_of(x) && !sign_of(y);
            });
            lit r = args[0];
            for (unsigned i = 1; i < args.size(); ++i)
                r = mk_and(r, args[i]);
            return r;
        }

        // AND of a few literals that prefers pairs which already exist.
        lit mk_and_tree(std::vector<lit> v) {
            if (v.empty())
                return true_lit;
            while (v.size() > 1) {
                bool found = false;
                for (unsigned i = 0; i < v.size() && !found; ++i)
                    for (unsigned j = i + 1; j < v.size() && !found; ++j) {
                        lit r;
                        if (lookup(v[i], v[j], r)) {
                            v[i] = mk_and(v[i], v[j]);
                            v.erase(v.begin() + j);
                            found = true;
                        }
                    }
                if (!found) {
                    lit b = v.back(); v.pop_back();
                    lit a = v.back(); v.pop_back();
                    v.push_back(mk_and(a, b));
                }
            }
            return v[0];
        }

        // ---------------------------------------------------------------- synthesis

        enum class strategy : uint8_t { isop_pos, isop_neg, xor_split, shannon };
        struct choice {
            strategy kind;
            unsigned var;
        };

        static bool trivial(uint64_t tt, unsigned k, lit const* leaves, lit& r) {
            if (tt == 0) { r = false_lit; return true; }
            if (tt == ~0ull) { r = true_lit; return true; }
            for (unsigned v = 0; v < k; ++v) {
                if (tt == var_mask[v]) { r = leaves[v]; return true; }
                if (tt == ~var_mask[v]) { r = neg(leaves[v]); return true; }
            }
            return false;
        }

        lit mk_sop(uint64_t tt, unsigned k, lit const* leaves) {
            std::vector<cube> cover;
            isop(tt, tt, k, cover);
            std::vector<lit> terms;
            for (cube const& c : cover) {
                std::vector<lit> ls;
                for (unsigned i = 0; i < k; ++i) {
                    if (c.pos & (1u << i)) ls.push_back(leaves[i]);
                    if (c.neg & (1u << i)) ls.push_back(neg(leaves[i]));
                }
                terms.push_back(neg(mk_and_tree(ls)));
            }
            return neg(mk_and_tree(terms));
        }

        lit build(choice ch, uint64_t tt, unsigned k, lit const* leaves, unsigned depth) {
            switch (ch.kind) {
            case strategy::isop_pos:
                return mk_sop(tt, k, leaves);
            case strategy::isop_neg:
                return neg(mk_sop(~tt, k, leaves));
            case strategy::xor_split: {
                // f = x xor g with g = f|x=0 and f|x=1 = not g
                lit g = synthesize(cofactor0(tt, ch.var), k, leaves, depth - 1);
                return mk_xor(leaves[ch.var], g);
            }
            case strategy::shannon: {
                lit t = synthesize(cofactor1(tt, ch.var), k, leaves, depth - 1);
                lit e = synthesize(cofactor0(tt, ch.var), k, leaves, depth - 1);
                return mk_ite(leaves[ch.var], t, e);
            }
            }
            UNREACHABLE();
            return true_lit;
        }

        // Build the cheapest candidate for tt; candidates are compared by trial cost.
        lit synthesize(uint64_t tt, unsigned k, lit const* leaves, unsigned depth) {
            SASSERT(m_tracking);
            lit r;
            if (trivial(tt, k, leaves, r))
                return r;
            choice best{strategy::isop_pos, 0};
            unsigned best_cost = UINT_MAX;
            auto consider = [&](choice ch) {
                auto mk = begin_trial();
                build(ch, tt, k, leaves, depth);
                unsigned c = m_cost - mk.cost;
                rollback(mk);
                if (c < best_cost) {
                    best_cost = c;
                    best = ch;
                }
            };
            consider({strategy::isop_pos, 0});
            consider({strategy::isop_neg, 0});
            if (depth > 0) {
                for (unsigned v = 0; v < k; ++v) {
                    if (!depends_on(tt, v))
                        continue;
                    if (cofactor1(tt, v) == ~cofactor0(tt, v))
                        consider({strategy::xor_split, v});
                    else if (k <= m_cfg.m_shannon_max)
                        consider({strategy::shannon, v});
                }
            }
            return build(best, tt, k, leaves, depth);
        }

        // ---------------------------------------------------------------- reachability, MFFC

        // True if `target` is in the transitive fanin of `from`, or the budget is exhausted.
        bool reaches(lit from, unsigned target) {
            ++m_visit_epoch;
            unsigned budget = m_cfg.m_reach_budget;
            svector<unsigned> todo;
            todo.push_back(node_of(from));
            while (!todo.empty()) {
                unsigned v = todo.back();
                todo.pop_back();
                if (v == target)
                    return true;
                if (m_visit[v] == m_visit_epoch)
                    continue;
                m_visit[v] = m_visit_epoch;
                if (budget-- == 0)
                    return true;
                if (is_and(v)) {
                    todo.push_back(node_of(fanin0(v)));
                    todo.push_back(node_of(fanin1(v)));
                }
            }
            return false;
        }

        // Dereference the maximum fanout-free cone of n above the cut leaves;
        // returns its size and records every decrement for ref_mffc.
        unsigned deref_mffc(unsigned n, cut const& c, svector<unsigned>& decremented) {
            ++m_leaf_epoch;
            for (unsigned i = 0; i < c.size; ++i)
                m_leaf_stamp[c.leaves[i]] = m_leaf_epoch;
            unsigned count = 1;
            svector<unsigned> todo;
            todo.push_back(n);
            while (!todo.empty()) {
                unsigned v = todo.back();
                todo.pop_back();
                for (lit f : {fanin0(v), fanin1(v)}) {
                    unsigned u = node_of(f);
                    if (u == 0)
                        continue;
                    SASSERT(m_nodes[u].refs > 0);
                    --m_nodes[u].refs;
                    decremented.push_back(u);
                    if (m_nodes[u].refs == 0 && is_and(u) && m_leaf_stamp[u] != m_leaf_epoch) {
                        ++count;
                        todo.push_back(u);
                    }
                }
            }
            return count;
        }

        void ref_mffc(svector<unsigned> const& decremented) {
            for (unsigned u : decremented)
                ++m_nodes[u].refs;
        }

        // ---------------------------------------------------------------- replacement

        lit resolve(lit l) const {
            while (m_repl[node_of(l)] != null_lit)
                l = m_repl[node_of(l)] ^ (l & 1);
            return l;
        }

        void delete_rec(unsigned x) {
            svector<unsigned> todo;
            todo.push_back(x);
            while (!todo.empty()) {
                unsigned v = todo.back();
                todo.pop_back();
                if (m_nodes[v].dead || !is_and(v) || m_nodes[v].refs != 0)
                    continue;
                m_nodes[v].dead = true;
                ++m_stats.m_deleted;
                strash_erase(v);
                for (lit f : {fanin0(v), fanin1(v)}) {
                    unsigned u = node_of(f);
                    SASSERT(m_nodes[u].refs > 0);
                    if (--m_nodes[u].refs == 0 && is_and(u))
                        todo.push_back(u);
                }
            }
        }

        /**
           Redirect every fanout and root of x to y, where y does not depend on x.
           Fanouts are re-reduced with the two-level rules; one that becomes equal
           to an existing node, or simplifies, is replaced in turn.
        */
        void replace(unsigned x0, lit y0) {
            SASSERT(m_trial_depth == 0);
            svector<std::pair<unsigned, lit>> todo;
            todo.push_back({x0, y0});
            while (!todo.empty()) {
                checkpoint();
                auto [x, y] = todo.back();
                todo.pop_back();
                if (m_nodes[x].dead)
                    continue;
                y = resolve(y);
                if (node_of(y) == x)
                    continue;
                m_changed = true;
                ++m_stats.m_replacements;
                m_repl[x] = y;
                unsigned yn = node_of(y);

                if (m_nodes[x].roots > 0) {
                    for (lit& r : m_roots) {
                        if (r == null_lit || node_of(r) != x)
                            continue;
                        r = y ^ (r & 1);
                        ++m_nodes[yn].refs;
                        ++m_nodes[yn].roots;
                        --m_nodes[x].refs;
                        --m_nodes[x].roots;
                    }
                }

                svector<unsigned> fanouts;
                for (unsigned c = m_nodes[x].uses; c != null_cell; c = m_uses[c].next) {
                    unsigned p = m_uses[c].parent;
                    if (!m_nodes[p].dead && (node_of(fanin0(p)) == x || node_of(fanin1(p)) == x))
                        fanouts.push_back(p);
                }
                m_nodes[x].uses = null_cell;
                std::sort(fanouts.begin(), fanouts.end());
                fanouts.shrink(static_cast<unsigned>(std::unique(fanouts.begin(), fanouts.end()) - fanouts.begin()));

                for (unsigned p : fanouts) {
                    if (m_nodes[p].dead)
                        continue;
                    strash_erase(p);
                    for (unsigned i = 0; i < 2; ++i) {
                        lit f = m_nodes[p].fanin[i];
                        if (node_of(f) != x)
                            continue;
                        m_nodes[p].fanin[i] = y ^ (f & 1);
                        ++m_nodes[yn].refs;
                        add_use(yn, p);
                        --m_nodes[x].refs;
                    }
                    m_cut_stamp[p] = 0;
                    lit f0 = fanin0(p), f1 = fanin1(p), res;
                    if (reduce(f0, f1, res)) {
                        todo.push_back({p, res});
                        continue;
                    }
                    auto it = m_strash.find(key(f0, f1));
                    if (it != m_strash.end() && it->second != p) {
                        todo.push_back({p, mk_lit(it->second)});
                        continue;
                    }
                    bool same = (f0 == fanin0(p) && f1 == fanin1(p)) || (f0 == fanin1(p) && f1 == fanin0(p));
                    if (same) {
                        m_nodes[p].fanin[0] = f0;
                        m_nodes[p].fanin[1] = f1;
                        strash_insert(key(f0, f1), p);
                    }
                    else {
                        // the rules rewrote the pair: build it and forward p to it
                        todo.push_back({p, mk_lit(new_node(f0, f1))});
                    }
                }
                if (m_nodes[x].refs == 0)
                    delete_rec(x);
            }
        }

        // ---------------------------------------------------------------- cuts

        void add_cut(std::vector<cut>& cuts, cut const& c) {
            for (cut const& d : cuts)
                if (d.size <= c.size && subset(d, c) && (d.size < c.size || same_leaves(d, c)))
                    return;   // dominated or duplicate
            cuts.erase(std::remove_if(cuts.begin() + 1, cuts.end(),
                                      [&](cut const& d) { return c.size < d.size && subset(c, d); }),
                       cuts.end());
            cuts.push_back(c);
        }

        void compute_cuts(unsigned n) {
            std::vector<cut> cuts;
            cut triv;
            triv.size = 1;
            triv.leaves[0] = n;
            triv.tt = var_mask[0];
            cuts.push_back(triv);
            if (is_and(n)) {
                lit f0 = fanin0(n), f1 = fanin1(n);
                std::vector<cut> const& c0 = m_cuts[node_of(f0)];
                std::vector<cut> const& c1 = m_cuts[node_of(f1)];
                for (cut const& a : c0)
                    for (cut const& b : c1) {
                        cut r;
                        if (!merge_leaves(a, b, m_cfg.m_cut_size, r))
                            continue;
                        bool live = true;
                        for (unsigned i = 0; i < r.size; ++i)
                            live &= alive(r.leaves[i]);
                        if (!live)
                            continue;
                        uint64_t t0 = stretch(a, r) ^ (sign_of(f0) ? ~0ull : 0ull);
                        uint64_t t1 = stretch(b, r) ^ (sign_of(f1) ? ~0ull : 0ull);
                        r.tt = t0 & t1;
                        compact(r);
                        add_cut(cuts, r);
                    }
                std::stable_sort(cuts.begin() + 1, cuts.end(),
                                 [](cut const& x, cut const& y) { return x.size < y.size; });
                if (cuts.size() > m_cfg.m_cuts_per_node + 1)
                    cuts.resize(m_cfg.m_cuts_per_node + 1);
            }
            m_cuts[n] = std::move(cuts);
            m_cut_stamp[n] = m_pass;
        }

        std::vector<cut> const& get_cuts(unsigned n) {
            if (m_cut_stamp[n] == m_pass)
                return m_cuts[n];
            svector<unsigned> todo;
            todo.push_back(n);
            while (!todo.empty()) {
                unsigned v = todo.back();
                if (m_cut_stamp[v] == m_pass) {
                    todo.pop_back();
                    continue;
                }
                bool ready = true;
                if (is_and(v))
                    for (lit f : {fanin0(v), fanin1(v)}) {
                        unsigned u = node_of(f);
                        if (m_cut_stamp[u] != m_pass) {
                            todo.push_back(u);
                            ready = false;
                        }
                    }
                if (ready) {
                    compute_cuts(v);
                    todo.pop_back();
                }
            }
            return m_cuts[n];
        }

        bool live_leaves(cut const& c) const {
            for (unsigned i = 0; i < c.size; ++i)
                if (m_nodes[c.leaves[i]].dead)
                    return false;
            return true;
        }

        // AND nodes reachable from the roots, children first.
        void topo_order(svector<unsigned>& order) {
            order.reset();
            ++m_visit_epoch;
            svector<std::pair<unsigned, bool>> todo;
            for (lit r : m_roots)
                if (r != null_lit)
                    todo.push_back({node_of(r), false});
            while (!todo.empty()) {
                auto [v, expanded] = todo.back();
                todo.pop_back();
                if (expanded) {
                    order.push_back(v);
                    continue;
                }
                if (m_visit[v] == m_visit_epoch || !is_and(v))
                    continue;
                m_visit[v] = m_visit_epoch;
                todo.push_back({v, true});
                todo.push_back({node_of(fanin0(v)), false});
                todo.push_back({node_of(fanin1(v)), false});
            }
        }

        // ---------------------------------------------------------------- passes

        // Constant and projection detection, then functional hashing.
        bool fraig_node(unsigned n) {
            std::vector<cut> cuts = get_cuts(n);
            for (cut const& c : cuts) {
                if (c.size == 1 && c.leaves[0] == n)
                    continue;
                if (!live_leaves(c))
                    continue;
                if (c.size == 0) {
                    ++m_stats.m_constants;
                    replace(n, (c.tt & 1) ? true_lit : false_lit);
                    return true;
                }
                if (c.size == 1 && (c.tt == var_mask[0] || c.tt == ~var_mask[0])) {
                    ++m_stats.m_projections;
                    replace(n, mk_lit(c.leaves[0], c.tt != var_mask[0]));
                    return true;
                }
                bool phase = (c.tt & 1) != 0;
                fkey k;
                k.size = c.size;
                std::copy(c.leaves, c.leaves + c.size, k.leaves);
                k.tt = phase ? ~c.tt : c.tt;
                auto it = m_fhash.find(k);
                if (it == m_fhash.end()) {
                    m_fhash.emplace(k, mk_lit(n, phase));
                    continue;
                }
                lit other = resolve(it->second);       // a literal with function k.tt
                unsigned o = node_of(other);
                if (m_nodes[o].dead || o == n)
                    continue;
                lit target = other ^ (phase ? 1u : 0u); // n == other xor phase
                if (!reaches(target, n)) {
                    ++m_stats.m_merges;
                    replace(n, target);
                    return true;
                }
                if (!reaches(mk_lit(n), o)) {
                    ++m_stats.m_merges;
                    replace(o, mk_lit(n) ^ (phase ? 1u : 0u) ^ (other & 1));
                    it->second = mk_lit(n, phase);
                }
            }
            return false;
        }

        // aig.cpp max_sharing: (a and b) and c --> a and (b and c) when (b and c) exists.
        bool share_node(unsigned n) {
            for (unsigned side = 0; side < 2; ++side) {
                lit inner = m_nodes[n].fanin[side];
                lit c = m_nodes[n].fanin[1 - side];
                unsigned in = node_of(inner);
                if (sign_of(inner) || !is_and(in) || m_nodes[in].refs != 1)
                    continue;
                lit a = fanin0(in), b = fanin1(in);
                for (unsigned swap = 0; swap < 2; ++swap) {
                    lit keep = swap ? b : a, pair = swap ? a : b;
                    lit pc;
                    if (!lookup(pair, c, pc) || node_of(pc) == n || node_of(pc) == in)
                        continue;
                    lit r = mk_and(keep, pc);
                    if (node_of(r) == n || reaches(r, n)) {
                        if (m_nodes[node_of(r)].refs == 0)
                            delete_rec(node_of(r));
                        continue;
                    }
                    ++m_stats.m_shared;
                    replace(n, r);
                    return true;
                }
            }
            return false;
        }

        void cut_leaves(cut const& c, lit* leaves) const {
            for (unsigned i = 0; i < c.size; ++i)
                leaves[i] = mk_lit(c.leaves[i]);
        }

        // Lookahead rewriting of n over its cuts.
        bool rewrite_node(unsigned n) {
            if (m_nodes[n].refs == 0)
                return false;
            std::vector<cut> cuts = get_cuts(n);
            int best_gain = m_cfg.m_zero_gain ? -1 : 0;
            int best_index = -1;
            for (unsigned i = 0; i < cuts.size(); ++i) {
                cut const& c = cuts[i];
                if (c.size < 2 || c.size > m_cfg.m_rewrite_cut_size || (c.size == 1 && c.leaves[0] == n))
                    continue;
                if (!live_leaves(c))
                    continue;
                lit leaves[max_cut];
                cut_leaves(c, leaves);
                svector<unsigned> dec;
                unsigned mffc = deref_mffc(n, c, dec);
                auto mk = begin_trial();
                m_tracking = true;
                m_eval_base = mk.nodes;
                for (unsigned j = 0; j < c.size; ++j)
                    protect(c.leaves[j]);
                lit r = synthesize(c.tt, c.size, leaves, m_cfg.m_synthesis_depth);
                unsigned cost = m_cost - mk.cost;
                bool ok = node_of(r) != n && !reaches(r, n);
                rollback(mk);
                m_tracking = false;
                ref_mffc(dec);
                if (!ok)
                    continue;
                int gain = static_cast<int>(mffc) - static_cast<int>(cost);
                if (gain > best_gain) {
                    best_gain = gain;
                    best_index = i;
                }
            }
            if (best_index < 0)
                return false;
            // Replay the winner under the same dereferenced state, so that the
            // strategy choices repeat, then commit it.
            cut const& c = cuts[best_index];
            lit leaves[max_cut];
            cut_leaves(c, leaves);
            svector<unsigned> dec;
            deref_mffc(n, c, dec);
            m_tracking = true;
            m_eval_base = m_nodes.size();
            for (unsigned j = 0; j < c.size; ++j)
                protect(c.leaves[j]);
            lit r = synthesize(c.tt, c.size, leaves, m_cfg.m_synthesis_depth);
            m_tracking = false;
            clear_counted();
            ref_mffc(dec);
            if (node_of(r) == n || reaches(r, n)) {
                if (m_nodes[node_of(r)].refs == 0)
                    delete_rec(node_of(r));
                return false;
            }
            ++m_stats.m_rewrites;
            m_stats.m_gain += best_gain;
            replace(n, r);
            return true;
        }

        unsigned count_live() {
            svector<unsigned> order;
            topo_order(order);
            return order.size();
        }

        // ---------------------------------------------------------------- simulation check

        static uint64_t splitmix(uint64_t x) {
            x += 0x9E3779B97F4A7C15ull;
            x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ull;
            x = (x ^ (x >> 27)) * 0x94D049BB133111EBull;
            return x ^ (x >> 31);
        }

        void signatures(svector<uint64_t>& out) {
            svector<unsigned> order;
            topo_order(order);
            std::unordered_map<unsigned, uint64_t> val;
            auto value = [&](lit l) {
                unsigned n = node_of(l);
                uint64_t w = n == 0 ? ~0ull : (is_and(n) ? val[n] : splitmix(m_nodes[n].var));
                return sign_of(l) ? ~w : w;
            };
            for (unsigned n : order)
                val[n] = value(fanin0(n)) & value(fanin1(n));
            out.reset();
            for (lit r : m_roots)
                out.push_back(r == null_lit ? 0 : value(r));
        }

    public:
        aig_arena(ast_manager& m, config const& cfg):
            m(m), m_cfg(cfg), m_var2expr(m) {
            m_cfg.m_cut_size = std::min(std::max(m_cfg.m_cut_size, 2u), max_cut);
            m_cfg.m_rewrite_cut_size = std::min(m_cfg.m_rewrite_cut_size, m_cfg.m_cut_size);
            m_nodes.push_back({{null_lit, null_lit}, 1, null_cell, 0, UINT_MAX, false});   // constant true
            grow_columns(0);
        }

        arena_stats const& stats() const { return m_stats; }

        // ---------------------------------------------------------------- expr -> AIG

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

        lit convert(expr* root) {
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
                    m_expr2lit.insert(e, mk_lit(mk_var(e)));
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
                lit r = true_lit;
                switch (a->get_decl_kind()) {
                case OP_TRUE:  r = true_lit; break;
                case OP_FALSE: r = false_lit; break;
                case OP_NOT:   r = neg(args[0]); break;
                case OP_AND:   r = mk_and_chain(args); break;
                case OP_OR:
                    for (lit& x : args) x = neg(x);
                    r = neg(mk_and_chain(args));
                    break;
                case OP_XOR:
                    r = false_lit;
                    for (lit x : args) r = r == false_lit ? x : mk_xor(r, x);
                    break;
                case OP_IMPLIES: r = mk_or(neg(args[0]), args[1]); break;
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
            return m_expr2lit[root];
        }

        unsigned add_root(lit l) {
            m_roots.push_back(l);
            unsigned n = node_of(l);
            ++m_nodes[n].refs;
            ++m_nodes[n].roots;
            return m_roots.size() - 1;
        }

        // ---------------------------------------------------------------- driver

        void simplify() {
            svector<uint64_t> before, after;
            if (m_cfg.m_check)
                signatures(before);
            m_stats.m_nodes_before = count_live();
            svector<unsigned> order;
            for (unsigned pass = 0; pass < m_cfg.m_passes; ++pass) {
                m_changed = false;

                ++m_pass;
                m_fhash.clear();
                topo_order(order);
                for (unsigned n : order)
                    if (!m_nodes[n].dead)
                        fraig_node(n);

                ++m_pass;
                topo_order(order);
                for (unsigned n : order)
                    if (!m_nodes[n].dead)
                        share_node(n);

                ++m_pass;
                topo_order(order);
                for (unsigned n : order)
                    if (!m_nodes[n].dead)
                        rewrite_node(n);

                if (!m_changed)
                    break;
            }
            m_stats.m_nodes_after = count_live();
            if (m_cfg.m_check) {
                signatures(after);
                if (before != after)
                    throw default_exception("aig-arena: simulation mismatch after simplification");
            }
        }

        // ---------------------------------------------------------------- AIG -> expr (port of aig2expr)

    private:
        // Port of aig_manager::imp::is_ite_core.
        bool is_ite(unsigned n, lit& c, lit& t, lit& e) const {
            if (!is_and(n))
                return false;
            lit l = fanin0(n), r = fanin1(n);
            if (!sign_of(l) || !sign_of(r))
                return false;
            unsigned lp = node_of(l), rp = node_of(r);
            if (!is_and(lp) || !is_and(rp))
                return false;
            lit l1 = fanin0(lp), l2 = fanin1(lp), r1 = fanin0(rp), r2 = fanin1(rp);
            auto inv = [&]() { l1 = neg(l1); l2 = neg(l2); r1 = neg(r1); r2 = neg(r2); };
            if (is_not_eq(l1, r1)) {
                inv();
                if (sign_of(l1)) { c = r1; t = l2; e = r2; } else { c = l1; t = r2; e = l2; }
                return true;
            }
            if (is_not_eq(l1, r2)) {
                inv();
                if (sign_of(l1)) { c = r2; t = l2; e = r1; } else { c = l1; t = r1; e = l2; }
                return true;
            }
            if (is_not_eq(l2, r1)) {
                inv();
                if (sign_of(l2)) { c = r1; t = l1; e = r2; } else { c = l2; t = r2; e = l1; }
                return true;
            }
            if (is_not_eq(l2, r2)) {
                inv();
                if (sign_of(l2)) { c = r2; t = l1; e = r1; } else { c = l2; t = r1; e = l1; }
                return true;
            }
            return false;
        }

        bool is_ite(unsigned n) const {
            lit c, t, e;
            return is_ite(n, c, t, e);
        }

        class to_expr {
            enum kind { k_and, k_aux_and, k_ite };
            struct frame {
                unsigned node;
                kind     k;
                bool     first;
            };
            aig_arena&           g;
            ast_manager&         m;
            expr_ref_vector      m_cache;     // indexed by node id
            svector<frame>       m_stack;
            ptr_vector<expr>     m_children;
            svector<unsigned>    m_and_todo;

            bool is_leaf(unsigned n) const { return !g.is_and(n); }

            expr* leaf_expr(unsigned n) const { return n == 0 ? m.mk_true() : g.m_var2expr.get(g.m_nodes[n].var); }

            bool is_cached(unsigned n) {
                if (is_leaf(n))
                    return true;
                if (n >= m_cache.size())
                    m_cache.resize(n + 1);
                return m_cache.get(n) != nullptr;
            }

            expr* get_cached(unsigned n) { return is_leaf(n) ? leaf_expr(n) : m_cache.get(n); }

            expr* invert(expr* e) {
                if (m.is_not(e))
                    return to_app(e)->get_arg(0);
                if (m.is_true(e))
                    return m.mk_false();
                return m.mk_not(e);
            }

            expr* lit_expr(lit l) {
                expr* e = get_cached(node_of(l));
                return sign_of(l) ? invert(e) : e;
            }

            void visit_and_child(lit c, bool& visited) {
                unsigned n = node_of(c);
                if (is_cached(n))
                    return;
                if (g.is_ite(n))
                    m_stack.push_back({n, k_ite, true});
                else if (!sign_of(c) && g.m_nodes[n].refs == 1)
                    m_stack.push_back({n, k_aux_and, true});
                else
                    m_stack.push_back({n, k_and, true});
                visited = false;
            }

            void visit_ite_child(lit c, bool& visited) {
                unsigned n = node_of(c);
                if (is_cached(n))
                    return;
                m_stack.push_back({n, g.is_ite(n) ? k_ite : k_and, true});
                visited = false;
            }

            void add_child(lit c) {
                unsigned n = node_of(c);
                if (sign_of(c)) {
                    m_children.push_back(get_cached(n));
                    return;
                }
                if (is_cached(n)) {
                    m_children.push_back(invert(get_cached(n)));
                    return;
                }
                m_and_todo.push_back(n);
            }

            void mk_and(unsigned n) {
                m_children.reset();
                m_and_todo.reset();
                add_child(g.fanin0(n));
                add_child(g.fanin1(n));
                while (!m_and_todo.empty()) {
                    unsigned t = m_and_todo.back();
                    m_and_todo.pop_back();
                    add_child(g.fanin0(t));
                    add_child(g.fanin1(t));
                }
                m_cache.set(n, m.mk_not(m.mk_or(m_children.size(), m_children.data())));
            }

            void mk_ite(unsigned n) {
                lit c, t, e;
                VERIFY(g.is_ite(n, c, t, e));
                if (sign_of(c)) {
                    c = neg(c);
                    std::swap(t, e);
                }
                expr_ref cond(lit_expr(c), m), then_e(lit_expr(t), m);
                if (is_not_eq(t, e))
                    m_cache.set(n, m.mk_iff(cond, then_e));
                else {
                    expr_ref else_e(lit_expr(e), m);
                    m_cache.set(n, m.mk_ite(cond, then_e, else_e));
                }
            }

            expr* process_root(unsigned r) {
                if (is_cached(r))
                    return get_cached(r);
                m_stack.push_back({r, g.is_ite(r) ? k_ite : k_and, true});
                while (!m_stack.empty()) {
                    g.checkpoint();
                    frame& fr = m_stack.back();
                    unsigned n = fr.node;
                    if (is_cached(n)) {
                        m_stack.pop_back();
                        continue;
                    }
                    if (fr.first) {
                        fr.first = false;
                        kind k = fr.k;
                        bool visited = true;
                        if (k == k_ite) {
                            lit a = g.fanin0(node_of(g.fanin0(n))), b = g.fanin1(node_of(g.fanin0(n)));
                            lit c = g.fanin0(node_of(g.fanin1(n))), d = g.fanin1(node_of(g.fanin1(n)));
                            visit_ite_child(a, visited);
                            visit_ite_child(b, visited);
                            if (node_of(c) != node_of(a) && node_of(c) != node_of(b))
                                visit_ite_child(c, visited);
                            if (node_of(d) != node_of(a) && node_of(d) != node_of(b))
                                visit_ite_child(d, visited);
                        }
                        else {
                            visit_and_child(g.fanin0(n), visited);
                            visit_and_child(g.fanin1(n), visited);
                        }
                        if (!visited)
                            continue;
                    }
                    frame cur = m_stack.back();
                    if (cur.k == k_and)
                        mk_and(cur.node);
                    else if (cur.k == k_ite)
                        mk_ite(cur.node);
                    m_stack.pop_back();
                }
                return get_cached(r);
            }

        public:
            to_expr(aig_arena& g): g(g), m(g.m), m_cache(g.m) {}

            // Port of aig2expr::not_naive: split the top-level conjunction.
            void operator()(lit root, expr_ref& result) {
                expr_ref_vector rs(m);
                svector<lit> roots;
                roots.push_back(root);
                while (!roots.empty()) {
                    lit l = roots.back();
                    roots.pop_back();
                    unsigned n = node_of(l);
                    if (n == 0) {
                        rs.push_back(sign_of(l) ? m.mk_false() : m.mk_true());
                        continue;
                    }
                    if (sign_of(l)) {
                        rs.push_back(invert(is_leaf(n) ? leaf_expr(n) : process_root(n)));
                        continue;
                    }
                    if (is_leaf(n)) {
                        rs.push_back(leaf_expr(n));
                        continue;
                    }
                    if (g.is_ite(n)) {
                        rs.push_back(process_root(n));
                        continue;
                    }
                    roots.push_back(g.fanin0(n));
                    roots.push_back(g.fanin1(n));
                }
                result = ::mk_and(rs);
            }
        };

    public:
        void to_formula(unsigned slot, expr_ref& result) {
            to_expr proc(*this);
            proc(m_roots[slot], result);
        }
    };

    class aig_arena_tactic : public tactic {
        params_ref  m_params;
        config      m_cfg;
        statistics  m_stats;

    public:
        aig_arena_tactic(params_ref const& p) { updt_params(p); }

        char const* name() const override { return "aig-arena"; }

        tactic* translate(ast_manager& m) override { return alloc(aig_arena_tactic, m_params); }

        void updt_params(params_ref const& p) override {
            m_params.append(p);
            m_cfg.m_max_memory       = megabytes_to_bytes(m_params.get_uint("max_memory", UINT_MAX));
            m_cfg.m_gate_encoding    = m_params.get_bool("aig_default_gate_encoding", true);
            m_cfg.m_passes           = m_params.get_uint("aig_arena_passes", 2);
            m_cfg.m_cut_size         = m_params.get_uint("aig_arena_cut_size", 6);
            m_cfg.m_rewrite_cut_size = m_params.get_uint("aig_arena_rewrite_cut_size", 4);
            m_cfg.m_cuts_per_node    = m_params.get_uint("aig_arena_cuts", 8);
            m_cfg.m_reach_budget     = m_params.get_uint("aig_arena_reach_budget", 1024);
            m_cfg.m_synthesis_depth  = m_params.get_uint("aig_arena_synthesis_depth", 1);
            m_cfg.m_zero_gain        = m_params.get_bool("aig_arena_zero_gain", false);
            m_cfg.m_check            = m_params.get_bool("aig_arena_check", false);
        }

        void collect_param_descrs(param_descrs& r) override {
            insert_max_memory(r);
            r.insert("aig_arena_passes", CPK_UINT, "(default: 2) rounds of hashing, sharing and rewriting.");
            r.insert("aig_arena_cut_size", CPK_UINT, "(default: 6) largest cut (at most 6) used for functional hashing.");
            r.insert("aig_arena_rewrite_cut_size", CPK_UINT, "(default: 4) largest cut (at most 6) re-synthesized by lookahead.");
            r.insert("aig_arena_cuts", CPK_UINT, "(default: 8) cuts kept per node.");
            r.insert("aig_arena_reach_budget", CPK_UINT, "(default: 1024) node budget of the cycle check.");
            r.insert("aig_arena_synthesis_depth", CPK_UINT, "(default: 1) nesting of XOR and Shannon decompositions.");
            r.insert("aig_arena_zero_gain", CPK_BOOL, "(default: false) also commit rewrites that do not shrink the graph.");
            r.insert("aig_arena_check", CPK_BOOL, "(default: false) compare root signatures by random simulation.");
            r.insert("aig_default_gate_encoding", CPK_BOOL, "(default: true) encode ite/iff as a conjunction of two negated ANDs.");
        }

        void collect_statistics(statistics& st) const override { st.copy(m_stats); }
        void reset_statistics() override { m_stats.reset(); }

        void operator()(goal_ref const& g, goal_ref_buffer& result) override {
            fail_if_proof_generation("aig-arena", g);
            tactic_report report("aig-arena", *g);
            ast_manager& m = g->m();
            aig_arena a(m, m_cfg);

            expr_ref_vector nodeps(m);
            svector<std::pair<unsigned, unsigned>> slots;   // goal index, root slot
            for (unsigned i = 0; i < g->size(); ++i) {
                if (!g->dep(i)) {
                    nodeps.push_back(g->form(i));
                    g->update(i, m.mk_true());
                }
                else
                    slots.push_back({i, a.add_root(a.convert(g->form(i)))});
            }
            expr_ref conj(m);
            unsigned conj_slot = UINT_MAX;
            if (!nodeps.empty()) {
                conj = ::mk_and(nodeps);
                conj_slot = a.add_root(a.convert(conj));
            }

            a.simplify();

            // keep the original when the AIG round trip grows the formula (as the aig tactic does)
            for (auto [i, slot] : slots) {
                expr_ref new_f(m);
                a.to_formula(slot, new_f);
                if (get_num_exprs(new_f) <= 1.2 * get_num_exprs(g->form(i)))
                    g->update(i, new_f, nullptr, g->dep(i));
            }
            if (conj_slot != UINT_MAX) {
                expr_ref new_f(m);
                a.to_formula(conj_slot, new_f);
                if (get_num_exprs(new_f) > 1.2 * get_num_exprs(conj))
                    new_f = conj;
                g->assert_expr(new_f);
            }
            g->elim_true();

            auto const& s = a.stats();
            m_stats.update("aig-arena.nodes-before", s.m_nodes_before);
            m_stats.update("aig-arena.nodes-after", s.m_nodes_after);
            m_stats.update("aig-arena.replacements", s.m_replacements);
            m_stats.update("aig-arena.merges", s.m_merges);
            m_stats.update("aig-arena.constants", s.m_constants);
            m_stats.update("aig-arena.projections", s.m_projections);
            m_stats.update("aig-arena.shared", s.m_shared);
            m_stats.update("aig-arena.rewrites", s.m_rewrites);
            m_stats.update("aig-arena.gain", static_cast<double>(s.m_gain));
            m_stats.update("aig-arena.trials", s.m_trials);
            m_stats.update("aig-arena.deleted", s.m_deleted);

            g->inc_depth();
            result.push_back(g.get());
        }

        void cleanup() override {}
    };
}

tactic* mk_aig_arena_tactic(params_ref const& p) {
    return clean(alloc(aig_arena_tactic, p));
}
