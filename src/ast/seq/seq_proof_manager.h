/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_proof_manager.h

Abstract:

    Dependency cores and owning, fact-level sequence derivations.

    A rule application has sources: proofs of the facts its rule can
    read, each with the dependency of its fact. A step lists its parents
    and either every source (mk_proof without a dependency) or the
    sources its dependency covers (mk_proof with one).

--*/
#pragma once

#include "ast/seq_decl_plugin.h"
#include "util/dependency.h"
#include "util/map.h"
#include "util/obj_hashtable.h"
#include <functional>
#include <initializer_list>

namespace seq {

    class proof_manager : public scoped_dependency_manager<unsigned> {
    public:
        struct stats {
            // Steps that list the sources their dependency covers.
            unsigned m_projected = 0;
            unsigned m_projected_premises = 0;
            // Hypotheses those steps add for external facts.
            unsigned m_leaf_hypotheses = 0;
            // Sources, other than context sources, those steps leave out.
            unsigned m_skipped_sources = 0;
            // Steps that list every source.
            unsigned m_unprojected = 0;
            unsigned m_unprojected_premises = 0;
        };
        // A step of the active rule: the dependency it was given, whether
        // it is a choice, and whether it lists every source.
        struct step_info {
            dependency* m_dep;
            bool m_choice;
            bool m_full;
        };

    private:
        // How a step with a dependency lists a source: a context source
        // only as the hypothesis of an external leaf of the dependency, a
        // tracked source when the dependency covers one of the source's
        // dependencies, and an always source always. A source added again
        // keeps the later kind in this order.
        enum class source_kind : unsigned char { context, tracked, always };
        struct tracked_source {
            unsigned    m_source;
            dependency* m_dep;
        };

        ast_manager* m = nullptr;
        // Sources of the active rule in first-seen order, without
        // repetitions. m_source_index maps each to its position.
        scoped_ptr<proof_ref_vector> m_sources;
        obj_map<proof, unsigned> m_source_index;
        svector<source_kind> m_source_kinds;
        // Sources that are not context sources.
        unsigned m_num_listable = 0;
        svector<tracked_source> m_tracked;
        scoped_ptr<proof_ref_vector> m_generated;
        svector<step_info> m_generated_info;
        bool m_active = false;
        bool m_branch = false;
        proof* m_substitution = nullptr;
        symbol m_rule;
        // The fact of an external leaf, nullptr for other leaves.
        std::function<expr*(unsigned)> m_external_fact;
        // Marks of the step being built: an entry equal to m_epoch is set.
        unsigned m_epoch = 0;
        unsigned_vector m_leaf_mark;    // by leaf value: a leaf of the step's dependency
        unsigned_vector m_listed_mark;  // by source: a premise of the step
        unsigned_vector m_covered_mark; // by source: covered by the step's dependency
        unsigned_vector m_leaves;
        ptr_vector<proof> m_others;     // premises of the step that are not sources
        // Leaves of the joins among the tracked dependencies, kept for the
        // rule application: a count at m_leaf_index[d], then the leaves.
        ptr_addr_map<dependency, unsigned> m_leaf_index;
        unsigned_vector m_leaf_pool;
        // Facts of the hypotheses added for external leaves in the rule
        // application, without repetitions.
        scoped_ptr<expr_ref_vector> m_cited;
        obj_hashtable<expr> m_cited_set;
        // The dependency of mark() and its leaves.
        dependency* m_marked = nullptr;
        unsigned_vector m_marked_leaves;
        stats m_stats;

        void insert_source(proof* pr, source_kind kind, dependency* dep) {
            if (!pr)
                return;
            unsigned idx;
            if (!m_source_index.find(pr, idx)) {
                idx = m_sources->size();
                m_source_index.insert(pr, idx);
                m_sources->push_back(pr);
                m_source_kinds.push_back(kind);
                m_listed_mark.push_back(0);
                m_covered_mark.push_back(0);
                if (kind != source_kind::context)
                    ++m_num_listable;
            }
            else if (m_source_kinds[idx] < kind) {
                if (m_source_kinds[idx] == source_kind::context)
                    ++m_num_listable;
                m_source_kinds[idx] = kind;
            }
            // A source with several dependencies is covered by any of them.
            if (kind == source_kind::tracked && m_source_kinds[idx] == source_kind::tracked)
                m_tracked.push_back({ idx, dep });
        }

        void reset_sources() {
            m_sources->reset();
            m_source_index.reset();
            m_source_kinds.reset();
            m_num_listable = 0;
            m_tracked.reset();
            m_listed_mark.reset();
            m_covered_mark.reset();
            m_leaf_index.reset();
            m_leaf_pool.reset();
            m_cited->reset();
            m_cited_set.reset();
        }

        void next_epoch() {
            if (++m_epoch != 0)
                return;
            m_leaf_mark.fill(0);
            m_listed_mark.fill(0);
            m_covered_mark.fill(0);
            m_epoch = 1;
        }

        bool is_marked_leaf(unsigned v) const { return v < m_leaf_mark.size() && m_leaf_mark[v] == m_epoch; }

        void mark_leaves(unsigned_vector const& leaves) {
            for (unsigned v : leaves) {
                if (v >= m_leaf_mark.size())
                    m_leaf_mark.resize(v + 1, 0);
                m_leaf_mark[v] = m_epoch;
            }
        }

        // Whether every leaf of dep is a leaf of d. The leaves of d are marked.
        bool covers(dependency* d, dependency* dep) {
            if (!dep || dep == d)
                return true;
            if (!d)
                return false;
            if (dep->is_leaf())
                return is_marked_leaf(dep->leaf_value());
            unsigned start;
            if (!m_leaf_index.find(dep, start)) {
                start = m_leaf_pool.size();
                m_leaf_pool.push_back(0);
                linearize(dep, m_leaf_pool);
                m_leaf_pool[start] = m_leaf_pool.size() - start - 1;
                m_leaf_index.insert(dep, start);
            }
            unsigned end = start + 1 + m_leaf_pool[start];
            for (unsigned i = start + 1; i < end; ++i)
                if (!is_marked_leaf(m_leaf_pool[i]))
                    return false;
            return true;
        }

        void cite(expr* fact) {
            if (!m_cited_set.contains(fact)) {
                m_cited_set.insert(fact);
                m_cited->push_back(fact);
            }
        }

    public:
        void set_manager(ast_manager& manager) {
            SASSERT(!m || m == &manager);
            if (m)
                return;
            m = &manager;
            m_sources = alloc(proof_ref_vector, manager);
            m_generated = alloc(proof_ref_vector, manager);
            m_cited = alloc(expr_ref_vector, manager);
        }
        bool proofs_enabled() const { return m && m->proofs_enabled(); }
        // Maps a leaf value to the fact of an external leaf and to nullptr
        // otherwise. A step with a dependency adds a hypothesis for the
        // fact of each external leaf of the dependency.
        void set_external_facts(std::function<expr*(unsigned)> external_fact) {
            m_external_fact = std::move(external_fact);
        }
        void begin_rule(symbol const& rule, bool branch) {
            SASSERT(m);
            m_rule = rule;
            m_active = true;
            m_branch = branch;
            reset_sources();
            m_generated->reset();
            m_generated_info.reset();
        }
        // Every step lists these sources.
        void begin_rule(symbol const& rule, bool branch, proof_ref_vector const& sources) {
            begin_rule(rule, branch);
            for (proof* pr : sources)
                insert_source(pr, source_kind::always, nullptr);
        }
        void end_rule() {
            m_active = m_branch = false;
            m_substitution = nullptr;
            if (m_sources)
                reset_sources();
            if (m_generated) m_generated->reset();
            m_generated_info.reset();
        }
        proof_ref_vector const& generated() const { SASSERT(m_generated); return *m_generated; }
        // One entry per step of generated().
        svector<step_info> const& generated_info() const { return m_generated_info; }
        // Marks the leaves of d for covered(). The marks last until the
        // next step with a dependency, so use them outside rule applications.
        void mark(dependency* d) {
            next_epoch();
            m_marked = d;
            m_marked_leaves.reset();
            linearize(d, m_marked_leaves);
            mark_leaves(m_marked_leaves);
        }
        // Whether every leaf of dep is a leaf of the marked dependency. A
        // null dep holds unconditionally.
        bool covered(dependency* dep) { return covers(m_marked, dep); }
        // The leaves of the marked dependency; a leaf can repeat.
        unsigned_vector const& marked_leaves() const { return m_marked_leaves; }
        // Facts of the hypotheses that steps of the active rule added for
        // external leaves.
        expr_ref_vector const& cited_external_facts() const { SASSERT(m_cited); return *m_cited; }
        stats const& get_stats() const { return m_stats; }
        proof* substitution_proof() const { return m_substitution; }
        void set_substitution_proof(proof* pr) { m_substitution = pr; }
        proof*& substitution_proof_ref() { return m_substitution; }
        // A source that every step lists.
        void add_premise(proof* pr) {
            if (m_active)
                insert_source(pr, source_kind::always, nullptr);
        }
        // A source whose fact has dependency dep. Every step lists a
        // source with a null dependency: its fact holds unconditionally.
        void add_source(proof* pr, dependency* dep) {
            if (m_active)
                insert_source(pr, dep ? source_kind::tracked : source_kind::always, dep);
        }
        // A hypothesis for an external fact of the search. Steps with a
        // dependency list it when one of its leaves has the fact.
        void add_context_source(proof* pr) {
            if (m_active)
                insert_source(pr, source_kind::context, nullptr);
        }

        proof* mk_proof(symbol const& rule, expr* fact, std::initializer_list<proof*> parents = {}) {
            if (!proofs_enabled())
                return nullptr;
            SASSERT(m->is_bool(fact));
            proof_ref_vector premises(*m);
            for (proof* p : parents)
                if (p && !premises.contains(p))
                    premises.push_back(p);
            if (!m_active && premises.empty())
                return m->mk_hypothesis(fact);
            if (m_active) {
                SASSERT(m_source_index.size() == m_sources->size());
                // The sources are distinct, so only a parent can repeat one.
                unsigned num_parents = premises.size();
                auto is_parent = [&](proof* p) {
                    for (unsigned i = 0; i < num_parents; ++i)
                        if (premises.get(i) == p)
                            return true;
                    return false;
                };
                for (proof* p : *m_sources)
                    if (!is_parent(p)) premises.push_back(p);
                // A split chooses local facts; their hypotheses are discharged
                // by its named branch closure, not treated as consequences.
                if (m_branch && parents.size() == 0) {
                    proof* hypothesis = m->mk_hypothesis(fact);
                    premises.push_back(hypothesis);
                    add_premise(hypothesis);
                }
            }
            seq_util u(*m);
            proof* result = u.mk_proof(rule == symbol::null ? m_rule : rule, premises, fact);
            if (m_active) {
                m_generated->push_back(result);
                m_generated_info.push_back({ nullptr, m_branch && parents.size() == 0, true });
                ++m_stats.m_unprojected;
                m_stats.m_unprojected_premises += premises.size();
            }
            return result;
        }

        // A step whose fact has dependency d. Its premises are its parents,
        // the sources whose dependency d covers, and a hypothesis for the
        // fact of each external leaf of d. A rule gives a fact it derives
        // the join of the dependencies of the facts it read, so the step
        // lists those facts. In a split, a fact without parents (an empty
        // list, not {nullptr}) is a choice: its hypothesis becomes a source
        // with dependency d.
        proof* mk_proof(symbol const& rule, expr* fact, dependency* d, std::initializer_list<proof*> parents) {
            if (!proofs_enabled())
                return nullptr;
            if (!m_active)
                return mk_proof(rule, fact, parents);
            SASSERT(m->is_bool(fact));
            SASSERT(m_source_index.size() == m_sources->size());
            next_epoch();
            proof_ref_vector premises(*m);
            m_others.reset();
            unsigned num_listed = 0;
            auto list = [&](proof* p) {
                unsigned idx;
                if (m_source_index.find(p, idx)) {
                    if (m_listed_mark[idx] == m_epoch)
                        return;
                    m_listed_mark[idx] = m_epoch;
                    if (m_source_kinds[idx] != source_kind::context)
                        ++num_listed;
                }
                else if (m_others.contains(p))
                    return;
                else
                    m_others.push_back(p);
                premises.push_back(p);
            };
            for (proof* p : parents)
                if (p)
                    list(p);
            m_leaves.reset();
            linearize(d, m_leaves);
            mark_leaves(m_leaves);
            if (d)
                for (auto const& t : m_tracked)
                    if (m_covered_mark[t.m_source] != m_epoch && covers(d, t.m_dep))
                        m_covered_mark[t.m_source] = m_epoch;
            for (unsigned i = 0; i < m_sources->size(); ++i) {
                source_kind kind = m_source_kinds[i];
                if (kind == source_kind::always || (kind == source_kind::tracked && m_covered_mark[i] == m_epoch))
                    list(m_sources->get(i));
            }
            unsigned num_before_leaves = premises.size();
            if (m_external_fact)
                for (unsigned v : m_leaves)
                    if (expr* f = m_external_fact(v)) {
                        list(m->mk_hypothesis(f));
                        cite(f);
                    }
            m_stats.m_leaf_hypotheses += premises.size() - num_before_leaves;
            bool choice = m_branch && parents.size() == 0;
            if (choice) {
                proof* hypothesis = m->mk_hypothesis(fact);
                list(hypothesis);
                m_stats.m_skipped_sources += m_num_listable - num_listed;
                insert_source(hypothesis, d ? source_kind::tracked : source_kind::always, d);
            }
            else
                m_stats.m_skipped_sources += m_num_listable - num_listed;
            seq_util u(*m);
            proof* result = u.mk_proof(rule == symbol::null ? m_rule : rule, premises, fact);
            m_generated->push_back(result);
            m_generated_info.push_back({ d, choice, false });
            ++m_stats.m_projected;
            m_stats.m_projected_premises += premises.size();
            return result;
        }
    };

    inline expr_ref equation_fact(seq_util& u, expr_ref_vector const& lhs,
                                  expr_ref_vector const& rhs, bool equality = true) {
        ast_manager& m = u.get_manager();
        sort* s = !lhs.empty() ? lhs[0]->get_sort() : !rhs.empty() ? rhs[0]->get_sort() : u.mk_string_sort();
        expr_ref l(u.str.mk_concat(lhs, s), m);
        expr_ref r(u.str.mk_concat(rhs, s), m);
        expr_ref fact(m.mk_eq(l, r), m);
        if (!equality)
            fact = m.mk_not(fact);
        return fact;
    }

    inline expr_ref substitution_fact(seq_util& u, expr* var, expr_ref_vector const& repl) {
        ast_manager& m = u.get_manager();
        expr_ref rhs(u.str.mk_concat(repl, var->get_sort()), m);
        return expr_ref(m.mk_eq(var, rhs), m);
    }
}
