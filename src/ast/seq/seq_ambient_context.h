/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_ambient_context.h

Abstract:

    Dependency-tracked bridge from `ast/seq` facets into the ambient SMT
    context.

    It exposes bounds, current values, standing-axiom injection, and
    sibling-facet lookup without depending on a concrete
    `smt::context`. Justifications are reported uniformly as one
    `dep_tracker_t`, and `is_var(expr*)` provides the shared token
    classification used by the facet layer.

Author:

    Nikolaj Bjorner (nbjorner) 2026

--*/
#pragma once

#include "ast/ast.h"
#include "ast/arith_decl_plugin.h"
#include "ast/seq_decl_plugin.h"
#include "params/theory_seq_params.h"
#include "util/stx_search_tree.h"
#include "util/obj_hashtable.h"
#include <initializer_list>

namespace seq {

    // Forward declarations only: this header stays independent of the
    // concrete facet definitions, and the typed accessors below are only
    // instantiated at call sites that include those facet headers.
    class eq_facet;
    class deq_facet;
    class power_facet;
    class mem_facet;
    class ncontains_facet;
    class replace_all_facet;
    class solver_facet_i;
    class assumption_facet;
    class req_facet;
    class lex_facet;
    class stoi_facet;
    class ho_facet;

    /**
     * Abstract, dependency-tracked bridge into the ambient SMT context.
     * Concrete implementations translate their native justifications into
     * one `dep_tracker_t`. The template parameter keeps this interface
     * independent of any particular search-tree instantiation.
     *
     * The class derives from `stx::ambient_context_base` so search-tree
     * nodes can store and recover it directly.
     */
    template <typename dep_tracker_t>
    class ambient_context_i : public stx::ambient_context_base {
    protected:
        ast_manager& m;
        seq_util&    u;

        expr_ref_vector m_cond_deps;
        svector<bool> m_external_cond_deps;
        obj_map<expr, expr*> m_fresh_vars;
        expr_ref_vector m_fresh_var_refs;

        virtual dep_tracker_t mk_leaf_dep(unsigned idx) const = 0;

        // Sentinel for "not (yet) registered" - distinct from any real
        // facet_id (facet_id 0 is a legitimate id, so it cannot double as
        // "unset").
        static constexpr stx::facet_id no_facet = ~0u;

        // Sibling facet ids, registered once after the corresponding
        // `register_facet<...>` calls. Plugins read them from the ambient
        // context at the point of use instead of carrying them around as
        // constructor arguments.
        stx::facet_id m_eq_id = no_facet;
        stx::facet_id m_deq_id = no_facet;
        stx::facet_id m_arith_id = no_facet;
        stx::facet_id m_pow_id = no_facet;
        stx::facet_id m_mem_id = no_facet;
        stx::facet_id m_ncontains_id = no_facet;
        stx::facet_id m_replace_all_id = no_facet;
        stx::facet_id m_assumption_id = no_facet;
        stx::facet_id m_req_id = no_facet;
        stx::facet_id m_lex_id = no_facet;
        stx::facet_id m_stoi_id = no_facet;
        stx::facet_id m_ho_id = no_facet;

        // Raw facet ids stay private; callers should use the typed
        // accessors below instead of manipulating ids directly.
        stx::facet_id eq_id() const { return m_eq_id; }
        stx::facet_id deq_id() const { return m_deq_id; }
        stx::facet_id arith_id() const { return m_arith_id; }
        stx::facet_id pow_id() const { return m_pow_id; }
        stx::facet_id mem_id() const { return m_mem_id; }
        stx::facet_id ncontains_id() const { return m_ncontains_id; }
        stx::facet_id replace_all_id() const { return m_replace_all_id; }
        stx::facet_id assumption_id() const { return m_assumption_id; }
        stx::facet_id req_id() const { return m_req_id; }
        stx::facet_id lex_id() const { return m_lex_id; }
        stx::facet_id stoi_id() const { return m_stoi_id; }
        stx::facet_id ho_id() const { return m_ho_id; }
    public:
        ambient_context_i(ast_manager& m, seq_util& u) : m(m), u(u), m_cond_deps(m), m_fresh_var_refs(m) {}
        ~ambient_context_i() override = default;

        // External guesses guard the enclosing SMT clause, unlike split-local choices.
        dep_tracker_t add_conditional_dep(expr* e, bool external = false) {
            unsigned j = m_cond_deps.size();
            m_cond_deps.push_back(e);
            m_external_cond_deps.push_back(external);
            return mk_leaf_dep(2 * j);
        }

        expr* conditional_dep_expr(unsigned j) const { return m_cond_deps.get(j); }
        expr* external_conditional_dep_expr(unsigned j) const {
            return j < m_cond_deps.size() && m_external_cond_deps[j] ? m_cond_deps.get(j) : nullptr;
        }

        virtual trail_stack& trail() = 0;

        virtual theory_seq_params const& fparams() const = 0;

        void set_eq_id(stx::facet_id id) { m_eq_id = id; }
        void set_deq_id(stx::facet_id id) { m_deq_id = id; }
        void set_arith_id(stx::facet_id id) { m_arith_id = id; }
        void set_pow_id(stx::facet_id id) { m_pow_id = id; }
        bool has_power_facet() const { return m_pow_id != no_facet; }
        void set_mem_id(stx::facet_id id) { m_mem_id = id; }
        void set_ncontains_id(stx::facet_id id) { m_ncontains_id = id; }
        void set_replace_all_id(stx::facet_id id) { m_replace_all_id = id; }
        void set_assumption_id(stx::facet_id id) { m_assumption_id = id; }
        void set_req_id(stx::facet_id id) { m_req_id = id; }
        void set_lex_id(stx::facet_id id) { m_lex_id = id; }
        void set_stoi_id(stx::facet_id id) { m_stoi_id = id; }
        void set_ho_id(stx::facet_id id) { m_ho_id = id; }

        // True when `e` is treated as a sequence variable by the facet
        // layer: neither `seq.power` nor `seq.unit`. The implementation
        // lives here so every ambient context shares the same token
        // classification.
        bool is_var(expr* e) const { return !u.str.is_power(e) && !u.str.is_unit(e); }

        // Keep keys and opaque witnesses alive across search-tree backtracking.
        expr* mk_fresh_var(char const* caller, sort* s, std::initializer_list<expr*> args) {
            parameter ps[] = { parameter(symbol("seq.fresh")), parameter(symbol(caller)) };
            expr_ref key(m.mk_app(u.get_family_id(), _OP_SEQ_SKOLEM, 2, ps,
                                 static_cast<unsigned>(args.size()), args.begin(), s), m);
            expr* result = nullptr;
            if (!m_fresh_vars.find(key, result)) {
                result = m.mk_fresh_const(caller, s);
                m_fresh_vars.insert(key, result);
                m_fresh_var_refs.push_back(key);
                m_fresh_var_refs.push_back(result);
            }
            return result;
        }

    public:
        // Return `e`'s token list - see `seq_util::str::get_concat_units`.
        // No fresh variables are introduced; every token (units, powers,
        // uninterpreted constants, or any other compound sequence-sorted
        // subterm) is exactly the term the caller passed in.
        expr_ref_vector tokenize(expr* e) {
            expr_ref_vector tokens(m);
            u.str.get_concat_units(e, tokens);
            return tokens;
        }

        // Best current lower/upper bound on the (integer/arithmetic)
        // value of `e` known to the ambient context (e.g. `str.len` of a
        // sequence term), together with the dependency justifying that
        // bound. Returns false if no bound is currently known.
        // Heuristic-only queries do not register premises or dependencies.
        virtual bool lower_bound(expr* e, rational& lo, dep_tracker_t& dep, bool track = true) = 0;
        virtual bool upper_bound(expr* e, rational& hi, dep_tracker_t& dep, bool track = true) = 0;

        // The ambient context's current concrete value for `e`, if fully
        // determined (e.g. a model value during a final check). Returns
        // false if `e`'s value is not currently pinned down.
        virtual bool current_value(expr* e, rational& v) = 0;

        // If `e` (a Boolean-sorted term) is already asserted false in the
        // ambient context, return a `dep_tracker_t` justifying that;
        // otherwise return `nullptr` (unknown / not yet decided).
        virtual dep_tracker_t literal_if_false(expr* e) = 0;

        // Ask the ambient context to add a standing disequality axiom
        // between `e1` and `e2` (e.g. to seed further theory
        // propagation) - a one-directional export back into the ambient
        // solver, mirroring `context_solver_i::add_diseq_axiom`; it has
        // no return value/dependency since it does not itself resolve
        // anything within the search tree.
        virtual void add_diseq_axiom(expr* e1, expr* e2) = 0;

        // Ask the ambient context to add a standing clause directly to
        // the ambient SMT solver.
        virtual void add_axiom(expr_ref_vector const& clause, proof* pr = nullptr) = 0;

        // Retrieve one of this node's sibling facets with its concrete
        // type. These are templates so they are only instantiated at
        // call sites that include the corresponding facet headers.
        template <typename node_t> seq::eq_facet& eq_facet(node_t& n) const { return n.template facet_as<seq::eq_facet>(eq_id()); }
        template <typename node_t> seq::deq_facet& deq_facet(node_t& n) const { return n.template facet_as<seq::deq_facet>(deq_id()); }
        template <typename node_t> seq::power_facet& power_facet(node_t& n) const { return n.template facet_as<seq::power_facet>(pow_id()); }
        template <typename node_t> seq::mem_facet& mem_facet(node_t& n) const { return n.template facet_as<seq::mem_facet>(mem_id()); }
        template <typename node_t> seq::ncontains_facet& ncontains_facet(node_t& n) const { return n.template facet_as<seq::ncontains_facet>(ncontains_id()); }
        template <typename node_t> seq::replace_all_facet& replace_all_facet(node_t& n) const { return n.template facet_as<seq::replace_all_facet>(replace_all_id()); }
        template <typename node_t> seq::solver_facet_i& solver_facet(node_t& n) const { return n.template facet_as<seq::solver_facet_i>(arith_id()); }
        template <typename node_t> bool has_solver_facet(node_t const& n) const { return n.has_facet(arith_id()); }
        template <typename node_t> seq::assumption_facet& assumption_facet(node_t& n) const { return n.template facet_as<seq::assumption_facet>(assumption_id()); }
        template <typename node_t> seq::req_facet& req_facet(node_t& n) const { return n.template facet_as<seq::req_facet>(req_id()); }
        template <typename node_t> seq::lex_facet& lex_facet(node_t& n) const { return n.template facet_as<seq::lex_facet>(lex_id()); }
        template <typename node_t> seq::stoi_facet& stoi_facet(node_t& n) const { return n.template facet_as<seq::stoi_facet>(stoi_id()); }
        template <typename node_t> seq::ho_facet& ho_facet(node_t& n) const { return n.template facet_as<seq::ho_facet>(ho_id()); }

    };

    /**
     * Lightweight, non-owning bundle of a search-tree node and its
     * ambient context, with typed accessors for sibling facets.
     *
     * As a class template, its accessors are instantiated only at call
     * sites that include the concrete facet headers, so this file can
     * keep only forward declarations.
     */
    template <typename node_t, typename dep_tracker_t>
    class ambient_ref {
        node_t& m_node;
        ambient_context_i<dep_tracker_t>& m_ac;
    public:
        ambient_ref(node_t& n, ambient_context_i<dep_tracker_t>& ac) : m_node(n), m_ac(ac) {}

        // Access to the underlying ambient context for bounds, values,
        // and other non-facet queries.
        ambient_context_i<dep_tracker_t>& context() const { return m_ac; }
        node_t& node() const { return m_node; }

        bool is_var(expr* e) const { return m_ac.is_var(e); }
        expr* mk_fresh_var(char const* caller, sort* s, std::initializer_list<expr*> args) const {
            return m_ac.mk_fresh_var(caller, s, args);
        }
        bool lower_bound(expr* e, rational& lo, dep_tracker_t& dep, bool track = true) const { return m_ac.lower_bound(e, lo, dep, track); }
        bool upper_bound(expr* e, rational& hi, dep_tracker_t& dep, bool track = true) const { return m_ac.upper_bound(e, hi, dep, track); }
        bool current_value(expr* e, rational& v) const { return m_ac.current_value(e, v); }
        dep_tracker_t literal_if_false(expr* e) const { return m_ac.literal_if_false(e); }
        dep_tracker_t add_conditional_dep(expr* e, bool external = false) const { return m_ac.add_conditional_dep(e, external); }
        void add_diseq_axiom(expr* e1, expr* e2) const { m_ac.add_diseq_axiom(e1, e2); }
        void add_axiom(expr_ref_vector const& clause, proof* pr = nullptr) const { m_ac.add_axiom(clause, pr); }
        trail_stack& trail() const { return m_ac.trail(); }
        theory_seq_params const& fparams() const { return m_ac.fparams(); }

        eq_facet& eq_facet_ref() const { return m_ac.eq_facet(m_node); }
        deq_facet& deq_facet_ref() const { return m_ac.deq_facet(m_node); }
        power_facet& power_facet_ref() const { return m_ac.power_facet(m_node); }
        mem_facet& mem_facet_ref() const { return m_ac.mem_facet(m_node); }
        ncontains_facet& ncontains_facet_ref() const { return m_ac.ncontains_facet(m_node); }
        replace_all_facet& replace_all_facet_ref() const { return m_ac.replace_all_facet(m_node); }
        solver_facet_i& solver_facet_ref() const { return m_ac.solver_facet(m_node); }
        assumption_facet& assumption_facet_ref() const { return m_ac.assumption_facet(m_node); }

        // Constraint for the sub-solver that the SMT core must adopt as well
        // (branch decisions on exponents, forced character equalities).
        void add_assumption(expr* c, dep_tracker_t dep, proof* premise = nullptr,
                            symbol const& rule = symbol("seq-assume")) const {
            solver_facet_ref().add_constraint(c, dep, premise, rule);
            assumption_facet_ref().add_assumption(c, m_ac, premise, rule, false, dep);
        }
        req_facet& req_facet_ref() const { return m_ac.req_facet(m_node); }
        lex_facet& lex_facet_ref() const { return m_ac.lex_facet(m_node); }
        stoi_facet& stoi_facet_ref() const { return m_ac.stoi_facet(m_node); }
        ho_facet& ho_facet_ref() const { return m_ac.ho_facet(m_node); }

    };

    // Trivial, always-"unknown" implementation: usable by unit tests (or
    // any facet standing alone with no live ambient SMT context) that
    // only need `is_var` (inherited, non-virtual, from `ambient_context_i`)
    // and can safely treat every bound/value query as "not currently
    // known" - never reports a false bound, only ever a possible loss of
    // precision.
    template <typename dep_tracker_t>
    class null_ambient_context : public ambient_context_i<dep_tracker_t> {
        trail_stack& m_trail;
        theory_seq_params m_params;
    public:
        null_ambient_context(ast_manager& m, seq_util& u, trail_stack& trail) : ambient_context_i<dep_tracker_t>(m, u), m_trail(trail) {}
        bool lower_bound(expr*, rational&, dep_tracker_t&, bool = true) override { return false; }
        bool upper_bound(expr*, rational&, dep_tracker_t&, bool = true) override { return false; }
        bool current_value(expr*, rational&) override { return false; }
        dep_tracker_t literal_if_false(expr*) override { return nullptr; }
        trail_stack& trail() override { return m_trail; }
        theory_seq_params const& fparams() const override { return m_params; }
        void add_diseq_axiom(expr*, expr*) override {}
        void add_axiom(expr_ref_vector const&, proof* = nullptr) override {}
    protected:
        dep_tracker_t mk_leaf_dep(unsigned) const override { return dep_tracker_t(); }
    };

} // namespace seq
