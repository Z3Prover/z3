/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_solver_facet_i.h

Abstract:

    Abstract interface for the arithmetic (length) facet.

    Facets under `ast/seq` use this header to read and update
    branch-local arithmetic state without depending on the concrete
    `smt::solver_facet` implementation under `src/smt`.

Author:

    Nikolaj Bjorner (nbjorner) 2026
    Clemens Eisenhofer 2026
    Margus Veanes 2026

--*/
#pragma once

#include "ast/ast.h"
#include "ast/arith_decl_plugin.h"
#include "ast/seq/seq_eq_facet.h"
#include "util/stx_search_tree.h"

namespace seq {

    /**
     * Abstract interface for the arithmetic (length) facet.
     */
    class solver_facet_i : public stx::facet_i {
    public:
        explicit solver_facet_i(trail_stack& trail) : facet_i(trail) {}
        ~solver_facet_i() override = default;

        virtual arith_util& get_arith_util() = 0;
        virtual proof_manager* get_proof_manager() const { return nullptr; }

        // Exact branch-owned constraints, including inherited constraints
        // still live on the DFS trail. Do not expose backend assumption literals.
        virtual void append_proof_facts(expr_ref_vector& facts) const = 0;
        // The proofs of those constraints, and in `deps` the dependency of
        // each proof's fact.
        virtual void append_proofs(proof_ref_vector& proofs, svector<eq_tree::dep_tracker>& deps) const = 0;

        // Record one more length (or other arithmetic) constraint owned
        // by the current branch. `dep` (if non-null) is the dependency
        // justifying `c`. Returns true iff `c` was newly recorded.
        virtual bool add_constraint(expr* c, eq_tree::dep_tracker dep = nullptr, proof* premise = nullptr,
                                    symbol const& rule = symbol("seq-arith-add")) = 0;

        // Generate `len(lhs) = len(rhs)` from an eq_facet equation and
        // record it via add_constraint, tagged with `dep`. Returns true
        // iff at least one new constraint was recorded.
        virtual bool add_length_constraint(expr_ref_vector const& lhs, expr_ref_vector const& rhs,
                                           eq_tree::dep_tracker dep = nullptr, proof* premise = nullptr) = 0;

        virtual bool has_conflict() const = 0;

        // Dependency justifying the current conflict (valid iff
        // has_conflict()); may be nullptr (sound, just less precise).
        virtual eq_tree::dep_tracker conflict_dep() const = 0;

        // Query the shared incremental backend for whether `c` is
        // currently implied by the asserted constraint set, without
        // adding it permanently.
        // On l_true, `*core` (if given) justifies the implication.
        // The backend's facts are not in the unsat-cache signature, so
        // implementations count every l_true answer in
        // num_hidden_entailments() (see stx::facet_i).
        virtual lbool implies(expr* c, eq_tree::dep_tracker* core = nullptr) const = 0;
        // numeral value of `e` in the arithmetic model: the live one, or the one captured at a sat leaf
        virtual bool value(expr* e, rational& v) const = 0;
        // General value of `e` in the same model, used by terminal model completion.
        virtual bool value(expr* e, expr_ref& v) const = 0;
        // Length terms in the constraints of a sat leaf, other than those of constants, with
        // their values in the solver at that leaf. The model captured there need not have them.
        virtual obj_map<expr, rational> const* leaf_lengths() const { return nullptr; }
        // Let value() of a sat leaf answer v for the length term e.
        virtual void set_length(expr* e, rational const& v) {}
        virtual void reset_set_lengths() {}
    };

} // namespace seq
