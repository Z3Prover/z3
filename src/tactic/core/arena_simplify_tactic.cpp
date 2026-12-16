/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "tactic/core/arena_simplify_tactic.h"
#include "tactic/tactical.h"
#include "ast/arena/arena_rewriter.h"
#include "ast/rewriter/rewriter_types.h"
#include "ast/simplifiers/solve_eqs_arena.h"
#include "ast/simplifiers/elim_unconstrained_arena.h"
#include "tactic/dependent_expr_state_tactic.h"

namespace {

class arena_simplify_tactic : public tactic {
    ast_manager& m;
    params_ref params;
    scoped_ptr<arena::arena_rewriter> rewriter;
    statistics saved_statistics;
    unsigned steps = 0;
public:
    arena_simplify_tactic(ast_manager& m, params_ref const& p): m(m), params(p) {}
    void updt_params(params_ref const& p) override {
        params.append(p);
        if (rewriter) rewriter->updt_params(p);
    }
    void collect_param_descrs(param_descrs& r) override { arena::arena_rewriter::get_param_descrs(r); }
    void collect_statistics(statistics& st) const override {
        st.update("arena-rewriter.steps", steps);
        if (rewriter) rewriter->collect_statistics(st);
        else st.copy(saved_statistics);
    }
    void reset_statistics() override {
        steps = 0;
        saved_statistics.reset();
        if (rewriter) rewriter->reset_statistics();
    }
    void cleanup() override {
        if (rewriter) {
            saved_statistics.reset();
            rewriter->collect_statistics(saved_statistics);
            rewriter = nullptr;
        }
    }
    tactic* translate(ast_manager& target) override { return alloc(arena_simplify_tactic, target, params); }
    char const* name() const override { return "arena-simplify"; }
    void operator()(goal_ref const& input, goal_ref_buffer& result) override {
        tactic_report report("arena-simplify", *input);
        steps = 0;
        saved_statistics.reset();
        try {
            if (!rewriter) rewriter = alloc(arena::arena_rewriter, m, params);
            expr_ref rewritten(m);
            proof_ref proof(m);
            unsigned size = input->size();
            expr_ref_vector originals(m);
            for (unsigned i = 0; i < size; ++i) originals.push_back(input->form(i));
            rewriter->set_query_roots(originals.size(), originals.data());
            for (unsigned i = 0; i < size && !input->inconsistent(); ++i) {
                checkpoint(m);
                (*rewriter)(input->form(i), rewritten, proof);
                checkpoint(m);
                steps += rewriter->get_num_steps();
                if (input->proofs_enabled()) proof = m.mk_modus_ponens(input->pr(i), proof);
                input->update(i, rewritten, proof, input->dep(i));
            }
            input->elim_redundancies();
            input->inc_depth();
            result.push_back(input.get());
        }
        catch (rewriter_exception& ex) { throw tactic_exception(ex.what()); }
    }
};

}

tactic* mk_arena_simplify_tactic(ast_manager& m, params_ref const& p) {
    return clean(alloc(arena_simplify_tactic, m, p));
}

tactic* mk_arena_pipeline_tactic(ast_manager& m, params_ref const& p) {
    return alloc(dependent_expr_state_tactic, m, p, mk_arena_pipeline_simplifier);
}

tactic* mk_solve_eqs_arena_tactic(ast_manager& m, params_ref const& p) {
    return alloc(dependent_expr_state_tactic, m, p,
        [](ast_manager& m, params_ref const& p, dependent_expr_state& s) -> dependent_expr_simplifier* {
            return alloc(solve_eqs_arena_simplifier, m, p, s);
        });
}

tactic* mk_elim_unconstrained_arena_tactic(ast_manager& m, params_ref const& p) {
    return alloc(dependent_expr_state_tactic, m, p,
        [](ast_manager& m, params_ref const& p, dependent_expr_state& s) -> dependent_expr_simplifier* {
            return alloc(elim_unconstrained_arena, m, p, s);
        });
}
