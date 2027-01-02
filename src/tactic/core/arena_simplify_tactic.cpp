/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "tactic/core/arena_simplify_tactic.h"
#include "tactic/tactical.h"
#include "ast/arena/arena_rewriter.h"
#include "ast/rewriter/rewriter_types.h"
#include "ast/bv_decl_plugin.h"
#include "ast/simplifiers/solve_eqs_arena.h"
#include "ast/simplifiers/elim_unconstrained_arena.h"
#include "tactic/dependent_expr_state_tactic.h"
#include "params/arena_params.hpp"
#include "params/bool_rewriter_params.hpp"
#include <chrono>
#include <cstring>

namespace {

class arena_simplify_tactic : public tactic {
    ast_manager& m;
    params_ref params;
    scoped_ptr<arena::arena_rewriter> rewriter;
    statistics saved_statistics;
    unsigned steps = 0, kept_originals = 0, goal_reverts = 0, skipped_roots = 0, memory_declines = 0;
    // Bytes per goal node that importing the goal adds (columns, use lists, states); measured
    // at about 280 on certora QF_UFNIA (ARENA2_PLAN.md N8.2).
    static constexpr size_t import_bytes_per_node = 320;
    // ARENA2_PLAN.md 16.3 P1: wall-clock seconds per phase of the last call.
    double time_setup = 0, time_rewrite = 0, time_teardown = 0, time_guard = 0;
    // Setup split (a2t16): rewriter allocation, query use counts, batch import of the roots.
    double time_alloc = 0, time_roots = 0;
    // Nodes of e not yet marked in `final`, counted like goal::num_exprs (shared DAG nodes,
    // quantifier patterns included). With mark set, they are added to `final`; otherwise they
    // are recorded in `seen`, which is reset afterwards unless keep_seen is set.
    unsigned new_nodes(expr* e, expr_fast_mark1& final, expr_fast_mark2& seen, bool mark, bool keep_seen = false) {
        unsigned count = 0;
        ptr_buffer<expr, 64> todo;
        todo.push_back(e);
        while (!todo.empty()) {
            expr* n = todo.back();
            todo.pop_back();
            if (final.is_marked(n) || seen.is_marked(n)) continue;
            if (mark) final.mark(n); else seen.mark(n);
            ++count;
            if (is_app(n))
                for (expr* arg : *to_app(n)) todo.push_back(arg);
            else if (is_quantifier(n)) {
                quantifier* q = to_quantifier(n);
                for (unsigned k = 0; k < q->get_num_children(); ++k) todo.push_back(q->get_child(k));
            }
        }
        if (!mark && !keep_seen) seen.reset();
        return count;
    }

    // The no-expand guard exists for bit-level goals, whose bit-blasting cost grows with the
    // DAG. Arithmetic normalization (flattened sums of shared subterms) grows the DAG too,
    // but the arithmetic solver needs it: keeping originals made QF_LIA rings/slack files
    // 10x slower than legacy simplify (CoZ3 run-1595). Whether g has a bit-vector or
    // floating-point term.
    bool bit_level(goal const& g) {
        family_id bv = m.mk_family_id("bv"), fpa = m.mk_family_id("fpa");
        expr_fast_mark1 visited;
        ptr_buffer<expr, 64> todo;
        unsigned steps = 0;
        for (unsigned i = 0; i < g.size(); ++i) todo.push_back(g.form(i));
        while (!todo.empty()) {
            if (++steps % 4096 == 0) checkpoint(m);
            expr* n = todo.back();
            todo.pop_back();
            if (visited.is_marked(n)) continue;
            visited.mark(n);
            family_id f = n->get_sort()->get_family_id();
            if (f == bv || f == fpa) return true;
            if (is_app(n))
                for (expr* arg : *to_app(n)) todo.push_back(arg);
            else if (is_quantifier(n)) {
                quantifier* q = to_quantifier(n);
                for (unsigned k = 0; k < q->get_num_children(); ++k) todo.push_back(q->get_child(k));
            }
        }
        return false;
    }

    // The bit-blaster does not support bvudiv, bvsdiv, bvurem, bvsrem or bvsmod; simplify lowers
    // them to their _i forms, and callers such as the QF_BV tactic rely on that. The no-expand
    // guard must not keep an original formula that contains them (float/div2.c.3: unknown,
    // "operator bvudiv is not supported"). Likewise, a caller that sets blast_distinct relies
    // on simplify to remove distinct, which goal2sat rejects (bmc-bv/simpleWhile: unknown,
    // "operator (distinct ..) not supported"). Returns, per formula, whether it contains one.
    svector<bool> needs_lowering(goal const& g, bool& any) {
        svector<bool> result(g.size(), false);
        any = false;
        family_id bv = m.mk_family_id("bv");
        bool blast_distinct = bool_rewriter_params(params).blast_distinct();
        auto lowered = [&](expr* n) {
            if (!is_app(n)) return false;
            if (blast_distinct && m.is_distinct(n)) return true;
            if (to_app(n)->get_family_id() != bv) return false;
            switch (to_app(n)->get_decl_kind()) {
            case OP_BUDIV: case OP_BSDIV: case OP_BUREM: case OP_BSREM: case OP_BSMOD: return true;
            default: return false;
            }
        };
        // Post-order over the shared goal: visited (mark1) nodes are finished, and mark2
        // records that a finished node contains a division, so each node is processed once.
        expr_fast_mark1 visited;
        expr_fast_mark2 contains;
        ptr_buffer<expr, 64> todo;
        unsigned steps = 0;
        for (unsigned i = 0; i < g.size(); ++i) {
            todo.push_back(g.form(i));
            while (!todo.empty()) {
                if (++steps % 4096 == 0) checkpoint(m);
                expr* n = todo.back();
                if (visited.is_marked(n)) { todo.pop_back(); continue; }
                bool ready = true, has = lowered(n);
                auto visit = [&](expr* c) {
                    if (!visited.is_marked(c)) { todo.push_back(c); ready = false; }
                    else if (contains.is_marked(c)) has = true;
                };
                if (is_app(n))
                    for (expr* arg : *to_app(n)) visit(arg);
                else if (is_quantifier(n)) {
                    quantifier* q = to_quantifier(n);
                    for (unsigned k = 0; k < q->get_num_children(); ++k) visit(q->get_child(k));
                }
                if (!ready) continue;
                todo.pop_back();
                visited.mark(n);
                if (has) contains.mark(n);
            }
            result[i] = contains.is_marked(g.form(i));
            any |= result[i];
        }
        return result;
    }

    // Arena rewriting must not expand the goal. Each formula keeps its rewrite only if the
    // rewrite adds no more new nodes to the output DAG built so far than the original formula
    // would; formulas are visited in order, so shared structure counts once. A rewrite is
    // counted as the goal stores it: goal updates split conjunctions and negated disjunctions,
    // which can create negations, so the parts come from a scratch goal in the same proof mode.
    // The greedy choice bounds each step, not the total against the input's sharing; the
    // caller checks the final size.
    void choose_non_expanding(goal const& input, expr_ref_vector const& originals,
                              expr_ref_vector const& outputs, proof_ref_vector const& proofs,
                              svector<bool> const& lowering, svector<bool>& keep) {
        expr_fast_mark1 output_nodes;
        expr_fast_mark2 seen;
        for (unsigned i = 0; i < outputs.size(); ++i) {
            if (i % 1024 == 0) checkpoint(m);
            if (outputs.get(i) == originals.get(i)) {
                new_nodes(originals.get(i), output_nodes, seen, true);
                continue;
            }
            goal parts(m, input.proofs_enabled(), false, false);
            parts.assert_expr(outputs.get(i), proofs.get(i), nullptr);
            if (parts.inconsistent()) continue;
            ptr_buffer<expr> stored;
            for (unsigned k = 0; k < parts.size(); ++k) stored.push_back(parts.form(k));
            // Nodes shared between parts count once.
            unsigned rewritten = 0;
            for (expr* e : stored) rewritten += new_nodes(e, output_nodes, seen, false, true);
            seen.reset();
            unsigned original = new_nodes(originals.get(i), output_nodes, seen, false);
            keep[i] = rewritten > original && !lowering[i];
            if (keep[i]) {
                ++kept_originals;
                new_nodes(originals.get(i), output_nodes, seen, true);
            }
            else
                for (expr* e : stored) new_nodes(e, output_nodes, seen, true);
        }
    }

public:
    arena_simplify_tactic(ast_manager& m, params_ref const& p): m(m), params(p) {}
    void updt_params(params_ref const& p) override {
        params.append(p);
        if (rewriter) rewriter->updt_params(p);
    }
    void collect_param_descrs(param_descrs& r) override { arena::arena_rewriter::get_param_descrs(r); }
    void collect_statistics(statistics& st) const override {
        st.update("arena-rewriter.steps", steps);
        st.update("arena-simplify.kept-originals", kept_originals);
        st.update("arena-simplify.goal-reverts", goal_reverts);
        st.update("arena-simplify.skipped-roots", skipped_roots);
        st.update("arena-simplify.memory-declines", memory_declines);
        st.update("arena-simplify.setup-ms", 1000 * (time_alloc + time_roots + time_setup));
        st.update("arena-simplify.setup.alloc-ms", 1000 * time_alloc);
        st.update("arena-simplify.setup.roots-ms", 1000 * time_roots);
        st.update("arena-simplify.setup.import-ms", 1000 * time_setup);
        st.update("arena-simplify.rewrite-ms", 1000 * time_rewrite);
        st.update("arena-simplify.teardown-ms", 1000 * time_teardown);
        st.update("arena-simplify.guard-ms", 1000 * time_guard);
        if (rewriter) rewriter->collect_statistics(st);
        else st.copy(saved_statistics);
    }
    void reset_statistics() override {
        steps = kept_originals = goal_reverts = skipped_roots = memory_declines = 0;
        time_setup = time_rewrite = time_teardown = time_guard = time_alloc = time_roots = 0;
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
        time_setup = time_rewrite = time_teardown = time_guard = time_alloc = time_roots = 0;
        saved_statistics.reset();
        // util/stopwatch has millisecond resolution; most goals take less.
        auto phase = std::chrono::steady_clock::now();
        auto lap = [&](double& slot) {
            auto now = std::chrono::steady_clock::now();
            slot += std::chrono::duration<double>(now - phase).count();
            phase = now;
        };
        try {
            if (!rewriter) rewriter = alloc(arena::arena_rewriter, m, params);
            lap(time_alloc);
            expr_ref rewritten(m);
            proof_ref proof(m);
            unsigned size = input->size();
            expr_ref_vector originals(m);
            for (unsigned i = 0; i < size; ++i) originals.push_back(input->form(i));
            // Under arena_memory_budget, keep the goal unchanged when the arena would not fit:
            // the import is estimated, rewriting stops at the budget (N8.2).
            size_t budget = rewriter->memory_budget();
            auto decline = [&]() {
                ++memory_declines;
                cleanup();
                input->inc_depth();
                result.push_back(input.get());
            };
            if (budget != SIZE_MAX &&
                memory::get_allocation_size() + import_bytes_per_node * input->num_exprs() > budget) {
                decline();
                return;
            }
            rewriter->set_query_roots(originals.size(), originals.data());
            lap(time_roots);
            // cleanup_tactical discards the rewriter after this call. Discarding it here
            // also releases the batch with the arena, instead of first undoing every
            // update the batch kept.
            struct discard_scope {
                arena_simplify_tactic& t;
                ~discard_scope() { t.cleanup(); }
            } discard{*this};
            // The rewriter is discarded after this call, so kept work needs no undo journal.
            rewriter->begin_batch(false);
            lap(time_setup);
            if (budget != SIZE_MAX && memory::get_allocation_size() > budget) {
                decline();
                return;
            }
            expr_ref_vector outputs(m);
            proof_ref_vector proofs(m);
            bool decided = false;
            // Under the no-expand guard, a root whose rewrite only adds a node is kept as is
            // anyway (choose_non_expanding) unless the whole goal shrinks; skip rewriting it.
            bool no_expand = arena_params(params).no_expand() && bit_level(*input);
            bool skip_expanding = no_expand;
            bool any_lowering = false;
            svector<bool> lowering = skip_expanding ? needs_lowering(*input, any_lowering) : svector<bool>(size, false);
            for (unsigned i = 0; i < size && !decided; ++i) {
                checkpoint(m);
                if (skip_expanding && !lowering[i] && rewriter->expanding_root(input->form(i))) {
                    ++skipped_roots;
                    outputs.push_back(input->form(i));
                    proofs.push_back(nullptr);
                    continue;
                }
                try {
                    (*rewriter)(input->form(i), rewritten, proof);
                }
                catch (rewriter_exception& ex) {
                    if (budget == SIZE_MAX || std::strcmp(ex.what(), Z3_MAX_MEMORY_MSG) != 0) throw;
                    outputs.reset();
                    proofs.reset();
                    decline();
                    return;
                }
                checkpoint(m);
                steps += rewriter->get_num_steps();
                if (input->proofs_enabled()) proof = m.mk_modus_ponens(input->pr(i), proof);
                outputs.push_back(rewritten);
                proofs.push_back(proof);
                decided = m.is_false(rewritten);
            }
            // The outputs are ASTs: release the arena before the goal is updated and
            // measured, so its nodes and history do not add to that peak.
            lap(time_rewrite);
            cleanup();
            lap(time_teardown);
            // The goal must not grow. All rewrites are kept when the resulting goal is no
            // larger than the input; together they can decide it (elim_redundancies finds
            // complementary literals) even when single rewrites add nodes. Otherwise each
            // formula keeps its rewrite only if that does not add nodes, and if the goal still
            // grows, the input is returned unchanged. A decided goal collapses to false.
            bool guard = !decided && no_expand;
            goal_ref saved;
            unsigned before = 0;
            if (guard) {
                saved = alloc(goal, *input);
                before = input->num_exprs();
            }
            auto apply = [&](goal& g, svector<bool> const& keep) {
                for (unsigned i = 0; i < outputs.size() && !g.inconsistent(); ++i)
                    if (!keep[i]) g.update(i, outputs.get(i), proofs.get(i), g.dep(i));
                g.elim_redundancies();
                return !guard || g.inconsistent() || g.num_exprs() <= before;
            };
            svector<bool> keep(outputs.size(), false);
            goal_ref out = input;
            if (!apply(*input.get(), keep) && guard) {
                out = alloc(goal, *saved);
                choose_non_expanding(*out.get(), originals, outputs, proofs, lowering, keep);
                if (!apply(*out.get(), keep)) {
                    ++goal_reverts;
                    out = saved;
                    if (any_lowering) {
                        // Revert everything except the formulas that need lowering.
                        out = alloc(goal, *saved);
                        for (unsigned i = 0; i < keep.size(); ++i) keep[i] = !lowering[i];
                        apply(*out.get(), keep);
                    }
                }
            }
            lap(time_guard);
            out->inc_depth();
            result.push_back(out.get());
        }
        catch (rewriter_exception& ex) { throw tactic_exception(ex.what()); }
        // Internal consistency checks of the arena use std exceptions; report them as tactic
        // failures instead of letting them terminate the process.
        catch (z3_exception&) { throw; }
        catch (std::exception& ex) { throw tactic_exception(ex.what()); }
    }
};

}

tactic* mk_arena_simplify_tactic(ast_manager& m, params_ref const& p) {
    return clean(alloc(arena_simplify_tactic, m, p));
}

namespace {

// Returns the input goal unchanged when the wrapped arena transformation enlarged its shared
// DAG. The wrapped tactic updates its input in place, so the input is copied first; the copy
// keeps the input's model converter, proofs and dependencies.
class non_expanding_tactic : public tactic {
    tactic_ref m_t;
    params_ref m_params;
    unsigned m_reverts = 0;
public:
    non_expanding_tactic(tactic* t, params_ref const& p): m_t(t), m_params(p) {}
    char const* name() const override { return m_t->name(); }
    void cleanup() override { m_t->cleanup(); }
    void collect_param_descrs(param_descrs& r) override { m_t->collect_param_descrs(r); }
    tactic* translate(ast_manager& m) override { return alloc(non_expanding_tactic, m_t->translate(m), m_params); }
    void updt_params(params_ref const& p) override { m_params.append(p); m_t->updt_params(p); }
    void collect_statistics(statistics& st) const override {
        m_t->collect_statistics(st);
        st.update("arena-pipeline.goal-reverts", m_reverts);
    }
    void reset_statistics() override { m_reverts = 0; m_t->reset_statistics(); }
    void display_pipeline(params_ref const& p, tactic_display_ctx& ctx) override { m_t->display_pipeline(p, ctx); }
    void operator()(goal_ref const& in, goal_ref_buffer& result) override {
        if (!arena_params(m_params).no_expand()) {
            (*m_t)(in, result);
            return;
        }
        goal_ref original = alloc(goal, *in);
        unsigned before = in->num_exprs();
        (*m_t)(in, result);
        if (result.size() != 1 || result[0]->inconsistent() || result[0]->num_exprs() <= before)
            return;
        ++m_reverts;
        result.reset();
        result.push_back(original.get());
    }
};

}

tactic* mk_arena_pipeline_tactic(ast_manager& m, params_ref const& p) {
    return alloc(non_expanding_tactic, alloc(dependent_expr_state_tactic, m, p, mk_arena_pipeline_simplifier), p);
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
