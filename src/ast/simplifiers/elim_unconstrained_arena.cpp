/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/simplifiers/elim_unconstrained_arena.h"
#include "ast/simplifiers/unconstrained_candidate.h"
#include "ast/arena/arena_node_set.h"
#include "ast/arena/rewrite_arena.h"
#include "ast/converters/expr_inverter.h"
#include "ast/for_each_expr.h"
#include "ast/polymorphism_util.h"
#include "params/arena_params.hpp"
#include "params/smt_params_helper.hpp"

void elim_unconstrained_arena::collect_param_descrs(param_descrs& r) {
    r.insert("elim_unconstrained", CPK_BOOL, "eliminate unconstrained variables", "true");
    r.insert("arena_max_steps", CPK_UINT, "maximum arena unconstrained-variable eliminations", "10000");
    r.insert("arena_check", CPK_BOOL, "check arena live-use and version invariants", "false");
}

void elim_unconstrained_arena::collect_statistics(statistics& st) const {
    st.update("arena-elim-unconstrained", m_eliminated);
    st.update("arena-elim-unconstrained.orphaned", m_orphaned);
    st.update("arena-elim-unconstrained.candidates", m_candidates);
    st.update("arena-elim-unconstrained.nonground", m_nonground);
}

void elim_unconstrained_arena::reduce() {
    if (!smt_params_helper(m_params).elim_unconstrained() || proofs_enabled() || qhead() == qtail())
        return;
    polymorphism::util poly(m);
    for (unsigned i = qhead(); i < qtail(); ++i) {
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (m.has_type_vars() && poly.has_type_vars(m_fmls[i].fml()))
            return;
    }

    m_fmls.freeze_suffix();
    arena_params params(m_params);
    arena::rewrite_arena a(m);
    arena::rewrite_arena_bridge bridge(a);
    // A constant under a binder is not unconstrained: instantiation can create further
    // occurrences. Disable it, everywhere, if it occurs in a binder's body, patterns or
    // no-patterns. Constants that occur only outside every binder stay candidates.
    expr_mark disabled, bound, outer;
    ptr_buffer<expr> todo_bound;
    auto push_children = [&](quantifier* q) {
        todo_bound.push_back(q->get_expr());
        for (unsigned k = 0; k < q->get_num_patterns(); ++k) todo_bound.push_back(q->get_pattern(k));
        for (unsigned k = 0; k < q->get_num_no_patterns(); ++k) todo_bound.push_back(q->get_no_pattern(k));
    };
    auto disable_bound = [&](quantifier* q) {
        push_children(q);
        while (!todo_bound.empty()) {
            expr* e = todo_bound.back();
            todo_bound.pop_back();
            if (bound.is_marked(e)) continue;
            bound.mark(e);
            if (is_uninterp_const(e)) disabled.mark(e);
            if (is_app(e)) for (expr* arg : *to_app(e)) todo_bound.push_back(arg);
            else if (is_quantifier(e)) push_children(to_quantifier(e));
        }
    };
    unsigned_vector roots;
    for (unsigned i = qhead(); i < qtail(); ++i) {
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        expr_ref f(m_fmls[i].fml(), m);
        roots.push_back(a.add_root(bridge.import_expr(f)));
        if (!has_quantifiers(f)) continue;
        ptr_buffer<expr> todo;
        todo.push_back(f);
        while (!todo.empty()) {
            expr* e = todo.back();
            todo.pop_back();
            if (outer.is_marked(e)) continue;
            outer.mark(e);
            if (is_quantifier(e)) disable_bound(to_quantifier(e));
            else if (is_app(e)) for (expr* arg : *to_app(e)) todo.push_back(arg);
        }
    }

    using node_id = arena::rewrite_arena::node_id;
    auto is_variable = [&](node_id n) {
        return !a.is_replaced(n) && a.get_kind(n) == AST_APP && !a.num_args(n) &&
            is_unconstrained_candidate(a.get_decl(n)) && !m_fmls.frozen(a.get_decl(n)) &&
            !disabled.is_marked(m.mk_const(a.get_decl(n)));
    };
    std::function<bool(expr*)> is_var = [&](expr* e) {
        if (!is_uninterp_const(e)) return false;
        auto n = a.find_app(to_app(e)->get_decl(), 0, nullptr);
        return n != node_id{} && is_variable(n) && a.query_uses(n) == 1;
    };
    expr_inverter inverter(m);
    inverter.set_is_var(is_var);
    generic_model_converter_ref converter = alloc(generic_model_converter, m, name());
    vector<node_id> todo;
    arena::node_set queued, dead;
    auto enqueue = [&](node_id n) {
        if (is_variable(n) && a.query_uses(n) == 1 && !queued.contains(n)) {
            queued.insert(n);
            todo.push_back(n);
        }
    };
    // Seed in the legacy rewriter's order: assertions in order, parents in post-order, a
    // parent's arguments left to right.
    {
        expr_mark visited;
        ptr_buffer<expr> stack;
        svector<bool> expanded;
        for (unsigned i = qhead(); i < qtail(); ++i) {
            stack.push_back(m_fmls[i].fml());
            expanded.push_back(false);
            while (!stack.empty()) {
                if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                expr* e = stack.back();
                if (!expanded.back()) {
                    expanded.back() = true;
                    if (visited.is_marked(e) || !is_app(e)) {
                        stack.pop_back(); expanded.pop_back();
                        continue;
                    }
                    visited.mark(e);
                    auto* ap = to_app(e);
                    for (unsigned k = ap->get_num_args(); k-- > 0;) {
                        stack.push_back(ap->get_arg(k));
                        expanded.push_back(false);
                    }
                    continue;
                }
                stack.pop_back(); expanded.pop_back();
                for (expr* arg : *to_app(e))
                    if (is_uninterp_const(arg)) {
                        auto n = a.find_app(to_app(arg)->get_decl(), 0, nullptr);
                        if (n != node_id{}) enqueue(n);
                    }
            }
        }
    }
    for (auto n : a.query_nodes()) enqueue(n);
    unsigned steps = 0;
    vector<node_id> changes;
    // First in, first out: candidates are inverted, and fresh constants created, in query
    // order as by the legacy pass. Their creation order decides the bit-blaster's variable
    // order; the reverse order measurably slowed the SAT search on spear/samba.
    for (unsigned head = 0; head < todo.size(); ++head) {
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = todo[head];
        queued.erase(n);
        if (!is_variable(n) || a.query_uses(n) != 1) continue;
        node_id parent;
        for (auto use : a.uses(n)) {
            if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (!a.is_replaced(use.parent) && a.query_uses(use.parent)) {
                parent = use.parent;
                break;
            }
        }
        if (parent == node_id{} || a.get_kind(parent) != AST_APP ||
            is_decl_of(a.get_decl(parent), pattern_family_id, OP_PATTERN)) continue;
        ++m_candidates;
        expr_ref_vector args(m);
        for (unsigned j = 0; j < a.num_args(parent); ++j)
            args.push_back(bridge.export_expr(a.arg(parent, j)));
        // Like the legacy pass, invert only ground parents: a quantifier argument is not ground.
        if (!all_of(args, [&](expr* arg) { return is_ground(arg); })) {
            ++m_nonground;
            continue;
        }
        generic_model_converter_ref attempt = alloc(generic_model_converter, m, name());
        inverter.set_model_converter(attempt.get());
        expr_ref result(m);
        if (!inverter(a.get_decl(parent), args.size(), args.data(), result)) continue;
        if (steps == params.max_steps()) throw rewriter_exception(Z3_MAX_STEPS_MSG);
        auto mark = a.mark();
        auto target = bridge.import_expr(result);
        if (a.find(parent) == a.find(target)) continue;
        a.eliminate(parent, target);
        ++steps;
        ++m_eliminated;
        for (auto const& entry : attempt->entries()) {
            if (entry.m_instruction == generic_model_converter::instruction::HIDE)
                converter->hide(entry.m_f);
            else
                converter->add(entry.m_f, entry.m_def);
        }
        a.query_changes(mark, changes);
        for (auto changed : changes) {
            if (a.is_replaced(changed)) continue;
            if (!a.query_uses(changed) && !dead.contains(changed)) {
                dead.insert(changed);
                ++m_orphaned;
            }
            enqueue(changed);
        }
        if (params.check() && !a.check_query_state())
            throw default_exception("invalid arena elimination query state");
    }
    if (!steps) return;
    expr_ref_vector output(m);
    vector<dependent_expr> removed;
    for (unsigned j = 0; j < roots.size(); ++j) {
        output.push_back(bridge.export_expr(a.root(roots[j])));
        if (output.back() != m_fmls[qhead() + j].fml())
            removed.push_back(m_fmls[qhead() + j]);
    }
    if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
    m_fmls.model_trail().push(*converter, removed);
    for (unsigned j = 0; j < roots.size(); ++j) {
        auto const& old = m_fmls[qhead() + j];
        if (output.get(j) != old.fml())
            m_fmls.update(qhead() + j, dependent_expr(m, output.get(j), nullptr, old.dep()));
    }
}
