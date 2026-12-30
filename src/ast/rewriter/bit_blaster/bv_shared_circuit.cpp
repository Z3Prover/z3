/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/rewriter/bit_blaster/bv_shared_circuit.h"
#include "ast/rewriter/bit_blaster/bit_blaster_rewriter.h"
#include "ast/arena/arena_bv_sharing.h"
#include <initializer_list>

namespace bv {
bool cheap_circuit_operator(ast_manager& m, bv_util const& bv, expr* t) {
    if (!is_app(t) || (!m.is_bool(t) && !bv.is_bv(t))) return false;
    auto* a = to_app(t);
    for (expr* arg : *a)
        if (!m.is_bool(arg) && !bv.is_bv(arg)) return false;
    if (a->get_family_id() == m.get_basic_family_id()) return true;
    if (a->get_family_id() != bv.get_fid()) return false;
    switch (a->get_decl_kind()) {
    case OP_BV_NUM:
    case OP_BADD: case OP_BSUB: case OP_BNEG: case OP_BNOT:
    case OP_BAND: case OP_BOR: case OP_BXOR: case OP_BNAND: case OP_BNOR: case OP_BXNOR:
    case OP_EXTRACT: case OP_CONCAT: case OP_ZERO_EXT: case OP_SIGN_EXT: case OP_REPEAT:
    case OP_ROTATE_LEFT: case OP_ROTATE_RIGHT:
    case OP_ULEQ: case OP_SLEQ: case OP_UGEQ: case OP_SGEQ:
    case OP_ULT: case OP_SLT: case OP_UGT: case OP_SGT:
    case OP_BIT2BOOL: case OP_BREDOR: case OP_BREDAND: case OP_BCOMP:
        return true;
    case OP_BMUL:
        return a->get_num_args() == 2 && (bv.is_numeral(a->get_arg(0)) || bv.is_numeral(a->get_arg(1)));
    case OP_BSHL: case OP_BLSHR: case OP_BASHR:
        return bv.is_numeral(a->get_arg(1));
    default:
        return false;
    }
}

// Counts the gates reachable from each group's outputs. The groups share one bit-blaster and
// wire map, so common circuitry is blasted once; each group gets its own sharing pass. As with
// separate calls, counts can vary slightly with expression ids, which order gate arguments.
static void group_gates(ast_manager& m, std::initializer_list<expr_ref_vector const*> groups, unsigned* counts) {
    bv_util bv(m);
    params_ref blast_params;
    blast_params.set_bool("blast_reuse_fallback", true);
    bit_blaster_rewriter bb(m, blast_params);
    expr_ref r1(m), r2(m);
    proof_ref pr(m);
    expr_ref_vector bits(m);
    expr_ref_vector pinned(m);
    obj_map<expr, expr*> wires;
    auto resolve_wires = [&](expr* root) {
        ptr_vector<expr> todo;
        todo.push_back(root);
        while (!todo.empty()) {
            if (!m.inc()) throw default_exception(Z3_CANCELED_MSG);
            expr* e = todo.back();
            if (wires.contains(e)) { todo.pop_back(); continue; }
            if (!is_app(e)) { wires.insert(e, e); todo.pop_back(); continue; }
            auto* a = to_app(e);
            // Blasted goals from older pipelines can still contain bit2bool over mkbv.
            if (a->get_family_id() == bv.get_fid() && a->get_decl_kind() == OP_BIT2BOOL &&
                bv.is_mkbv(a->get_arg(0))) {
                expr* bit = to_app(a->get_arg(0))->get_arg(a->get_decl()->get_parameter(0).get_int());
                if (!wires.contains(bit)) todo.push_back(bit);
                else { wires.insert(e, wires[bit]); todo.pop_back(); }
                continue;
            }
            bool pending = false;
            for (expr* arg : *a)
                if (!wires.contains(arg)) { todo.push_back(arg); pending = true; }
            if (pending) continue;
            ptr_buffer<expr> args;
            bool changed = false;
            for (expr* arg : *a) { args.push_back(wires[arg]); changed |= wires[arg] != arg; }
            expr* result = changed ? m.mk_app(a->get_decl(), args.size(), args.data()) : e;
            pinned.push_back(result);
            wires.insert(e, result);
            todo.pop_back();
        }
        return wires[root];
    };
    unsigned group = 0;
    for (auto const* outs_ptr : groups) {
        auto const& outs = *outs_ptr;
        bits.reset();
        // AC sharing remembers earlier pairs, so each group gets a fresh pass.
        maximize_bv_sharing_rw ms(m);
        // One sharing pass over all outputs: per-output calls would re-import the shared cone
        // each time. A fresh uninterpreted predicate collects them; sharing does not target it.
        expr_ref_vector shared(m);
        if (outs.size() > 1) {
            ptr_buffer<sort> domain;
            for (expr* r : outs) domain.push_back(r->get_sort());
            func_decl_ref collect(m.mk_fresh_func_decl("circuit.outputs", "", domain.size(), domain.data(), m.mk_bool_sort()), m);
            ms(m.mk_app(collect, outs.size(), outs.data()), r1, pr);
            SASSERT(is_app(r1) && to_app(r1)->get_decl() == collect);
            shared.append(to_app(r1)->get_num_args(), to_app(r1)->get_args());
        }
        else for (expr* r : outs) { ms(r, r1, pr); shared.push_back(r1); }
        for (expr* r : shared) {
            bb(r, r2, pr);
            pinned.push_back(r2);
            if (bv.is_mkbv(r2))
                for (expr* bit : *to_app(r2.get())) bits.push_back(resolve_wires(bit));
            else bits.push_back(resolve_wires(r2));
        }
        ast_mark visited;
        ptr_vector<expr> todo;
        for (expr* bit : bits) todo.push_back(bit);
        unsigned gates = 0;
        while (!todo.empty()) {
            if (!m.inc()) throw default_exception(Z3_CANCELED_MSG);
            expr* e = todo.back(); todo.pop_back();
            if (visited.is_marked(e) || !is_app(e)) continue;
            visited.mark(e, true);
            if (!to_app(e)->get_num_args()) continue;
            if (m.is_bool(e) && !m.is_not(e)) ++gates;
            for (expr* arg : *to_app(e)) todo.push_back(arg);
        }
        counts[group++] = gates;
    }
}

unsigned shared_circuit_gates(ast_manager& m, expr_ref_vector const& outs) {
    unsigned gates = 0;
    group_gates(m, {&outs}, &gates);
    return gates;
}

std::pair<unsigned, unsigned> shared_circuit_gates(ast_manager& m, expr_ref_vector const& a, expr_ref_vector const& b) {
    unsigned gates[2] = {0, 0};
    group_gates(m, {&a, &b}, gates);
    return {gates[0], gates[1]};
}
}
