/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    arena2_certified_arith_rewriter.cpp

Abstract:

    Certified arithmetic rewriter for arena2_rewriter; a port of
    arena/certified_arith_rewriter.cpp (ARENA2_PLAN.md 19.5, N5.4). Only the namespace
    and includes differ.

--*/
#include "params/poly_rewriter_params.hpp"
#include "ast/arena2/arena2_certified_arith_rewriter.h"
#include "ast/arena/generated/Z3_Arena_Arith_Rewriter.h"
#include "ast/arena/generated/Z3_Arena_Complex_Rewriter.h"

namespace arena2 {

std::pair<br_status, symbol> certified_arith_rewriter::reduce(node_id n, node_id& result) {
    symbol rule;
    auto status = reduce_complex(n, {}, false, result, rule);
    if (status != BR_FAILED) return {status, rule};
    auto input = m_builder.input(n);
    auto plan = Z3_Arena_Arith_Rewriter_reduce(input);
    if (plan.kind == 303 && !input.left.number_valid) {
        unsigned choices = input.left.op == 2 ? input.left.arity : 1;
        if (options_stale(m_generation, m_global)) {
            poly_rewriter_params p(*m_params);
            m_som = p.som();
            m_som_blowup = p.som_blowup();
        }
        unsigned blowup = m_som_blowup;
        if (!m_som || !blowup || choices > blowup)
            return {BR_FAILED, symbol::null};
    }
    auto br = m_builder.apply(n, plan, result, rule);
    return {br, rule};
}

std::pair<br_status, symbol> certified_arith_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    symbol rule;
    auto br = reduce_complex(lhs, rhs, true, result, rule);
    return {br, rule};
}

br_status certified_arith_rewriter::reduce_complex(
    node_id source, node_id rhs, bool equality, node_id& result, symbol& rule) {
    if (!equality && (b.a.get_kind(source) != AST_APP ||
                     b.a.get_decl(source)->get_family_id() != m_family))
        return BR_FAILED;
    if (equality) {
        if (!b.arith.is_complex(b.a.get_sort(source)) || !b.arith.is_complex(b.a.get_sort(rhs)))
            return BR_FAILED;
    }
    else {
        auto kind = b.a.get_decl(source)->get_decl_kind();
        if (kind != OP_REAL_PART && kind != OP_IMAG_PART &&
            (!b.arith.is_complex(b.a.get_sort(source)) ||
             (kind != OP_ADD && kind != OP_SUB && kind != OP_MUL && kind != OP_DIV && kind != OP_UMINUS)))
            return BR_FAILED;
    }
    auto tick = [&]() { if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG); };
    auto child = [&](node_id id, unsigned i) {
        return id.index != node_id::null_index && i < b.a.num_args(id) ?
            b.a.find(b.a.arg(id, i)) : node_id{};
    };
    auto view = [&](node_id id) {
        Z3_Arena_Complex_Rewriter_node n{};
        n.id = n.arg0 = n.arg1 = node_id::null_index;
        n.kind = 3;
        if (id.index == node_id::null_index) return n;
        id = b.a.find(id);
        n.id = id.index;
        auto* s = b.a.get_sort(id);
        n.sort = s->get_id();
        n.kind = b.m.is_bool(s) ? 0 : b.arith.is_real(s) ? 1 : b.arith.is_complex(s) ? 2 : 3;
        n.arity = b.a.num_args(id);
        n.arg0 = child(id, 0).index;
        n.arg1 = child(id, 1).index;
        if (b.a.get_kind(id) != AST_APP) return n;
        auto* f = b.a.get_decl(id);
        if (f->get_family_id() != m_family) return n;
        switch (f->get_decl_kind()) {
        case OP_COMPLEX: n.op = 1; break;
        case OP_REAL_PART: n.op = 2; break;
        case OP_IMAG_PART: n.op = 3; break;
        case OP_ADD: n.op = 4; break;
        case OP_SUB: n.op = n.arity == 1 ? 9 : 5; break;
        case OP_MUL: n.op = 6; break;
        case OP_DIV: n.op = 7; break;
        case OP_UMINUS: n.op = 9; break;
        default: return n;
        }
        n.signature = f->get_num_parameters() == 0 && f->get_arity() == n.arity &&
            f->get_range() == s && n.arity <= 2;
        for (unsigned i = 0; i < n.arity && n.signature; ++i) {
            tick();
            n.signature &= f->get_domain(i) == b.a.get_sort(child(id, i));
        }
        if (n.op == 1)
            n.signature &= n.arity == 2 && b.arith.is_real(b.a.get_sort(child(id, 0))) &&
                b.arith.is_real(b.a.get_sort(child(id, 1)));
        return n;
    };
    tick();
    Z3_Arena_Complex_Rewriter_request p{};
    p.source = view(source);
    p.a = view(equality ? source : child(source, 0));
    p.b = view(equality ? rhs : child(source, 1));
    if (equality) {
        p.source.kind = 0;
        p.source.sort = b.m.mk_bool_sort()->get_id();
        p.source.op = 8;
        p.source.arity = 2;
        p.source.arg0 = p.a.id;
        p.source.arg1 = p.b.id;
        p.source.signature = true;
    }
    auto code = Z3_Arena_Complex_Rewriter_classify(p);
    if (!code) return BR_FAILED;
    auto part = [&](Z3_Arena_Complex_Rewriter_node const& n, bool imaginary) {
        if (n.kind == 1)
            return imaginary ? b.number(rational(0), b.arith.mk_real()) : node_id{n.id};
        if (n.op == 1 && n.arity == 2 && n.signature)
            return node_id{imaginary ? n.arg1 : n.arg0};
        return b.mk_arith(imaginary ? OP_IMAG_PART : OP_REAL_PART, {node_id{n.id}});
    };
    if (code == 6 || code == 7) {
        result = {code == 6 ? p.a.arg0 : p.a.arg1};
        rule = symbol("certified-complex");
        return BR_DONE;
    }
    if (code == 8) {
        auto re_a = b.mk_arith(OP_REAL_PART, {node_id{p.a.id}});
        auto re_b = b.mk_arith(OP_REAL_PART, {node_id{p.b.id}});
        auto im_a = b.mk_arith(OP_IMAG_PART, {node_id{p.a.id}});
        auto im_b = b.mk_arith(OP_IMAG_PART, {node_id{p.b.id}});
        auto real_eq = b.mk_basic(OP_EQ, {re_a, re_b});
        auto imag_eq = b.mk_basic(OP_EQ, {im_a, im_b});
        result = b.mk_basic(OP_AND, {real_eq, imag_eq});
    }
    else {
        auto ar = part(p.a, false);
        auto ai = part(p.a, true);
        node_id re, im;
        if (code == 5) {
            re = b.mk_arith(OP_UMINUS, {ar});
            im = b.mk_arith(OP_UMINUS, {ai});
        }
        else {
            auto br = part(p.b, false);
            auto bi = part(p.b, true);
            if (code == 1 || code == 2) {
                auto op = code == 1 ? OP_ADD : OP_SUB;
                re = b.mk_arith(op, {ar, br});
                im = b.mk_arith(op, {ai, bi});
            }
            else {
                auto ac = b.mk_arith(OP_MUL, {ar, br});
                auto bd = b.mk_arith(OP_MUL, {ai, bi});
                auto ad = b.mk_arith(OP_MUL, {ar, bi});
                auto bc = b.mk_arith(OP_MUL, {ai, br});
                re = b.mk_arith(code == 3 ? OP_SUB : OP_ADD, {ac, bd});
                im = code == 3 ? b.mk_arith(OP_ADD, {ad, bc}) : b.mk_arith(OP_SUB, {bc, ad});
                if (code == 4) {
                    auto cc = b.mk_arith(OP_MUL, {br, br});
                    auto dd = b.mk_arith(OP_MUL, {bi, bi});
                    auto den = b.mk_arith(OP_ADD, {cc, dd});
                    re = b.mk_arith(OP_DIV, {re, den});
                    im = b.mk_arith(OP_DIV, {im, den});
                }
            }
        }
        result = b.mk_arith(OP_COMPLEX, {re, im});
    }
    rule = symbol("certified-complex");
    return BR_REWRITE_FULL;
}

}
