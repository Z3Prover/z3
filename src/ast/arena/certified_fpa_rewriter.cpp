/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "ast/arena/certified_fpa_rewriter.h"
#include "ast/arena/generated/Z3_Arena_FloatingPoint_Rewriter.h"

namespace arena {
br_status certified_fpa_rewriter::rewrite(node_id lhs, node_id rhs, bool equality,
                                          node_id& result, symbol& rule) {
    auto kind = [&](sort* s) {
        return u.is_float(s) ? 1u : u.is_rm(s) ? 2u : b.m.is_bool(s) ? 3u : 0u;
    };
    if (equality) {
        auto* s = b.a.get_sort(lhs);
        if ((!u.is_float(s) && !u.is_rm(s)) || b.a.get_sort(rhs) != s) return BR_FAILED;
    }
    else if (b.a.get_kind(lhs) != AST_APP ||
             b.a.get_decl(lhs)->get_family_id() != get_family_id()) return BR_FAILED;
    auto describe = [&](node_id id) {
        Z3_Arena_FloatingPoint_Rewriter_node n{};
        n.id = 0xffffffffu;
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (id == node_id{}) return n;
        id = b.a.find(id);
        auto* s = b.a.get_sort(id);
        n.id = id.index;
        n.sort = s->get_id();
        n.kind = kind(s);
        if (u.is_float(s)) {
            n.ebits = u.get_ebits(s);
            n.sbits = u.get_sbits(s);
        }
        if (b.a.get_kind(id) != AST_APP) return n;
        auto* f = b.a.get_decl(id);
        if (f->get_family_id() != get_family_id() &&
            f->get_family_id() != b.m.get_basic_family_id()) return n;
        auto args = b.args_view(id);
        if (args.size() > 2) return n;
        n.arity = args.size();
        n.parameters = f->get_num_parameters();
        if (f->get_arity() != args.size()) return n;
        for (unsigned i = 0; i < args.size(); ++i)
            if (f->get_domain(i) != b.a.get_sort(args[i])) return n;
        if (!args.empty()) {
            n.arg0 = b.a.find(args[0]).index;
            n.domain = b.a.get_sort(args[0])->get_id();
            n.domain_kind = kind(b.a.get_sort(args[0]));
        }
        if (args.size() > 1) n.arg1 = b.a.find(args[1]).index;
        if (f->get_family_id() == b.m.get_basic_family_id() && !n.parameters) {
            switch (f->get_decl_kind()) {
            case OP_EQ: n.op = 7; break;
            case OP_TRUE: n.op = 8; break;
            case OP_FALSE: n.op = 9; break;
            default: break;
            }
            return n;
        }
        if (f->get_family_id() != get_family_id()) return n;
        if (args.empty() && u.is_float(s)) {
            switch (f->get_decl_kind()) {
            case OP_FPA_NAN: n.op = 900; break;
            case OP_FPA_PLUS_INF: n.op = 901; break;
            case OP_FPA_MINUS_INF: n.op = 902; break;
            case OP_FPA_PLUS_ZERO: n.op = 903; break;
            case OP_FPA_MINUS_ZERO: n.op = 904; break;
            case OP_FPA_NUM:
                if (f->get_num_parameters() == 1 && f->get_parameter(0).is_external()) {
                    auto const& value = u.plugin().get_value(f->get_parameter(0).get_ext_id());
                    auto& fm = u.fm();
                    if (fm.is_nan(value)) n.op = 900;
                    else if (fm.is_pinf(value)) n.op = 901;
                    else if (fm.is_ninf(value)) n.op = 902;
                    else if (fm.is_pzero(value)) n.op = 903;
                    else if (fm.is_nzero(value)) n.op = 904;
                }
                break;
            default: break;
            }
            if (n.op) n.parameters = 0;
            return n;
        }
        if (n.parameters) return n;
        switch (f->get_decl_kind()) {
        case OP_FPA_NEG: n.op = 905; break;
        case OP_FPA_ABS: n.op = 906; break;
        case OP_FPA_LT: n.op = 907; break;
        case OP_FPA_LE: n.op = 908; break;
        case OP_FPA_GT: n.op = 909; break;
        case OP_FPA_GE: n.op = 910; break;
        case OP_FPA_EQ: n.op = 911; break;
        case OP_FPA_IS_NAN: n.op = 912; break;
        case OP_FPA_IS_INF: n.op = 913; break;
        case OP_FPA_IS_ZERO: n.op = 914; break;
        case OP_FPA_IS_NORMAL: n.op = 915; break;
        case OP_FPA_IS_SUBNORMAL: n.op = 916; break;
        case OP_FPA_IS_NEGATIVE: n.op = 917; break;
        case OP_FPA_IS_POSITIVE: n.op = 918; break;
        case OP_FPA_MIN: n.op = 919; break;
        case OP_FPA_MAX: n.op = 920; break;
        case OP_FPA_RM_NEAREST_TIES_TO_EVEN: n.op = 921; n.mode = 0; break;
        case OP_FPA_RM_NEAREST_TIES_TO_AWAY: n.op = 921; n.mode = 1; break;
        case OP_FPA_RM_TOWARD_POSITIVE: n.op = 921; n.mode = 2; break;
        case OP_FPA_RM_TOWARD_NEGATIVE: n.op = 921; n.mode = 3; break;
        case OP_FPA_RM_TOWARD_ZERO: n.op = 921; n.mode = 4; break;
        default: break;
        }
        return n;
    };
    auto mark = b.a.mark();
    try {
        auto source = equality ? b.mk_basic(OP_EQ, {lhs, rhs}) : lhs;
        Z3_Arena_FloatingPoint_Rewriter_request p{};
        p.source = describe(source);
        if (p.source.op != 7 && (p.source.op < 905 || p.source.op > 920)) {
            b.a.rollback(mark);
            return BR_FAILED;
        }
        auto args = b.args_view(source);
        auto a = args.empty() ? node_id{} : args[0];
        p.a = describe(a);
        p.b = describe(args.size() > 1 ? args[1] : node_id{});
        p.inner = describe(a != node_id{} && b.a.get_kind(a) == AST_APP && b.a.num_args(a) ?
                           b.a.arg(a, 0) : node_id{});
        auto status = equality ? native.reduce_eq(lhs, rhs, result) : native.reduce(lhs, result);
        if (status != BR_FAILED && !b.equal(source, result)) {
            p.target = describe(result);
            if (Z3_Arena_FloatingPoint_Rewriter_classify(p)) {
                rule = equality ? symbol("=") : b.a.get_decl(lhs)->get_name();
                return status;
            }
        }
        b.a.rollback(mark);
        return BR_FAILED;
    }
    catch (...) {
        b.a.rollback(mark);
        throw;
    }
}
}
