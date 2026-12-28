/*++
Copyright (c) 2026 Microsoft Corporation
--*/
// Z3_ARENA_UNIT_ARENA2 builds this harness against arena2 (ARENA2_PLAN.md 19.4 3b, N6);
// the emitted DAGs, tags and artifact formats are the same for both engines.
#ifdef Z3_ARENA_UNIT_ARENA2
#include "ast/arena2/arena2_rewriter.h"
#include "ast/arena2/arena2_certified_basic_rewriter.h"
#include "ast/arena2/arena2_certified_arith_rewriter.h"
#include "ast/arena2/arena2_certified_bv_rewriter.h"
#include "ast/arena2/arena2_certified_seq_rewriter.h"
#include "ast/arena2/arena2_certified_finite_set_rewriter.h"
#include "ast/arena2/arena2_certified_fpa_rewriter.h"
#include "ast/arena2/arena2_certified_array_rewriter.h"
#include "ast/arena2/rewrite_arena2.h"
namespace arena_engine = arena2;
#else
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/certified_arith_rewriter.h"
#include "ast/arena/certified_bv_rewriter.h"
#include "ast/arena/certified_seq_rewriter.h"
#include "ast/arena/certified_finite_set_rewriter.h"
#include "ast/arena/certified_fpa_rewriter.h"
#include "ast/arena/certified_array_rewriter.h"
#include "ast/arena/rewrite_arena_bridge.h"
namespace arena_engine = arena;
#endif
#include "ast/ast_smt2_pp.h"
#include "ast/array_decl_plugin.h"
#include "ast/finite_set_decl_plugin.h"
#include "ast/ff_decl_plugin.h"
#include "ast/fpa_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/seq_decl_plugin.h"
#include "ast/pb_decl_plugin.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/dl_decl_plugin.h"
#include "ast/proofs/proof_checker.h"
#include "ast/reg_decl_plugins.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/rewriter/arith_rewriter.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "math/polynomial/algebraic_numbers.h"
#include "parsers/smt2/smt2parser.h"
#include "native_bv.h"
#include "native_seq.h"
#include "native_theories.h"
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <algorithm>

namespace {
std::string quote(std::string const& s) {
    std::ostringstream out;
    out << std::quoted(s);
    return out.str();
}

std::string normal_form_key(ast_manager& m, expr* e, bool allow_ac = true) {
    std::ostringstream key;
    if (is_var(e)) {
        key << "v" << to_var(e)->get_idx() << ':' << e->get_sort()->get_id();
        return key.str();
    }
    if (is_quantifier(e)) {
        auto* q = to_quantifier(e);
        key << "q" << q->get_kind() << ':';
        for (unsigned j = 0; j < q->get_num_decls(); ++j) key << q->get_decl_sort(j)->get_id() << ',';
        key << normal_form_key(m, q->get_expr(), allow_ac);
        return key.str();
    }
    auto* a = to_app(e);
    auto* d = a->get_decl();
    auto k = d->get_decl_kind();
    arith_util arith(m);
    bv_util bv(m);
    bool arithmetic_ac = d->get_family_id() == arith.get_family_id() && (k == OP_ADD || k == OP_MUL);
    bool bv_ac = d->get_family_id() == bv.get_family_id() &&
        (k == OP_BADD || k == OP_BMUL || k == OP_BAND || k == OP_BOR || k == OP_BXOR);
    bool ac = allow_ac && (arithmetic_ac || bv_ac || (d->is_associative() && d->is_commutative()));
    bool commutative = allow_ac && (ac || d->is_commutative() || m.is_eq(e));
    std::vector<std::string> args;
    ptr_vector<expr> todo;
    for (expr* arg : *a) todo.push_back(arg);
    while (!todo.empty()) {
        expr* arg = todo.back(); todo.pop_back();
        if (ac && is_app(arg) && to_app(arg)->get_family_id() == d->get_family_id() &&
            to_app(arg)->get_decl_kind() == k && arg->get_sort() == e->get_sort())
            for (expr* child : *to_app(arg)) todo.push_back(child);
        else args.push_back(normal_form_key(m, arg, allow_ac));
    }
    if (commutative) std::sort(args.begin(), args.end());
    else std::reverse(args.begin(), args.end());
    if (ac) key << "ac" << d->get_family_id() << ':' << k << ':' << e->get_sort()->get_id();
    else key << "d" << d->get_id();
    key << '(';
    for (auto const& arg : args) key << arg.size() << ':' << arg;
    key << ')';
    return key.str();
}

struct exporter {
    ast_manager& m;
    std::ostream& out;
    arith_util arith;
    bv_util bv;
    array_util arrays;
    finite_set_util sets;
    ff_util fields;
    seq_util seq;
    pb_util pb;
    datatype_util datatypes;
    datalog::dl_decl_util domains;
    fpa_util floats;
    expr_ref_vector expanded_literals;
    std::set<unsigned> expressions, proofs;
    exporter(ast_manager& m, std::ostream& out): m(m), out(out), arith(m), bv(m), arrays(m), sets(m), fields(m), seq(m), pb(m), datatypes(m), domains(m), floats(m), expanded_literals(m) {}

    bool datatype_shape(sort* s, unsigned& first, int& second) {
        if (!datatypes.is_datatype(s)) return false;
        auto const& constructors = *datatypes.get_datatype_constructors(s);
        if (constructors.empty() || constructors.size() > 2) return false;
        for (auto* constructor : constructors) {
            if (constructor->get_arity() > 2) return false;
            for (sort* field : *constructor)
                if (!arith.is_int(field)) return false;
        }
        first = constructors[0]->get_arity();
        second = constructors.size() == 1 ? -1 : static_cast<int>(constructors[1]->get_arity());
        return true;
    }

    std::string sort_text(sort* s) {
        if (m.is_bool(s)) return "(SortApp BoolSymbol [])";
        if (arith.is_int(s)) return "(SortApp IntSymbol [])";
        if (arith.is_real(s)) return "(SortApp RealSymbol [])";
        if (arith.is_complex(s)) return "(SortApp (ExtensionSymbol 1100 0) [])";
        if (bv.is_bv_sort(s)) return "(SortApp (BvSymbol " + std::to_string(bv.get_bv_size(s)) + ") [])";
        if (fields.is_ff(s))
            return "(SortApp (FiniteFieldSymbol " + fields.modulus(s).to_string() + ") [])";
        if (domains.is_finite_sort(s)) {
            auto size = domains.try_get_size(s);
            if (size && *size > 0)
                return "(SortApp (ExtensionSymbol 940 " + std::to_string(*size) +
                    ") [(BaseSort " + quote("finite-domain!" + std::to_string(s->get_id())) + ")])";
        }
        if (floats.is_float(s))
            return "(SortApp (FloatSymbol " + std::to_string(floats.get_ebits(s)) +
                " " + std::to_string(floats.get_sbits(s)) + ") [])";
        if (floats.is_rm(s)) return "(SortApp RoundingModeSymbol [])";
        sort* element = nullptr;
        if (sets.is_finite_set(s, element))
            return "(SortApp FiniteSetSymbol [" + sort_text(element) + "])";
        if (seq.is_char(s)) return "(SortApp CharSymbol [])";
        if (seq.is_seq(s) || seq.is_re(s))
            return "(SortApp " + std::string(seq.is_seq(s) ? "SeqSymbol" : "ReSymbol") +
                " [" + sort_text(to_sort(s->get_parameter(0).get_ast())) + "])";
        if (arrays.is_array(s)) {
            std::string result = "(ArraySort [";
            for (unsigned i = 0; i < get_array_arity(s); ++i) {
                if (i) result += "; ";
                result += sort_text(get_array_domain(s, i));
            }
            return result + "] " + sort_text(get_array_range(s)) + ")";
        }
        unsigned first;
        int second;
        if (datatype_shape(s, first, second)) {
            auto descriptor = [&](unsigned index, unsigned arity) {
                std::string result = "(SortApp (ExtensionSymbol 600 " + std::to_string(index) + ") [";
                for (unsigned i = 0; i < arity; ++i) {
                    if (i) result += "; ";
                    result += "(SortApp IntSymbol [])";
                }
                return result + "])";
            };
            std::string result = "(SortApp (DatatypeSymbol " + std::to_string(s->get_id()) + ") [" + descriptor(0, first);
            if (second >= 0) result += "; " + descriptor(1, static_cast<unsigned>(second));
            return result + "])";
        }
        return "(BaseSort " + quote("sort!" + std::to_string(s->get_id())) + ")";
    }

    unsigned datatype_tag(app* a, std::vector<std::string>& params) {
        auto* f = a->get_decl();
        auto kind = f->get_decl_kind();
        if (kind != OP_DT_CONSTRUCTOR && kind != OP_DT_RECOGNISER && kind != OP_DT_IS &&
            kind != OP_DT_ACCESSOR && kind != OP_DT_UPDATE_FIELD)
            return 0;
        if (f->get_arity() != a->get_num_args()) return 0;
        for (unsigned i = 0; i < a->get_num_args(); ++i)
            if (f->get_domain(i) != a->get_arg(i)->get_sort()) return 0;
        bool construct = kind == OP_DT_CONSTRUCTOR;
        if (!construct && f->get_arity() != (kind == OP_DT_UPDATE_FIELD ? 2u : 1u)) return 0;
        sort* s = construct ? f->get_range() : f->get_domain(0);
        unsigned first;
        int second;
        if (!datatype_shape(s, first, second)) return 0;
        auto const& constructors = *datatypes.get_datatype_constructors(s);
        for (unsigned c = 0; c < constructors.size(); ++c) {
            auto* constructor = constructors[c];
            unsigned tag = 0, field = 0;
            if (construct && f == constructor) tag = 800;
            else if (kind == OP_DT_RECOGNISER && f == datatypes.get_constructor_recognizer(constructor) &&
                     m.is_bool(f->get_range())) tag = 801;
            else if (kind == OP_DT_IS && f == datatypes.get_constructor_is(constructor) &&
                     m.is_bool(f->get_range())) tag = 802;
            else if (kind == OP_DT_ACCESSOR || kind == OP_DT_UPDATE_FIELD) {
                auto const& accessors = *datatypes.get_constructor_accessors(constructor);
                for (unsigned i = 0; i < accessors.size(); ++i) {
                    if (kind == OP_DT_ACCESSOR && f == accessors[i]) { tag = 803; field = i; }
                    else if (kind == OP_DT_UPDATE_FIELD && f->get_num_parameters() == 1 &&
                             f->get_parameter(0).is_ast() && f->get_parameter(0).get_ast() == accessors[i] &&
                             f->get_domain(1) == accessors[i]->get_range() && f->get_range() == s) {
                        tag = 804;
                        field = i;
                    }
                }
            }
            if (tag) {
                params = {std::to_string(c), std::to_string(field)};
                return tag;
            }
        }
        return 0;
    }

    bool boolean_array(sort* s) {
        return arrays.is_array(s) && get_array_arity(s) == 1 &&
            arith.is_int(get_array_domain(s, 0)) && m.is_bool(get_array_range(s));
    }

    bool integer_array(sort* s) {
        return arrays.is_array(s) && get_array_arity(s) == 1 &&
            arith.is_int(get_array_domain(s, 0)) && arith.is_int(get_array_range(s));
    }

    bool integer_function(func_decl* f) {
        if (f->get_family_id() != null_family_id || f->get_num_parameters() != 0 ||
            !arith.is_int(f->get_range()) || f->get_arity() == 0 || f->get_arity() > 2)
            return false;
        for (unsigned i = 0; i < f->get_arity(); ++i)
            if (!arith.is_int(f->get_domain(i))) return false;
        return true;
    }

    unsigned integer_array_tag(app* a, std::vector<std::string>& params) {
        auto* f = a->get_decl();
        unsigned count = a->get_num_args();
        auto kind = f->get_decl_kind();
        if ((kind != OP_ARRAY_MAP && kind != OP_AS_ARRAY) || !integer_array(f->get_range()) ||
            f->get_arity() != count || f->get_num_parameters() != 1 ||
            !f->get_parameter(0).is_ast() || !is_func_decl(f->get_parameter(0).get_ast()))
            return 0;
        auto* mapped = to_func_decl(f->get_parameter(0).get_ast());
        if (!integer_function(mapped)) return 0;
        if (kind == OP_AS_ARRAY) {
            if (count != 0 || mapped->get_arity() != 1) return 0;
        }
        else {
            if (count != mapped->get_arity()) return 0;
            for (unsigned i = 0; i < count; ++i)
                if (!integer_array(f->get_domain(i)) ||
                    a->get_arg(i)->get_sort() != f->get_domain(i)) return 0;
        }
        params = {std::to_string(mapped->get_id())};
        return kind == OP_ARRAY_MAP ? 706 : 707;
    }

    unsigned boolean_array_tag(app* a) {
        auto* f = a->get_decl();
        unsigned count = a->get_num_args();
        auto kind = f->get_decl_kind();
        if (kind == OP_SET_UNION) {
            if (count == 0 || count > 4 || f->get_arity() != 2 || !f->is_associative() ||
                !boolean_array(f->get_range()) || f->get_domain(0) != f->get_range() ||
                f->get_domain(1) != f->get_range() || f->get_num_parameters() != 1 ||
                !f->get_parameter(0).is_ast() || f->get_parameter(0).get_ast() != f->get_range())
                return 0;
            for (expr* arg : *a)
                if (arg->get_sort() != f->get_range()) return 0;
            return 703;
        }
        if (f->get_arity() != count) return 0;
        for (unsigned i = 0; i < count; ++i)
            if (!boolean_array(a->get_arg(i)->get_sort()) ||
                f->get_domain(i) != a->get_arg(i)->get_sort()) return 0;
        if (kind == OP_SET_SUBSET)
            return count == 2 && f->get_num_parameters() == 0 && m.is_bool(f->get_range()) ? 705 : 0;
        if (!boolean_array(f->get_range())) return 0;
        if (kind == OP_SET_DIFFERENCE)
            return count == 2 && f->get_num_parameters() == 0 ? 704 : 0;
        if (kind != OP_ARRAY_MAP || f->get_num_parameters() != 1 ||
            !f->get_parameter(0).is_ast() || !is_func_decl(f->get_parameter(0).get_ast())) return 0;
        auto* mapped = to_func_decl(f->get_parameter(0).get_ast());
        if (mapped->get_family_id() != m.get_basic_family_id() || mapped->get_num_parameters() != 0 ||
            mapped->get_arity() != count || !m.is_bool(mapped->get_range())) return 0;
        for (unsigned i = 0; i < count; ++i)
            if (!m.is_bool(mapped->get_domain(i))) return 0;
        switch (mapped->get_decl_kind()) {
        case OP_NOT: return count == 1 ? 700 : 0;
        case OP_AND: return count >= 2 && count <= 4 ? 701 : 0;
        case OP_OR: return count >= 2 && count <= 4 ? 702 : 0;
        default: return 0;
        }
    }

    unsigned finite_domain_tag(app* a, std::vector<std::string>& params) {
        auto* d = a->get_decl();
        if (d->get_family_id() != domains.get_family_id() || d->get_arity() != a->get_num_args())
            return 0;
        if (d->get_decl_kind() == datalog::OP_DL_CONSTANT) {
            auto* s = a->get_sort();
            if (!domains.is_finite_sort(s) || d->get_arity() != 0 ||
                d->get_num_parameters() != 2 || !d->get_parameter(0).is_rational() ||
                !d->get_parameter(1).is_ast() || d->get_parameter(1).get_ast() != s)
                return 0;
            auto size = domains.try_get_size(s);
            auto const& n = d->get_parameter(0).get_rational();
            if (!size || *size == 0 || !n.is_uint64() || n.get_uint64() >= *size)
                return 0;
            params = {n.to_string()};
            return 940;
        }
        if (d->get_decl_kind() != datalog::OP_DL_LT || d->get_arity() != 2 ||
            d->get_num_parameters() != 0 || !m.is_bool(a))
            return 0;
        auto* s = a->get_arg(0)->get_sort();
        if (!domains.is_finite_sort(s) || a->get_arg(1)->get_sort() != s ||
            d->get_domain(0) != s || d->get_domain(1) != s)
            return 0;
        auto size = domains.try_get_size(s);
        return size && *size > 0 ? 941 : 0;
    }

    unsigned floating_conversion_tag(app* a, std::vector<std::string>& params) {
        auto* f = a->get_decl();
        unsigned count = a->get_num_args(), ebits = 0, sbits = 0;
        auto format = [&](sort* s) {
            if (!floats.is_float(s)) return false;
            ebits = floats.get_ebits(s);
            sbits = floats.get_sbits(s);
            return 2 <= ebits && ebits <= 8 && 2 <= sbits && sbits <= 64;
        };
        auto parameters = [&]() {
            return f->get_num_parameters() == 2 &&
                f->get_parameter(0).is_int() && f->get_parameter(1).is_int() &&
                f->get_parameter(0).get_int() == static_cast<int>(ebits) &&
                f->get_parameter(1).get_int() == static_cast<int>(sbits);
        };
        if (format(f->get_range())) {
            auto kind = f->get_decl_kind();
            if ((kind == OP_FPA_FP && f->get_num_parameters() == 0) ||
                (kind == OP_FPA_TO_FP && parameters())) {
                if (count == 3 && bv.is_bv(a->get_arg(0)) && bv.is_bv(a->get_arg(1)) &&
                    bv.is_bv(a->get_arg(2)) && bv.get_bv_size(a->get_arg(0)) == 1 &&
                    bv.get_bv_size(a->get_arg(1)) == ebits && bv.get_bv_size(a->get_arg(2)) + 1 == sbits)
                    return 951;
            }
            if ((kind != OP_FPA_TO_FP && kind != OP_FPA_TO_FP_UNSIGNED) || !parameters())
                return 0;
            unsigned tag = 0;
            if (kind == OP_FPA_TO_FP && count == 1 && bv.is_bv(a->get_arg(0)) &&
                bv.get_bv_size(a->get_arg(0)) == ebits + sbits)
                tag = 952;
            else if (count == 2 && floats.is_rm(a->get_arg(0))) {
                auto* x = a->get_arg(1);
                if (bv.is_bv(x)) tag = kind == OP_FPA_TO_FP ? 954 : 955;
                else if (kind == OP_FPA_TO_FP && arith.is_real(x)) tag = 953;
                else if (kind == OP_FPA_TO_FP && floats.is_float(x)) tag = 956;
            }
            else if (kind == OP_FPA_TO_FP && count == 3 && floats.is_rm(a->get_arg(0)) &&
                     arith.is_real(a->get_arg(1)) && arith.is_int(a->get_arg(2)))
                tag = 957;
            if (tag) params = {std::to_string(ebits), std::to_string(sbits)};
            return tag;
        }
        if (count == 2 && floats.is_rm(a->get_arg(0)) && format(a->get_arg(1)->get_sort()) &&
            bv.is_bv_sort(f->get_range()) && f->get_num_parameters() == 1 &&
            f->get_parameter(0).is_int() &&
            f->get_parameter(0).get_int() == static_cast<int>(bv.get_bv_size(f->get_range())) &&
            (f->get_decl_kind() == OP_FPA_TO_SBV || f->get_decl_kind() == OP_FPA_TO_UBV)) {
            params = {std::to_string(bv.get_bv_size(f->get_range()))};
            return f->get_decl_kind() == OP_FPA_TO_SBV ? 958 : 959;
        }
        if (count != 1 || f->get_num_parameters() != 0) return 0;
        if (f->get_decl_kind() == OP_FPA_BV2RM && floats.is_rm(f->get_range()) &&
            bv.is_bv(a->get_arg(0)) && bv.get_bv_size(a->get_arg(0)) == 3)
            return 962;
        if (!format(a->get_arg(0)->get_sort())) return 0;
        if (f->get_decl_kind() == OP_FPA_TO_IEEE_BV && bv.is_bv_sort(f->get_range()) &&
            bv.get_bv_size(f->get_range()) == ebits + sbits)
            return 960;
        if (f->get_decl_kind() == OP_FPA_TO_REAL && arith.is_real(f->get_range()))
            return 961;
        return 0;
    }

    unsigned floating_tag(app* a, std::vector<std::string>& params) {
        auto* f = a->get_decl();
        unsigned count = a->get_num_args();
        if (f->get_family_id() != floats.get_family_id() || f->get_arity() != count)
            return 0;
        for (unsigned i = 0; i < count; ++i)
            if (f->get_domain(i) != a->get_arg(i)->get_sort()) return 0;
        if (count == 0) {
            if (floats.is_rm(a) && f->get_num_parameters() == 0) {
                unsigned mode;
                switch (f->get_decl_kind()) {
                case OP_FPA_RM_NEAREST_TIES_TO_EVEN: mode = 0; break;
                case OP_FPA_RM_NEAREST_TIES_TO_AWAY: mode = 1; break;
                case OP_FPA_RM_TOWARD_POSITIVE: mode = 2; break;
                case OP_FPA_RM_TOWARD_NEGATIVE: mode = 3; break;
                case OP_FPA_RM_TOWARD_ZERO: mode = 4; break;
                default: return 0;
                }
                params = {std::to_string(mode)};
                return 921;
            }
            if (!floats.is_float(a) || !floats.is_numeral(a)) return 0;
            if (floats.is_nan(a)) return 900;
            if (floats.is_pinf(a)) return 901;
            if (floats.is_ninf(a)) return 902;
            if (floats.is_pzero(a)) return 903;
            if (floats.is_nzero(a)) return 904;
            if (floats.get_ebits(a->get_sort()) <= 8 && floats.get_sbits(a->get_sort()) <= 64) {
                scoped_mpf value(floats.fm());
                scoped_mpz bits(floats.fm().mpq_manager());
                if (!floats.is_numeral(a, value)) return 0;
                floats.fm().to_ieee_bv_mpz(value, bits);
                params = {rational(bits).to_string()};
                return 950;
            }
            return 0;
        }
        if (unsigned tag = floating_conversion_tag(a, params)) return tag;
        if (f->get_num_parameters() == 0) {
            unsigned op = 0, arity = 3;
            bool rounded = true;
            switch (f->get_decl_kind()) {
            case OP_FPA_ADD: op = 922; break;
            case OP_FPA_SUB: op = 923; break;
            case OP_FPA_MUL: op = 924; break;
            case OP_FPA_DIV: op = 925; break;
            case OP_FPA_FMA: op = 926; arity = 4; break;
            case OP_FPA_SQRT: op = 927; arity = 2; break;
            case OP_FPA_ROUND_TO_INTEGRAL: op = 928; arity = 2; break;
            case OP_FPA_REM: op = 929; arity = 2; rounded = false; break;
            default: break;
            }
            if (op) {
                if (count != arity || !floats.is_float(f->get_range()) ||
                    (rounded && !floats.is_rm(a->get_arg(0)))) return 0;
                for (unsigned i = rounded ? 1 : 0; i < count; ++i)
                    if (a->get_arg(i)->get_sort() != f->get_range()) return 0;
                return op;
            }
        }
        if (f->get_num_parameters() != 0 || !floats.is_float(a->get_arg(0)))
            return 0;
        auto* s = a->get_arg(0)->get_sort();
        unsigned op;
        bool boolean = false;
        unsigned arity = 1;
        switch (f->get_decl_kind()) {
        case OP_FPA_NEG: op = 905; break;
        case OP_FPA_ABS: op = 906; break;
        case OP_FPA_LT: op = 907; boolean = true; arity = 2; break;
        case OP_FPA_LE: op = 908; boolean = true; arity = 2; break;
        case OP_FPA_GT: op = 909; boolean = true; arity = 2; break;
        case OP_FPA_GE: op = 910; boolean = true; arity = 2; break;
        case OP_FPA_EQ: op = 911; boolean = true; arity = 2; break;
        case OP_FPA_IS_NAN: op = 912; boolean = true; break;
        case OP_FPA_IS_INF: op = 913; boolean = true; break;
        case OP_FPA_IS_ZERO: op = 914; boolean = true; break;
        case OP_FPA_IS_NORMAL: op = 915; boolean = true; break;
        case OP_FPA_IS_SUBNORMAL: op = 916; boolean = true; break;
        case OP_FPA_IS_NEGATIVE: op = 917; boolean = true; break;
        case OP_FPA_IS_POSITIVE: op = 918; boolean = true; break;
        case OP_FPA_MIN: op = 919; arity = 2; break;
        case OP_FPA_MAX: op = 920; arity = 2; break;
        default: return 0;
        }
        if (count != arity || (boolean ? !m.is_bool(f->get_range()) : f->get_range() != s))
            return 0;
        for (expr* arg : *a) if (arg->get_sort() != s) return 0;
        return op;
    }

    unsigned tag(app* a, std::vector<std::string>& params) {
        auto* d = a->get_decl();
        auto k = d->get_decl_kind();
        if (m.is_model_value(a)) {
            if (a->get_num_args() != 0 || d->get_arity() != 0 ||
                !m.is_uninterp(a->get_sort()) || d->get_num_parameters() != 2 ||
                !d->get_parameter(0).is_int() || !d->get_parameter(1).is_ast() ||
                d->get_parameter(1).get_ast() != a->get_sort())
                return 0;
            params = {std::to_string(static_cast<unsigned>(d->get_parameter(0).get_int()))};
            return 930;
        }
        if (d->get_family_id() == domains.get_family_id())
            return finite_domain_tag(a, params);
        if (d->get_family_id() == floats.get_family_id()) return floating_tag(a, params);
        if (integer_function(d) && a->get_num_args() == d->get_arity()) {
            for (unsigned i = 0; i < a->get_num_args(); ++i)
                if (a->get_arg(i)->get_sort() != d->get_domain(i)) return 0;
            params = {std::to_string(d->get_id())};
            return 708;
        }
        unsigned character;
        if (seq.is_const_char(a, character)) {
            params.push_back(std::to_string(character));
            return 423;
        }
        if (d->get_family_id() == seq.get_char_family_id()) {
            if (d->get_num_parameters() || d->get_arity() != a->get_num_args()) return 0;
            for (unsigned i = 0; i < a->get_num_args(); ++i)
                if (d->get_domain(i) != a->get_arg(i)->get_sort()) return 0;
            if (k == OP_CHAR_TO_INT)
                return a->get_num_args() == 1 && seq.is_char(a->get_arg(0)) &&
                    arith.is_int(a->get_sort()) ? 434 : 0;
            if (seq.max_char() != 196607) return 0;
            if (k == OP_CHAR_LE)
                return a->get_num_args() == 2 && seq.is_char(a->get_arg(0)) &&
                    seq.is_char(a->get_arg(1)) && m.is_bool(a) ? 980 : 0;
            if (a->get_num_args() != 1) return 0;
            auto* x = a->get_arg(0);
            if (k == OP_CHAR_TO_BV)
                return seq.is_char(x) && bv.is_bv_sort(a->get_sort()) &&
                    bv.get_bv_size(a->get_sort()) == 18 ? 981 : 0;
            if (k == OP_CHAR_FROM_BV)
                return bv.is_bv_sort(x->get_sort()) && bv.get_bv_size(x->get_sort()) == 18 &&
                    seq.is_char(a) ? 982 : 0;
            if (k == OP_CHAR_IS_DIGIT)
                return seq.is_char(x) && m.is_bool(a) ? 983 : 0;
            return 0;
        }
        if (d->get_family_id() == m.get_basic_family_id()) {
            switch (k) {
            case OP_NOT: return 1; case OP_EQ: return 7; case OP_TRUE: return 8;
            case OP_FALSE: return 9; case OP_AND: return 13; case OP_OR: return 14;
            case OP_IMPLIES: return 15; case OP_ITE: return 19; case OP_XOR: return 20;
            case OP_DISTINCT: return 21; default: return 0;
            }
        }
        rational n;
        if (d->get_family_id() == datatypes.get_family_id()) return datatype_tag(a, params);
        if (d->get_family_id() == pb.get_family_id()) {
            unsigned result;
            bool cardinality = false;
            switch (k) {
            case OP_PB_GE: result = 500; break;
            case OP_PB_LE: result = 501; break;
            case OP_PB_EQ: result = 502; break;
            case OP_AT_LEAST_K: result = 503; cardinality = true; break;
            case OP_AT_MOST_K: result = 504; cardinality = true; break;
            default: return 0;
            }
            if (!m.is_bool(a) || d->get_arity() != a->get_num_args() ||
                d->get_num_parameters() != (cardinality ? 1 : a->get_num_args() + 1))
                return 0;
            for (auto const& p : d->parameters())
                if (!p.is_int() && !p.is_rational()) return 0;
            n = pb.get_k(d);
            if (cardinality && (!n.is_int() || n.is_neg())) return 0;
            bool integral = n.is_int();
            std::vector<rational> exact{n};
            std::vector<std::string> values{n.to_string()};
            for (unsigned i = 0; i < a->get_num_args(); ++i) {
                if (!m.is_bool(a->get_arg(i)) || d->get_domain(i) != a->get_arg(i)->get_sort())
                    return 0;
                if (!cardinality) {
                    n = pb.get_coeff(d, i);
                    integral = integral && n.is_int();
                    exact.push_back(n);
                    values.push_back(n.to_string());
                }
            }
            if (!integral) {
                values.clear();
                for (auto const& value : exact) {
                    values.push_back(numerator(value).to_string());
                    values.push_back(denominator(value).to_string());
                }
                result += 20;
            }
            params = std::move(values);
            return result;
        }
        if (arith.is_numeral(a, n)) {
            params = {numerator(n).to_string(), denominator(n).to_string()};
            return 22;
        }
        if (d->get_family_id() == arith.get_family_id()) {
            bool binary_int = a->get_num_args() == 2 && arith.is_int(a);
            switch (k) {
            case OP_ADD: return binary_int ? 2 : 23;
            case OP_MUL: return binary_int ? 17 : 24;
            case OP_SUB: case OP_UMINUS: return 25; case OP_DIV: return 26;
            case OP_LE: return 27; case OP_LT: return 28;
            case OP_GE: return 29; case OP_GT: return 30;
            case OP_TO_REAL: return 31; case OP_IDIV: return 33; case OP_MOD: return 34;
            case OP_TO_INT: return d->get_num_parameters() == 0 ? 35 : 0;
            case OP_IS_INT: return d->get_num_parameters() == 0 ? 36 : 0;
            case OP_REM: return d->get_num_parameters() == 0 ? 37 : 0;
            case OP_ABS: return d->get_num_parameters() == 0 ? 39 : 0;
            case OP_POWER: return d->get_num_parameters() == 0 ? 40 : 0;
            case OP_PI:
                return !d->get_num_parameters() && !d->get_arity() && !a->get_num_args() &&
                    arith.is_real(a) ? 1200 : 0;
            case OP_EXP: case OP_LOG: case OP_SIN: case OP_COS: case OP_TAN:
            case OP_ASIN: case OP_ACOS: case OP_ATAN: case OP_SINH: case OP_COSH:
            case OP_TANH: case OP_ASINH: case OP_ACOSH: case OP_ATANH:
                if (d->get_num_parameters() || d->get_arity() != 1 || a->get_num_args() != 1 ||
                    !arith.is_real(a) || !arith.is_real(a->get_arg(0)) ||
                    d->get_domain(0) != a->get_arg(0)->get_sort())
                    return 0;
                switch (k) {
                case OP_EXP: return 1201; case OP_LOG: return 1202;
                case OP_SIN: return 1203; case OP_COS: return 1204; case OP_TAN: return 1205;
                case OP_ASIN: return 1206; case OP_ACOS: return 1207; case OP_ATAN: return 1208;
                case OP_SINH: return 1209; case OP_COSH: return 1210; case OP_TANH: return 1211;
                case OP_ASINH: return 1212; case OP_ACOSH: return 1213;
                case OP_ATANH: return 1214; default: return 0;
                }
            case OP_COMPLEX: case OP_REAL_PART: case OP_IMAG_PART: {
                bool constructor = k == OP_COMPLEX;
                unsigned arity = constructor ? 2 : 1;
                if (d->get_num_parameters() || d->get_arity() != arity ||
                    a->get_num_args() != arity ||
                    (constructor ? !arith.is_complex(a) : !arith.is_real(a)))
                    return 0;
                for (unsigned i = 0; i < arity; ++i)
                    if (d->get_domain(i) != a->get_arg(i)->get_sort() ||
                        (constructor ? !arith.is_real(a->get_arg(i)) : !arith.is_complex(a->get_arg(i))))
                        return 0;
                return constructor ? 1100 : k == OP_REAL_PART ? 1101 : 1102;
            }
            case OP_ARITH_BAND: case OP_ARITH_SHL: case OP_ARITH_LSHR: case OP_ARITH_ASHR:
                if (!binary_int || d->get_arity() != 2 || d->get_num_parameters() != 1 ||
                    !d->get_parameter(0).is_int() || d->get_parameter(0).get_int() < 0)
                    return 0;
                for (unsigned i = 0; i < 2; ++i)
                    if (!arith.is_int(a->get_arg(i)) || d->get_domain(i) != a->get_arg(i)->get_sort())
                        return 0;
                params = {std::to_string(d->get_parameter(0).get_int())};
                return k == OP_ARITH_BAND ? 41 : k == OP_ARITH_SHL ? 42 : k == OP_ARITH_LSHR ? 43 : 44;
            case OP_IDIVIDES:
                if (d->get_num_parameters() != 1 || !d->get_parameter(0).is_int())
                    return 0;
                params = {std::to_string(static_cast<unsigned>(d->get_parameter(0).get_int()))};
                return 38;
            default: return 0;
            }
        }
        if (d->get_family_id() == fields.get_fid() && fields.is_ff(a)) {
            auto modulus = fields.modulus(a->get_sort()).to_string();
            if (k == OP_FF_NUM) {
                if (a->get_num_args() != 0 || d->get_num_parameters() != 1 ||
                    !d->get_parameter(0).is_rational() || !fields.is_numeral(a, n))
                    return 0;
                params = {modulus, n.to_string()};
                return 300;
            }
            if (d->get_num_parameters() != 0) return 0;
            unsigned result = 0;
            switch (k) {
            case OP_FF_ADD: result = 301; break;
            case OP_FF_MUL: result = 302; break;
            case OP_FF_NEG: result = 303; break;
            case OP_FF_BITSUM: result = 304; break;
            default: return 0;
            }
            params = {modulus};
            return result;
        }
        if (d->get_family_id() == bv.get_family_id()) {
            unsigned result = 0;
            switch (k) {
            case OP_BAND: result = 100; break; case OP_BOR: result = 101; break;
            case OP_BXOR: result = 102; break; case OP_BNOT: result = 103; break;
            case OP_BADD: result = 104; break; case OP_BMUL: result = 105; break;
            case OP_BSUB: result = 106; break; case OP_BNEG: result = 107; break;
            case OP_BV_NUM: result = 108; break; case OP_BUDIV: result = 109; break;
            case OP_BUREM: result = 110; break; case OP_EXTRACT: result = 111; break;
            case OP_CONCAT: result = 112; break; case OP_MKBV: result = 113; break;
            case OP_ULT: result = 114; break; case OP_ULEQ: result = 115; break;
            case OP_UGEQ: result = 116; break; case OP_BSHL: result = 117; break;
            case OP_BLSHR: result = 118; break; case OP_ZERO_EXT: result = 119; break;
            case OP_BASHR: result = 126; break;
            case OP_BIT2BOOL: result = 127; break;
            case OP_BXNOR: result = 128; break;
            case OP_BNAND: result = 129; break;
            case OP_BNOR: result = 130; break;
            case OP_SLT: result = 131; break;
            case OP_SLEQ: result = 132; break;
            case OP_SGT: result = 133; break;
            case OP_SGEQ: result = 134; break;
            case OP_BSDIV: result = 135; break;
            case OP_BSREM: result = 136; break;
            case OP_BSMOD: result = 137; break;
            case OP_BIT0: result = 138; break;
            case OP_BIT1: result = 139; break;
            case OP_BCOMP: result = 140; break;
            case OP_BREDOR: result = 141; break;
            case OP_BREDAND: result = 142; break;
            case OP_CARRY: result = 143; break;
            case OP_XOR3: result = 144; break;
            case OP_INT2BV: result = 145; break;
            case OP_UBV2INT: result = 146; break;
            case OP_SBV2INT: result = 147; break;
            case OP_BNEG_OVFL: result = 148; break;
            case OP_BSDIV_OVFL: result = 149; break;
            case OP_BUADD_OVFL: result = 150; break;
            case OP_BUSUB_OVFL: result = 151; break;
            case OP_BSADD_OVFL: result = 152; break;
            case OP_BSSUB_OVFL: result = 153; break;
            case OP_BUMUL_OVFL: result = 154; break;
            case OP_BSMUL_OVFL: result = 155; break;
            case OP_BUMUL_NO_OVFL: result = 156; break;
            case OP_BSMUL_NO_OVFL: result = 157; break;
            case OP_BSMUL_NO_UDFL: result = 158; break;
            case OP_BUDIV_I: result = 159; break;
            case OP_BUREM_I: result = 160; break;
            case OP_BSDIV_I: result = 161; break;
            case OP_BSREM_I: result = 162; break;
            case OP_BSMOD_I: result = 163; break;
            case OP_BUDIV0: result = 164; break;
            case OP_BUREM0: result = 165; break;
            case OP_BSDIV0: result = 166; break;
            case OP_BSREM0: result = 167; break;
            case OP_BSMOD0: result = 168; break;
            case OP_SIGN_EXT: result = 120; break;
            case OP_REPEAT: result = 121; break;
            case OP_ROTATE_LEFT: result = 122; break;
            case OP_ROTATE_RIGHT: result = 123; break;
            case OP_EXT_ROTATE_LEFT: result = 124; break;
            case OP_EXT_ROTATE_RIGHT: result = 125; break;
            default: return 0;
            }
            if (!result) return 0;
            if (result >= 164 && result <= 168 &&
                (a->get_num_args() != 1 || d->get_arity() != 1 ||
                 d->get_num_parameters() != 0 || !bv.is_bv(a) ||
                 a->get_arg(0)->get_sort() != a->get_sort() ||
                 d->get_domain(0) != a->get_sort()))
                return 0;
            if (result == 143 || result == 144) return result;
            if (result == 112) {
                for (expr* arg : *a) params.push_back(std::to_string(bv.get_bv_size(arg)));
            }
            else {
                bool parameterized = (result >= 119 && result <= 123) || result == 127;
                unsigned width = parameterized || (result >= 140 && result <= 142) ||
                    (result >= 131 && result <= 134) || result == 146 || result == 147 ||
                    (result >= 148 && result <= 158) ||
                    (result >= 111 && result <= 116 && result != 113) ?
                    bv.get_bv_size(a->get_arg(0)) : bv.get_bv_size(a);
                params.push_back(std::to_string(width));
                if (result == 111 || parameterized)
                    for (auto const& p : d->parameters())
                        params.push_back(result == 122 || result == 123 ?
                            std::to_string(static_cast<unsigned>(p.get_int())) : std::to_string(p.get_int()));
                if (result == 108) {
                    unsigned w;
                    if (!bv.is_numeral(a, n, w)) throw std::runtime_error("invalid BV numeral");
                    params.push_back(n.to_string());
                }
            }
            return result;
        }
        if (d->get_family_id() == arrays.get_family_id()) {
            switch (k) {
            case OP_SELECT: return 3; case OP_STORE: return 4;
            case OP_CONST_ARRAY: return 32;
            default:
                if (unsigned result = integer_array_tag(a, params)) return result;
                return boolean_array_tag(a);
            }
        }
        if (d->get_family_id() == sets.get_family_id()) {
            if (k == OP_FINITE_SET_EMPTY) {
                if (d->get_num_parameters() != 1 || !d->get_parameter(0).is_ast() ||
                    d->get_parameter(0).get_ast() != a->get_sort()) return 0;
                return 400;
            }
            if (d->get_num_parameters() != 0) return 0;
            switch (k) {
            case OP_FINITE_SET_SINGLETON: return 401;
            case OP_FINITE_SET_UNION: return 402;
            case OP_FINITE_SET_INTERSECT: return 403;
            case OP_FINITE_SET_DIFFERENCE: return 404;
            case OP_FINITE_SET_SUBSET: return 405;
            case OP_FINITE_SET_IN: return 406;
            case OP_FINITE_SET_RANGE: return 600;
            case OP_FINITE_SET_SIZE: return 601;
            case OP_FINITE_SET_MAP: return 602;
            case OP_FINITE_SET_FILTER: return 603;
            default: return 0;
            }
        }
        if (d->get_family_id() == seq.get_family_id()) {
            if (k == OP_STRING_ITOS || k == OP_STRING_STOI ||
                k == OP_STRING_UBVTOS || k == OP_STRING_SBVTOS) {
                if (d->get_num_parameters() || d->get_arity() != 1 || a->get_num_args() != 1 ||
                    d->get_domain(0) != a->get_arg(0)->get_sort()) return 0;
                auto* input = d->get_domain(0);
                if (k == OP_STRING_STOI)
                    return seq.is_string(input) && arith.is_int(d->get_range()) ? 444 : 0;
                if (!seq.is_string(d->get_range())) return 0;
                if (k == OP_STRING_ITOS) return arith.is_int(input) ? 443 : 0;
                if (!bv.is_bv_sort(input) || bv.get_bv_size(input) == 0 || bv.get_bv_size(input) > 4096)
                    return 0;
                return k == OP_STRING_UBVTOS ? 445 : 446;
            }
            if (k == OP_SEQ_EMPTY) {
                if (d->get_num_parameters() != 1 || !d->get_parameter(0).is_ast() ||
                    d->get_parameter(0).get_ast() != a->get_sort()) return 0;
            }
            else if (k == OP_RE_LOOP || k == OP_RE_POWER) {
                unsigned count = d->get_num_parameters();
                if (count != 0) {
                    if (a->get_num_args() != 1 || count > (k == OP_RE_LOOP ? 2u : 1u)) return 0;
                    for (unsigned j = 0; j < count; ++j) {
                        auto const& p = d->get_parameter(j);
                        if (!p.is_int() || p.get_int() < 0) return 0;
                        params.push_back(std::to_string(p.get_int()));
                    }
                }
                else if (k == OP_RE_POWER) return 0;
            }
            else if (k != OP_STRING_CONST && d->get_num_parameters() != 0) return 0;
            switch (k) {
            case OP_SEQ_EMPTY: return 400;
            case OP_SEQ_UNIT: return 12;
            case OP_SEQ_CONCAT: return 413;
            case OP_SEQ_LENGTH: return 414;
            case OP_SEQ_EXTRACT: return 415;
            case OP_SEQ_AT: return 416;
            case OP_SEQ_POWER: return 417;
            case OP_SEQ_REPLACE: return 418;
            case OP_SEQ_REPLACE_ALL:
                if (d->get_arity() != 3 || a->get_num_args() != 3 || !seq.is_seq(d->get_range()))
                    return 0;
                for (unsigned j = 0; j < 3; ++j)
                    if (d->get_domain(j) != d->get_range() || a->get_arg(j)->get_sort() != d->get_range())
                        return 0;
                return 447;
            case OP_SEQ_CONTAINS: return 419;
            case OP_SEQ_PREFIX: return 420;
            case OP_SEQ_SUFFIX: return 421;
            case OP_SEQ_INDEX: return 424;
            case OP_SEQ_LAST_INDEX: return 425;
            case OP_SEQ_NTH: return 426;
            case OP_SEQ_NTH_I: return 427;
            case OP_SEQ_NTH_U: return 428;
            case OP_STRING_LT: return 429;
            case OP_STRING_LE: return 430;
            case OP_STRING_IS_DIGIT: return 431;
            case OP_STRING_TO_CODE: return 432;
            case OP_STRING_FROM_CODE: return 433;
            case OP_SEQ_MAP: return 434;
            case OP_SEQ_MAPI: return 435;
            case OP_SEQ_FOLDL: return 436;
            case OP_SEQ_FOLDLI: {
                if (d->get_arity() != 4 || a->get_num_args() != 4 ||
                    !arith.is_int(d->get_range()) || !arith.is_int(d->get_domain(1)) ||
                    !arith.is_int(d->get_domain(2))) return 0;
                sort* element;
                auto* function = d->get_domain(0);
                if (!arrays.is_array(function) || get_array_arity(function) != 3 ||
                    !arith.is_int(get_array_range(function)) ||
                    !seq.is_seq(d->get_domain(3), element) || !arith.is_int(element)) return 0;
                for (unsigned j = 0; j < 3; ++j)
                    if (!arith.is_int(get_array_domain(function, j))) return 0;
                for (unsigned j = 0; j < 4; ++j)
                    if (d->get_domain(j) != a->get_arg(j)->get_sort()) return 0;
                return 448;
            }
            case OP_RE_REVERSE: return 437;
            case OP_RE_RANGE: return 438;
            case OP_RE_FULL_CHAR_SET: return 439;
            case OP_RE_LOOP: return 440;
            case OP_RE_POWER: return 441;
            case OP_SEQ_IN_RE: return 442;
            case OP_SEQ_TO_RE: return 401;
            case OP_RE_EMPTY_SET: return 402;
            case OP_RE_FULL_SEQ_SET: return 403;
            case OP_RE_CONCAT: return 404;
            case OP_RE_STAR: return 405;
            case OP_RE_PLUS: return 406;
            case OP_RE_OPTION: return 407;
            case OP_RE_COMPLEMENT: return 408;
            case OP_RE_UNION: return 409;
            case OP_RE_INTERSECT: return 410;
            case OP_RE_DIFF: return 411;
            case OP_RE_XOR: return 412;
            case OP_STRING_CONST: {
                zstring text;
                if (!seq.str.is_string(a, text)) return 0;
                if (text.empty()) return 400;
                if (text.length() > 512) return 0;
                for (unsigned i = 0; i < text.length(); ++i)
                    params.push_back(std::to_string(text[i]));
                return 422;
            }
            default: return 0;
            }
        }
        return 0;
    }

    bool quadratic_literal(expr* e, expr_ref& normalized) {
        if (!arith.is_real(e) || !arith.is_irrational_algebraic_numeral(e)) return false;
        auto& am = arith.am();
        auto const& number = arith.to_irrational_algebraic_numeral(e);
        scoped_mpz_vector coefficients(am.qm());
        am.get_polynomial(number, coefficients);
        if (coefficients.size() != 3 || !am.qm().is_pos(coefficients[2]) ||
            !am.qm().is_zero(coefficients[1]) || !am.qm().is_neg(coefficients[0]))
            return false;
        rational radicand = -rational(coefficients[0]) / rational(coefficients[2]);
        rational bound("18446744073709551616");
        if (numerator(radicand) > bound || denominator(radicand) > bound) return false;
        unsigned index = am.get_i(number);
        if (index != 1 && index != 2) return false;
        expr_ref base(arith.mk_numeral(radicand, false), m);
        expr_ref exponent(arith.mk_numeral(rational(1, 2), false), m);
        expr_ref root(arith.mk_power(base, exponent), m);
        normalized = index == 1 ? arith.mk_uminus(root) : root.get();
        return true;
    }

    std::string expr_name(expr* e) {
        std::string name = "e" + std::to_string(e->get_id());
        if (!expressions.insert(e->get_id()).second) return name;
        std::ostringstream value;
        expr_ref normalized(m);
        if (quadratic_literal(e, normalized)) {
            // Keep synthetic AST IDs live for the exporter's expression-name cache.
            expanded_literals.push_back(normalized);
            value << expr_name(normalized);
        }
        else if (is_var(e)) value << "Var " << to_var(e)->get_idx() << ' ' << sort_text(e->get_sort());
        else if (is_quantifier(e)) {
            auto* q = to_quantifier(e);
            std::string body = expr_name(q->get_expr());
            value << "Quantifier " << (is_forall(q) ? "Forall_k" : is_exists(q) ? "Exists_k" : "Lambda_k") << " [";
            for (unsigned i = 0; i < q->get_num_decls(); ++i) {
                if (i) value << "; ";
                value << sort_text(q->get_decl_sort(i));
            }
            value << "] " << sort_text(e->get_sort()) << ' ' << body;
        }
        else {
            auto* a = to_app(e);
            std::vector<std::string> args, params;
            for (expr* arg : *a) args.push_back(expr_name(arg));
            unsigned op = tag(a, params);
            std::string declaration_name = a->get_decl()->get_name().str();
            if (op >= 41 && op <= 44) {
                char const* names[] = {"int.band", "int.shl", "int.lshr", "int.ashr"};
                declaration_name = names[op - 41];
            }
            if (op == 400) declaration_name = "seq.empty";
            if (op == 417) declaration_name = "seq.power";
            if (op == 422) declaration_name = "String";
            if (op == 423) declaration_name = "Char";
            if (a->get_decl()->get_family_id() == datatypes.get_family_id() && op >= 800 && op <= 804) {
                char const* names[] = {"dt.constructor", "dt.symbolic-is", "dt.is", "dt.accessor", "dt.update"};
                declaration_name = names[op - 800];
            }
            if (op >= 700 && op <= 705) {
                char const* names[] = {"array.map.not", "array.map.and", "array.map.or",
                    "array.set.union", "array.set.difference", "array.set.subset"};
                declaration_name = names[op - 700];
            }
            if (op == 706) declaration_name = "array.map.function";
            if (op == 707) declaration_name = "array.as-function";
            if (op == 708) declaration_name = "int.function";
            if (op == 930) declaration_name = "model.value";
            if (op == 940) declaration_name = "fd.numeral";
            if (op == 941) declaration_name = "fd.lt";
            if (op == 520) declaration_name = "pbge.rational";
            if (op == 521) declaration_name = "pble.rational";
            if (op == 522) declaration_name = "pbeq.rational";
            if (op >= 1100 && op <= 1102) {
                char const* names[] = {"complex.make", "complex.real", "complex.imag"};
                declaration_name = names[op - 1100];
            }
            if (op == 1200) declaration_name = "pi";
            if (op >= 1201 && op <= 1214) {
                char const* names[] = {"exp", "log", "sin", "cos", "tan", "asin", "acos",
                                      "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh"};
                declaration_name = names[op - 1201];
            }
            if (!op) declaration_name = "decl!" + std::to_string(a->get_decl()->get_id()) + ":" + declaration_name;
            value << "App { decl_name = " << quote(declaration_name) << "; domain = [";
            for (unsigned i = 0; i < a->get_num_args(); ++i) {
                if (i) value << "; ";
                value << sort_text(a->get_arg(i)->get_sort());
            }
            value << "]; range = " << sort_text(e->get_sort()) << "; interp = ";
            if (op) value << "Some " << op; else value << "None";
            value << "; int_params = [";
            for (unsigned i = 0; i < params.size(); ++i) {
                if (i) value << "; ";
                value << params[i];
            }
            value << "] } [";
            for (unsigned i = 0; i < args.size(); ++i) {
                if (i) value << "; ";
                value << args[i];
            }
            value << ']';
        }
        out << "  let " << name << " : expr = " << value.str() << " in\n";
        return name;
    }

    std::string nary_division_source(func_decl* decl, expr_ref_vector const& operands) {
        if (operands.size() < 3 || operands.size() > 32)
            throw std::runtime_error("n-ary construction witness requires three to 32 operands");
        expr_ref binary(m.mk_app(decl, 2, operands.data()), m);
        std::vector<std::string> params, names;
        auto op = tag(to_app(binary), params);
        if ((op != 26 && op != 33) || !params.empty())
            throw std::runtime_error("unauthenticated n-ary division declaration");
        for (auto* operand : operands) {
            if (operand->get_sort() != decl->get_range())
                throw std::runtime_error("ill-sorted n-ary division operand");
            names.push_back(expr_name(operand));
        }
        out << "  let constructor_source : expr = App { decl_name = " << quote(decl->get_name().str())
            << "; domain = [";
        for (unsigned i = 0; i < operands.size(); ++i) {
            if (i) out << "; ";
            out << sort_text(operands[i]->get_sort());
        }
        out << "]; range = " << sort_text(decl->get_range()) << "; interp = Some " << op
            << "; int_params = [] } [";
        for (unsigned i = 0; i < names.size(); ++i) {
            if (i) out << "; ";
            out << names[i];
        }
        out << "] in\n";
        return "constructor_source";
    }

    std::string proof_name(proof* p) {
        std::string name = "p" + std::to_string(p->get_id());
        if (!proofs.insert(p->get_id()).second) return name;
        expr *left = nullptr, *right = nullptr;
        if (!m.is_eq(m.get_fact(p), left, right)) throw std::runtime_error("non-equality proof fact");
        std::string lhs = expr_name(left), rhs = expr_name(right);
        std::vector<std::string> children;
        unsigned kind = p->get_decl_kind();
        if (kind == PR_QUANT_INTRO) {
            if (!is_quantifier(left) || !is_quantifier(right) || m.get_num_parents(p) != 1)
                throw std::runtime_error("invalid quantifier introduction");
            auto* bind = m.get_parent(p, 0);
            if (bind->get_decl_kind() != PR_BIND || bind->get_num_args() != 1 || !is_lambda(bind->get_arg(0)))
                throw std::runtime_error("unsupported quantifier certificate");
            auto* body = to_quantifier(bind->get_arg(0))->get_expr();
            if (!m.is_proof(body)) throw std::runtime_error("non-proof quantifier certificate");
            std::string child = proof_name(to_app(body));
            auto* q = to_quantifier(left);
            out << "  let " << name << " : proof = QuantIntro "
                << (is_forall(q) ? "Forall_k" : is_exists(q) ? "Exists_k" : "Lambda_k") << " [";
            for (unsigned j = 0; j < q->get_num_decls(); ++j) {
                if (j) out << "; ";
                out << sort_text(q->get_decl_sort(j));
            }
            out << "] " << child << " in\n";
            return name;
        }
        for (unsigned i = 0; i < m.get_num_parents(p); ++i) children.push_back(proof_name(m.get_parent(p, i)));
        out << "  let " << name << " : proof = ";
        switch (kind) {
        case PR_REFLEXIVITY: out << "Refl " << lhs; break;
        case PR_REWRITE: out << "Rewrite " << lhs << ' ' << rhs; break;
        case PR_SYMMETRY:
            if (children.size() != 1) throw std::runtime_error("invalid symmetry");
            out << "Sym " << children[0]; break;
        case PR_TRANSITIVITY:
            if (children.size() != 2) throw std::runtime_error("invalid transitivity");
            out << "Trans " << children[0] << ' ' << children[1]; break;
        case PR_MONOTONICITY: {
            if (!is_app(left) || !is_app(right) || to_app(left)->get_decl() != to_app(right)->get_decl())
                throw std::runtime_error("non-application congruence");
            out << "Congr (App?.decl " << lhs << ") (App?.args " << lhs << ") (App?.args " << rhs << ") [";
            for (unsigned i = 0; i < children.size(); ++i) {
                if (i) out << "; ";
                out << children[i];
            }
            out << ']'; break;
        }
        default:
            if (!children.empty()) throw std::runtime_error("unsupported proof kind " + std::to_string(kind));
            out << "Rewrite " << lhs << ' ' << rhs;
            break;
        }
        out << " in\n";
        return name;
    }
};

struct external_exporter {
    ast_manager& m;
    std::ostream& out;
    bv_util bv;
    std::set<unsigned> expressions, proofs;
    bool first = true;

    external_exporter(ast_manager& m, std::ostream& out): m(m), out(out), bv(m) {}

    void separator() {
        if (!first) out << ',';
        first = false;
    }

    void expression(expr* e) {
        if (!expressions.insert(e->get_id()).second) return;
        if (is_app(e))
            for (expr* arg : *to_app(e)) expression(arg);
        separator();
        out << "{\"id\":" << e->get_id() << ",\"sort\":";
        if (m.is_bool(e)) out << "\"bool\"";
        else if (bv.is_bv(e)) out << quote("bv" + std::to_string(bv.get_bv_size(e)));
        else out << "\"unsupported\"";
        out << ",\"op\":";
        if (!is_app(e)) {
            out << "\"unsupported\",\"args\":[],\"params\":[]}";
            return;
        }
        auto* a = to_app(e);
        auto* d = a->get_decl();
        bool atom = d->get_family_id() == null_family_id && a->get_num_args() == 0;
        rational value;
        unsigned width;
        bool numeral = bv.is_numeral(a, value, width);
        bool interpreted = d->get_family_id() == m.get_basic_family_id() || d->get_family_id() == bv.get_family_id();
        out << quote(atom ? "atom" : numeral ? "num" : interpreted ? d->get_name().str() : "unsupported");
        if (atom) out << ",\"text\":" << quote("decl!" + std::to_string(d->get_id()));
        if (numeral) out << ",\"val\":" << quote(value.to_string());
        out << ",\"args\":[";
        for (unsigned i = 0; i < a->get_num_args(); ++i) {
            if (i) out << ',';
            out << a->get_arg(i)->get_id();
        }
        out << "],\"params\":[";
        bool first_parameter = true;
        if (!numeral)
            for (auto const& p : d->parameters()) {
                if (!first_parameter) out << ',';
                first_parameter = false;
                if (p.is_int())
                    out << (d->get_decl_kind() == OP_ROTATE_LEFT || d->get_decl_kind() == OP_ROTATE_RIGHT ?
                        std::to_string(static_cast<unsigned>(p.get_int())) : std::to_string(p.get_int()));
                else out << "null";
            }
        out << "]}";
    }

    void proof_node(proof* p) {
        if (!proofs.insert(p->get_id()).second) return;
        for (unsigned i = 0; i < m.get_num_parents(p); ++i) proof_node(m.get_parent(p, i));
        expr *left = nullptr, *right = nullptr;
        if (!m.is_eq(m.get_fact(p), left, right)) throw std::runtime_error("non-equality external proof fact");
        separator();
        out << "{\"id\":" << p->get_id() << ",\"rule\":" << quote(p->get_decl()->get_name().str())
            << ",\"a\":" << left->get_id() << ",\"b\":" << right->get_id() << ",\"parents\":[";
        for (unsigned i = 0; i < m.get_num_parents(p); ++i) {
            if (i) out << ',';
            out << m.get_parent(p, i)->get_id();
        }
        out << "]}";
    }

    void write(proof* p, expr* source, expr* actual) {
        out << "{\"version\":1,\"source\":" << source->get_id() << ",\"actual\":" << actual->get_id()
            << ",\"root\":" << p->get_id() << ",\"nodes\":[";
        ptr_vector<proof> todo;
        todo.push_back(p);
        std::set<unsigned> visited;
        while (!todo.empty()) {
            proof* q = todo.back(); todo.pop_back();
            if (!visited.insert(q->get_id()).second) continue;
            expr *a = nullptr, *b = nullptr;
            if (!m.is_eq(m.get_fact(q), a, b)) throw std::runtime_error("non-equality external proof fact");
            expression(a); expression(b);
            for (unsigned i = 0; i < m.get_num_parents(q); ++i) todo.push_back(m.get_parent(q, i));
        }
        out << "],\"proofs\":[";
        first = true;
        proof_node(p);
        out << "]}\n";
    }
};

void test_floating_point_transport() {
    ast_manager m;
    reg_decl_plugins(m);
    fpa_util fp(m);
    std::ostringstream output;
    exporter e(m, output);
    auto* s = fp.mk_float_sort(8, 24);
    if (e.sort_text(s) != "(SortApp (FloatSymbol 8 24) [])" ||
        e.sort_text(fp.mk_rm_sort()) != "(SortApp RoundingModeSymbol [])")
        throw std::runtime_error("incorrect floating-point sort transport");
    expr_ref values[] = {
        expr_ref(fp.mk_nan(s), m), expr_ref(fp.mk_pinf(s), m),
        expr_ref(fp.mk_ninf(s), m), expr_ref(fp.mk_pzero(s), m),
        expr_ref(fp.mk_nzero(s), m)
    };
    for (unsigned i = 0; i < 5; ++i) {
        std::vector<std::string> params;
        if (e.tag(to_app(values[i].get()), params) != 900 + i || !params.empty())
            throw std::runtime_error("incorrect floating-point special-value transport");
    }
    expr_ref rm(fp.mk_round_toward_zero(), m);
    std::vector<std::string> params;
    if (e.tag(to_app(rm.get()), params) != 921 || params != std::vector<std::string>{"4"})
        throw std::runtime_error("incorrect rounding-mode transport");
    expr_ref x(m.mk_const("fp-x", s), m);
    sort* domain[] = {s};
    func_decl_ref fake(m.mk_func_decl(symbol("fp.neg"), 1, domain, s), m);
    expr_ref opaque(m.mk_app(fake.get(), x.get()), m);
    params.clear();
    if (e.tag(to_app(opaque.get()), params) != 0)
        throw std::runtime_error("opaque floating-point name acquired a primitive tag");
    auto* small = fp.mk_float_sort(3, 4);
    scoped_mpf one(fp.fm());
    fp.fm().set(one, 3, 4, 1);
    expr_ref finite(fp.mk_value(one), m);
    params.clear();
    if (e.tag(to_app(finite.get()), params) != 950 || params != std::vector<std::string>{"24"})
        throw std::runtime_error("incorrect finite floating-point bit encoding");
    bv_util bv(m);
    expr_ref bits(bv.mk_numeral(rational(24), 7), m);
    expr_ref reinterpreted(fp.mk_to_fp(small, bits), m);
    params.clear();
    if (e.tag(to_app(reinterpreted.get()), params) != 952 || params != std::vector<std::string>{"3", "4"})
        throw std::runtime_error("incorrect floating-point bit reinterpretation");
    expr_ref encoded(fp.mk_to_ieee_bv(finite), m);
    params.clear();
    if (e.tag(to_app(encoded.get()), params) != 960 || !params.empty())
        throw std::runtime_error("incorrect floating-point encoding operation");
    expr_ref real(fp.mk_to_real(finite), m);
    params.clear();
    if (e.tag(to_app(real.get()), params) != 961 || !params.empty())
        throw std::runtime_error("incorrect floating-point real conversion");
}

void test_rotation_parameters() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref x(m.mk_const("rotation-x", bv.mk_sort(13)), m);
    std::ostringstream output;
    exporter e(m, output);
    for (auto [left, expected] : {std::pair{true, 122u}, std::pair{false, 123u}}) {
        expr_ref rotated(left ? bv.mk_bv_rotate_left(x, 0xffffffffu) :
                                bv.mk_bv_rotate_right(x, 0xffffffffu), m);
        std::vector<std::string> parameters;
        if (e.tag(to_app(rotated), parameters) != expected ||
            parameters != std::vector<std::string>{"13", "4294967295"})
            throw std::runtime_error("incorrect unsigned rotation parameter transport");
    }

}

void test_arithmetic_cast_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    sort* real = arith.mk_real();
    expr_ref x(m.mk_const("cast-x", real), m);
    std::ostringstream output;
    exporter e(m, output);
    for (auto [kind, expected] : {std::pair{OP_TO_INT, 35u}, std::pair{OP_IS_INT, 36u}}) {
        expr_ref cast(m.mk_app(arith.get_family_id(), kind, x.get()), m);
        std::vector<std::string> parameters;
        if (e.tag(to_app(cast), parameters) != expected || !parameters.empty())
            throw std::runtime_error("incorrect arithmetic cast transport");
        auto name = to_app(cast)->get_decl()->get_name();
        func_decl_ref opaque(m.mk_func_decl(name, real, cast->get_sort()), m);
        expr_ref counterfeit(m.mk_app(opaque.get(), x.get()), m);
        if (e.tag(to_app(counterfeit), parameters) != 0)
            throw std::runtime_error("uninterpreted arithmetic cast acquired a builtin tag");
        parameter p(1);
        func_decl_info info(arith.get_family_id(), kind, 1, &p);
        func_decl_ref parameterized(m.mk_func_decl(name, real, cast->get_sort(), info), m);
        expr_ref altered(m.mk_app(parameterized.get(), x.get()), m);
        if (e.tag(to_app(altered), parameters) != 0)
            throw std::runtime_error("parameterized arithmetic cast acquired a builtin tag");
    }
}

void test_finite_field_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    ff_util ff(m);
    std::ostringstream output;
    exporter e(m, output);
    for (auto prime : {"7", "170141183460469231731687303715884105727"}) {
        auto* s = ff.mk_sort(rational(prime));
        if (e.sort_text(s) != "(SortApp (FiniteFieldSymbol " + std::string(prime) + ") [])")
            throw std::runtime_error("incorrect finite-field modulus transport");
        expr_ref x(m.mk_const("field-x", s), m), y(m.mk_const("field-y", s), m);
        expr_ref numeral(ff.mk_numeral(rational(-1), s), m);
        std::vector<std::string> parameters;
        if (e.tag(to_app(numeral), parameters) != 300 ||
            parameters != std::vector<std::string>{prime, (rational(prime) - rational(1)).to_string()})
            throw std::runtime_error("incorrect canonical finite-field numeral transport");
        for (auto [kind, expected] : {std::pair{OP_FF_ADD, 301u}, std::pair{OP_FF_MUL, 302u},
                                     std::pair{OP_FF_NEG, 303u}, std::pair{OP_FF_BITSUM, 304u}}) {
            expr* args[] = {x, y};
            unsigned arity = kind == OP_FF_NEG ? 1 : 2;
            expr_ref term(ff.mk_app(kind, arity, args), m);
            if (e.tag(to_app(term), parameters) != expected ||
                parameters != std::vector<std::string>{prime})
                throw std::runtime_error("incorrect finite-field operator transport");
            auto name = to_app(term)->get_decl()->get_name();
            sort* domain[] = {s, s};
            func_decl_ref opaque(m.mk_func_decl(name, arity, domain, s), m);
            expr_ref counterfeit(m.mk_app(opaque, arity, args), m);
            if (e.tag(to_app(counterfeit), parameters) != 0)
                throw std::runtime_error("uninterpreted finite-field operator acquired a builtin tag");
            parameter extra(1);
            func_decl_info info(ff.get_fid(), kind, 1, &extra);
            func_decl_ref altered(m.mk_func_decl(name, arity, domain, s, info), m);
            expr_ref parameterized(m.mk_app(altered, arity, args), m);
            if (e.tag(to_app(parameterized), parameters) != 0)
                throw std::runtime_error("parameterized finite-field operator acquired a builtin tag");
        }
    }
}

void test_pseudo_boolean_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    pb_util pb(m);
    expr_ref p(m.mk_const("pb-p", m.mk_bool_sort()), m);
    expr_ref q(m.mk_const("pb-q", m.mk_bool_sort()), m);
    expr* args[] = {p, q};
    sort* domain[] = {m.mk_bool_sort(), m.mk_bool_sort()};
    std::ostringstream output;
    exporter e(m, output);
    parameter parameters[] = {parameter(4), parameter(2), parameter(3)};
    for (auto [kind, expected] : {std::pair{OP_PB_GE, 500u}, std::pair{OP_PB_LE, 501u},
                                 std::pair{OP_PB_EQ, 502u}, std::pair{OP_AT_LEAST_K, 503u},
                                 std::pair{OP_AT_MOST_K, 504u}}) {
        bool cardinality = kind == OP_AT_LEAST_K || kind == OP_AT_MOST_K;
        expr_ref term(m.mk_app(pb.get_family_id(), kind, cardinality ? 1 : 3,
                              parameters, 2, args), m);
        std::vector<std::string> values;
        std::vector<std::string> wanted = cardinality ?
            std::vector<std::string>{"4"} : std::vector<std::string>{"4", "2", "3"};
        if (e.tag(to_app(term), values) != expected || values != wanted)
            throw std::runtime_error("incorrect pseudo-Boolean parameter transport");
        func_decl_ref opaque(m.mk_func_decl(to_app(term)->get_decl()->get_name(),
                                           2, domain, m.mk_bool_sort()), m);
        expr_ref counterfeit(m.mk_app(opaque.get(), 2u, args), m);
        if (e.tag(to_app(counterfeit), values) != 0)
            throw std::runtime_error("uninterpreted pseudo-Boolean operator acquired a builtin tag");
    }
    parameter fractions[] = {parameter(rational(3, 2)), parameter(rational(1, 2)), parameter(1)};
    expr_ref fractional(m.mk_app(pb.get_family_id(), OP_PB_GE, 3, fractions, 2, args), m);
    std::vector<std::string> values;
    if (e.tag(to_app(fractional), values) != 520 ||
        values != std::vector<std::string>{"3", "2", "1", "2", "1", "1"})
        throw std::runtime_error("fractional pseudo-Boolean parameters were not retained exactly");
    parameter malformed[] = {parameter(m.mk_bool_sort()), parameter(2), parameter(3)};
    func_decl_info info(pb.get_family_id(), OP_PB_GE, 3, malformed);
    func_decl_ref bad(m.mk_func_decl(symbol("pbge"), 2, domain, m.mk_bool_sort(), info), m);
    expr_ref invalid(m.mk_app(bad.get(), 2u, args), m);
    values.clear();
    if (e.tag(to_app(invalid), values) != 0 || !values.empty())
        throw std::runtime_error("non-numeric pseudo-Boolean parameters acquired a builtin tag");
}

void test_extended_finite_set_names() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    finite_set_util fs(m);
    arith_util arith(m);
    expr_ref low(arith.mk_int(0), m);
    expr_ref high(arith.mk_int(4), m);
    expr_ref range(fs.mk_range(low, high), m);
    expr_ref size(fs.mk_size(range), m);
    std::ostringstream output;
    exporter e(m, output);
    std::vector<std::string> parameters;
    if (e.tag(to_app(range), parameters) != 600 || e.tag(to_app(size), parameters) != 601)
        throw std::runtime_error("incorrect extended finite-set transport tags");
    e.expr_name(size);
    if (output.str().find("dt.") != std::string::npos)
        throw std::runtime_error("finite-set operation acquired a datatype declaration name");
}

void test_boolean_array_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util arrays(m);
    sort_ref carrier(arrays.mk_array_sort(arith.mk_int(), m.mk_bool_sort()), m);
    expr_ref a(m.mk_const("array-boolean-a", carrier), m);
    expr_ref b(m.mk_const("array-boolean-b", carrier), m);
    expr_ref p(m.mk_const("array-boolean-p", m.mk_bool_sort()), m);
    expr_ref q(m.mk_const("array-boolean-q", m.mk_bool_sort()), m);
    expr_ref neg(m.mk_not(p), m);
    expr_ref conjunction(m.mk_and(p, q), m);
    expr_ref disjunction(m.mk_or(p, q), m);
    expr* args[] = {a, b};
    std::ostringstream output;
    exporter e(m, output);
    for (auto [term, expected] : {std::pair{neg.get(), 700u},
                                 std::pair{conjunction.get(), 701u},
                                 std::pair{disjunction.get(), 702u}}) {
        auto* mapped = to_app(term)->get_decl();
        expr_ref application(arrays.mk_map(mapped, mapped->get_arity(), args), m);
        std::vector<std::string> parameters;
        if (e.tag(to_app(application), parameters) != expected || !parameters.empty())
            throw std::runtime_error("incorrect mapped Boolean declaration transport");
    }
    sort* domain[] = {m.mk_bool_sort()};
    func_decl_ref fake(m.mk_func_decl(symbol("not"), 1, domain, m.mk_bool_sort()), m);
    expr_ref application(arrays.mk_map(fake, 1, args), m);
    std::vector<std::string> parameters;
    if (e.tag(to_app(application), parameters) != 0)
        throw std::runtime_error("opaque mapped function acquired a Boolean operator tag");
    expr* set_args[] = {a, b, a};
    for (unsigned count : {1u, 2u, 3u}) {
        expr_ref set_union(m.mk_app(arrays.get_family_id(), OP_SET_UNION, 0, nullptr,
                                   count, set_args), m);
        parameters.clear();
        if (e.tag(to_app(set_union), parameters) != 703 || !parameters.empty())
            throw std::runtime_error("incorrect associative set-union transport");
    }
    parameter wrong_carrier(m.mk_bool_sort());
    func_decl_info info(arrays.get_family_id(), OP_SET_UNION, 1, &wrong_carrier);
    info.set_associative();
    sort* set_domains[] = {carrier, carrier};
    func_decl_ref forged(m.mk_func_decl(symbol("set.union"), 2, set_domains, carrier, info), m);
    expr_ref forged_union(m.mk_app(forged.get(), 2, set_args), m);
    parameters.clear();
    if (e.tag(to_app(forged_union), parameters) != 0)
        throw std::runtime_error("unlinked set-union carrier acquired an interpreted tag");
}

void test_integer_array_function_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util arrays(m);
    sort_ref carrier(arrays.mk_array_sort(arith.mk_int(), arith.mk_int()), m);
    sort* domain[] = {arith.mk_int(), arith.mk_int()};
    func_decl_ref unary(m.mk_func_decl(symbol("array-function"), 1, domain, arith.mk_int()), m);
    func_decl_ref binary(m.mk_func_decl(symbol("array-function-binary"), 2, domain, arith.mk_int()), m);
    expr_ref a(m.mk_const("array-function-a", carrier), m);
    expr_ref b(m.mk_const("array-function-b", carrier), m);
    expr_ref x(m.mk_const("array-function-x", arith.mk_int()), m);
    expr_ref y(m.mk_const("array-function-y", arith.mk_int()), m);
    expr* array_args[] = {a, b};
    expr* scalar_args[] = {x, y};
    std::ostringstream output;
    exporter e(m, output);
    for (func_decl* f : {unary.get(), binary.get()}) {
        std::vector<std::string> expected{std::to_string(f->get_id())};
        std::vector<std::string> parameters;
        expr_ref mapped(arrays.mk_map(f, f->get_arity(), array_args), m);
        if (e.tag(to_app(mapped), parameters) != 706 || parameters != expected)
            throw std::runtime_error("integer array map lost its checked function identity");
        expr_ref applied(m.mk_app(f, f->get_arity(), scalar_args), m);
        parameters.clear();
        if (e.tag(to_app(applied), parameters) != 708 || parameters != expected)
            throw std::runtime_error("integer function application lost its checked identity");
    }
    expr_ref as_array(arrays.mk_as_array(unary), m);
    std::vector<std::string> parameters;
    if (e.tag(to_app(as_array), parameters) != 707 ||
        parameters != std::vector<std::string>{std::to_string(unary->get_id())})
        throw std::runtime_error("as-array lost its checked unary function identity");
    expr_ref sum(arith.mk_add(x, y), m);
    expr_ref interpreted_map(arrays.mk_map(to_app(sum)->get_decl(), 2, array_args), m);
    parameters.clear();
    if (e.tag(to_app(interpreted_map), parameters) != 0)
        throw std::runtime_error("interpreted addition acquired an uninterpreted function identity");
    parameter wrong_parameter(arith.mk_int());
    func_decl_info info(arrays.get_family_id(), OP_ARRAY_MAP, 1, &wrong_parameter);
    sort* array_domain[] = {carrier};
    func_decl_ref forged(m.mk_func_decl(symbol("map"), 1, array_domain, carrier, info), m);
    expr_ref malformed(m.mk_app(forged.get(), 1u, array_args), m);
    parameters.clear();
    if (e.tag(to_app(malformed), parameters) != 0 || !parameters.empty())
        throw std::runtime_error("non-function map parameter acquired a function identity");
}

void test_model_value_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    sort_ref carrier(m.mk_uninterpreted_sort(symbol("model-value-carrier")), m);
    std::ostringstream output;
    exporter e(m, output);
    for (unsigned index : {0u, 1u, 4294967295u}) {
        expr_ref value(m.mk_model_value(index, carrier), m);
        std::vector<std::string> parameters;
        if (e.tag(to_app(value), parameters) != 930 ||
            parameters != std::vector<std::string>{std::to_string(index)})
            throw std::runtime_error("native model-value identity was not preserved");
    }
    expr_ref named(m.mk_const("model.value", carrier), m);
    expr_ref interpreted(m.mk_model_value(0, arith.mk_int()), m);
    for (expr* value : {named.get(), interpreted.get()}) {
        std::vector<std::string> parameters;
        if (e.tag(to_app(value), parameters) == 930)
            throw std::runtime_error("non-carrier model value acquired a finite-context identity");
    }
    parameter wrong_link[] = {parameter(0), parameter(arith.mk_int())};
    func_decl_info info(model_value_family_id, OP_MODEL_VALUE, 2, wrong_link);
    func_decl_ref forged(m.mk_func_decl(symbol("model.value"), 0u, nullptr, carrier, info), m);
    expr_ref malformed(m.mk_const(forged), m);
    std::vector<std::string> parameters;
    if (e.tag(to_app(malformed), parameters) != 0 || !parameters.empty())
        throw std::runtime_error("model-value sort parameter mismatch was accepted");
}

void test_finite_domain_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    datalog::dl_decl_util dl(m);
    sort_ref domain(dl.mk_sort(symbol("transport-domain"), 4), m);
    sort_ref other(dl.mk_sort(symbol("transport-other-domain"), 4), m);
    std::ostringstream output;
    exporter e(m, output);
    if (e.sort_text(domain) == e.sort_text(other) ||
        e.sort_text(domain).find("(ExtensionSymbol 940 4)") == std::string::npos)
        throw std::runtime_error("finite-domain sort identity or cardinality was lost");
    expr_ref one(dl.mk_numeral(1, domain), m);
    expr_ref two(dl.mk_numeral(2, domain), m);
    expr_ref less(dl.mk_lt(one, two), m);
    std::vector<std::string> parameters;
    if (e.tag(to_app(one), parameters) != 940 || parameters != std::vector<std::string>{"1"})
        throw std::runtime_error("finite-domain numeral was not transported");
    parameters.clear();
    if (e.tag(to_app(less), parameters) != 941 || !parameters.empty())
        throw std::runtime_error("finite-domain comparison was not transported");
    for (auto const& n : {rational(-1), rational(1, 2), rational(4)}) {
        parameter ps[] = {parameter(n), parameter(domain.get())};
        func_decl_info info(dl.get_family_id(), datalog::OP_DL_CONSTANT, 2, ps);
        func_decl_ref f(m.mk_func_decl(symbol("N"), 0u, nullptr, domain, info), m);
        expr_ref bad(m.mk_const(f), m);
        parameters.clear();
        if (e.tag(to_app(bad), parameters) != 0 || !parameters.empty())
            throw std::runtime_error("out-of-domain finite-domain numeral was accepted");
    }
    parameter ps[] = {parameter(rational(1)), parameter(other.get())};
    func_decl_info info(dl.get_family_id(), datalog::OP_DL_CONSTANT, 2, ps);
    func_decl_ref f(m.mk_func_decl(symbol("N"), 0u, nullptr, domain, info), m);
    expr_ref bad(m.mk_const(f), m);
    parameters.clear();
    if (e.tag(to_app(bad), parameters) != 0 || !parameters.empty())
        throw std::runtime_error("finite-domain numeral's sort link was ignored");
    sort* signature[] = {domain, domain};
    func_decl_ref named(m.mk_func_decl(symbol("fd.lt"), 2, signature, m.mk_bool_sort()), m);
    expr_ref lookalike(m.mk_app(named, one.get(), two.get()), m);
    parameters.clear();
    if (e.tag(to_app(lookalike), parameters) != 0)
        throw std::runtime_error("uninterpreted finite-domain lookalike acquired a builtin tag");
}

void test_regex_membership_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    seq_util seq(m);
    arith_util arith(m);
    std::ostringstream output;
    exporter e(m, output);
    for (sort* s : {seq.str.mk_string_sort(), seq.str.mk_seq(arith.mk_int())}) {
        sort* re = seq.re.mk_re(s);
        expr_ref x(m.mk_const(symbol("membership-word"), s), m);
        expr_ref r(m.mk_const(symbol("membership-language"), re), m);
        expr_ref membership(seq.re.mk_in_re(x, r), m);
        std::vector<std::string> parameters;
        if (e.tag(to_app(membership), parameters) != 442 || !parameters.empty())
            throw std::runtime_error("incorrect regex membership transport");
        sort* domain[] = {s, re};
        func_decl_ref named(m.mk_func_decl(symbol("str.in_re"), 2, domain, m.mk_bool_sort()), m);
        expr* args[] = {x.get(), r.get()};
        expr_ref lookalike(m.mk_app(named.get(), 2u, args), m);
        parameters.clear();
        if (e.tag(to_app(lookalike), parameters) != 0)
            throw std::runtime_error("uninterpreted membership namesake acquired a builtin tag");
    }
}

void test_transcendental_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    std::ostringstream output;
    exporter e(m, output);
    expr_ref x(m.mk_const("transcendental-x", arith.mk_real()), m);
    expr_ref pi(arith.mk_pi(), m);
    std::vector<std::string> pi_parameters;
    if (e.tag(to_app(pi), pi_parameters) != 1200 || !pi_parameters.empty())
        throw std::runtime_error("pi lost its checked transport tag");
    e.expr_name(pi);
    expr_ref fake_pi(m.mk_const("pi", arith.mk_real()), m);
    if (e.tag(to_app(fake_pi), pi_parameters))
        throw std::runtime_error("an uninterpreted pi namesake acquired builtin semantics");
    expr_ref_vector terms(m);
    terms.push_back(arith.mk_exp(x));
    terms.push_back(arith.mk_log(x));
    terms.push_back(arith.mk_sin(x));
    terms.push_back(arith.mk_cos(x));
    terms.push_back(arith.mk_tan(x));
    terms.push_back(arith.mk_asin(x));
    terms.push_back(arith.mk_acos(x));
    terms.push_back(arith.mk_atan(x));
    terms.push_back(arith.mk_sinh(x));
    terms.push_back(arith.mk_cosh(x));
    terms.push_back(arith.mk_tanh(x));
    terms.push_back(arith.mk_asinh(x));
    terms.push_back(arith.mk_acosh(x));
    terms.push_back(arith.mk_atanh(x));
    char const* names[] = {"exp", "log", "sin", "cos", "tan", "asin", "acos",
                          "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh"};
    for (unsigned i = 0; i < terms.size(); ++i) {
        expr* term = terms.get(i);
        std::vector<std::string> parameters;
        if (e.tag(to_app(term), parameters) != 1201 + i || !parameters.empty())
            throw std::runtime_error("transcendental declaration lost its checked transport tag");
        e.expr_name(term);
        sort* domain[] = {arith.mk_real()};
        func_decl_ref namesake(m.mk_func_decl(symbol(names[i]), 1, domain, arith.mk_real()), m);
        expr_ref fake(m.mk_app(namesake, x.get()), m);
        if (e.tag(to_app(fake), parameters))
            throw std::runtime_error("an uninterpreted transcendental namesake acquired builtin semantics");
        if (output.str().find(std::string("decl_name = \"") + names[i] + "\"") == std::string::npos)
            throw std::runtime_error("transcendental transport lost its canonical declaration name");
    }
}

void test_complex_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    std::ostringstream output;
    exporter e(m, output);
    sort* real = arith.mk_real();
    sort* complex = arith.mk_complex();
    if (e.sort_text(complex) != "(SortApp (ExtensionSymbol 1100 0) [])")
        throw std::runtime_error("complex sort lost its checked structural descriptor");
    sort_ref namesake(m.mk_uninterpreted_sort(symbol("Complex")), m);
    if (e.sort_text(namesake) == e.sort_text(complex))
        throw std::runtime_error("an uninterpreted complex sort acquired builtin semantics");
    expr_ref re(m.mk_const("complex-re", real), m);
    expr_ref im(m.mk_const("complex-im", real), m);
    expr_ref value(arith.mk_complex(re, im), m);
    expr_ref projected_re(arith.mk_real_part(value), m);
    expr_ref projected_im(arith.mk_imag_part(value), m);
    for (auto [term, expected] : {std::pair{value.get(), 1100u},
                                 std::pair{projected_re.get(), 1101u},
                                 std::pair{projected_im.get(), 1102u}}) {
        std::vector<std::string> parameters;
        if (e.tag(to_app(term), parameters) != expected || !parameters.empty())
            throw std::runtime_error("complex declaration lost its checked transport tag");
        e.expr_name(term);
    }
    for (auto const* name : {"complex.make", "complex.real", "complex.imag"}) {
        bool constructor = std::string(name) == "complex.make";
        sort* signature[] = {constructor ? real : complex, real};
        func_decl_ref declaration(m.mk_func_decl(symbol(name), constructor ? 2 : 1,
                                                signature, constructor ? complex : real), m);
        expr* args[] = {constructor ? re.get() : value.get(), im.get()};
        expr_ref term(m.mk_app(declaration.get(), constructor ? 2u : 1u, args), m);
        std::vector<std::string> parameters;
        if (e.tag(to_app(term), parameters) != 0)
            throw std::runtime_error("an uninterpreted complex namesake acquired a builtin tag");
    }
    for (auto const* name : {"complex.make", "complex.real", "complex.imag"})
        if (output.str().find(std::string("decl_name = \"") + name + "\"") == std::string::npos)
            throw std::runtime_error("complex transport lost a canonical declaration name");
}

void test_quadratic_algebraic_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    auto& am = arith.am();
    expr_ref_vector literals(m);
    auto check = [&](algebraic_numbers::anum const& value, bool supported, bool negative, rational const& radicand = rational(0)) {
        expr_ref literal(arith.mk_numeral(am, value, false), m);
        literals.push_back(literal);
        std::ostringstream output;
        exporter e(m, output);
        e.expr_name(literal);
        std::string text = output.str();
        bool power = text.find("interp = Some 40") != std::string::npos;
        if (power != supported)
            throw std::runtime_error("quadratic algebraic literal lost its checked root representation");
        if (supported && (text.find("RootObject") != std::string::npos ||
                          (text.find("interp = Some 25") != std::string::npos) != negative ||
                          text.find("int_params = [" + numerator(radicand).to_string() + "; " +
                                    denominator(radicand).to_string() + "]") == std::string::npos ||
                          text.find("int_params = [1; 2]") == std::string::npos))
            throw std::runtime_error("quadratic algebraic root selection was not preserved");
    };
    for (int n : {2, 3}) {
        scoped_anum source(am), root(am);
        am.set(source, n);
        am.root(source, 2, root);
        check(root, true, false, rational(n));
        am.neg(root);
        check(root, true, true, rational(n));
    }
    scoped_anum source(am), root(am), shifted(am), one(am);
    for (rational const& n : {rational(1, 2), rational(3, 2), rational(2, 3)}) {
        am.set(source, n.to_mpq());
        am.root(source, 2, root);
        check(root, true, false, n);
        am.neg(root);
        check(root, true, true, n);
    }
    am.set(source, 2);
    am.root(source, 3, root);
    check(root, false, false);
    am.root(source, 2, root);
    am.set(one, 1);
    am.add(root, one, shifted);
    check(shifted, false, false);
    am.set(source, rational("36893488147419103232").to_mpq());
    am.root(source, 2, root);
    check(root, false, false);
    am.set(source, (rational(1) / rational("36893488147419103232")).to_mpq());
    am.root(source, 2, root);
    check(root, false, false);
    expr_ref named(m.mk_const("RootObject", arith.mk_real()), m);
    std::ostringstream output;
    exporter e(m, output);
    e.expr_name(named);
    if (output.str().find("interp = Some 40") != std::string::npos)
        throw std::runtime_error("an opaque algebraic namesake acquired root semantics");
}

void test_indexed_integer_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    std::ostringstream output;
    exporter e(m, output);
    sort* integer = arith.mk_int();
    sort* domains[] = {integer, integer};
    expr_ref x(m.mk_const("indexed-x", integer), m), y(m.mk_const("indexed-y", integer), m);
    expr_ref_vector exported(m);
    struct sample { decl_kind kind; unsigned tag; char const* name; };
    for (auto const& s : {sample{OP_ARITH_BAND, 41, "int.band"},
                          sample{OP_ARITH_SHL, 42, "int.shl"},
                          sample{OP_ARITH_LSHR, 43, "int.lshr"},
                          sample{OP_ARITH_ASHR, 44, "int.ashr"}}) {
        for (unsigned width : {0u, 1u, 8u, 65u, 4096u}) {
            parameter index(width);
            func_decl_ref declaration(m.mk_func_decl(arith.get_family_id(), s.kind, 1, &index,
                                                     2, domains, integer), m);
            expr_ref term(m.mk_app(declaration.get(), x.get(), y.get()), m);
            exported.push_back(term);
            std::vector<std::string> parameters;
            if (e.tag(to_app(term), parameters) != s.tag ||
                parameters != std::vector<std::string>{std::to_string(width)})
                throw std::runtime_error("incorrect indexed integer parameter transport");
            e.expr_name(term);
            if (output.str().find(std::string("decl_name = \"") + s.name + "\"") == std::string::npos)
                throw std::runtime_error("incorrect indexed integer canonical name");
        }
        parameter negative_width(-1);
        func_decl_ref invalid(m.mk_func_decl(arith.get_family_id(), s.kind, 1, &negative_width,
                                            2, domains, integer), m);
        expr_ref invalid_term(m.mk_app(invalid.get(), x.get(), y.get()), m);
        std::vector<std::string> invalid_parameters;
        if (e.tag(to_app(invalid_term), invalid_parameters) != 0 || !invalid_parameters.empty())
            throw std::runtime_error("negative indexed width was interpreted");
        for (char const* name : {s.name, s.name + 4}) {
            func_decl_ref declaration(m.mk_func_decl(symbol(name), 2, domains, integer), m);
            expr_ref term(m.mk_app(declaration.get(), x.get(), y.get()), m);
            std::vector<std::string> parameters;
            if (e.tag(to_app(term), parameters) != 708 ||
                parameters != std::vector<std::string>{std::to_string(declaration->get_id())})
                throw std::runtime_error("uninterpreted name spoofed indexed integer transport");
        }
    }
}

void test_bit_predicate_parameters() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    bv_util bv(m);
    std::ostringstream output;
    exporter e(m, output);
    for (auto [width, index] : {std::pair{1u, 0u}, std::pair{13u, 12u}, std::pair{65u, 64u}}) {
        expr_ref x(m.mk_const("bit-predicate-x", bv.mk_sort(width)), m);
        expr_ref predicate(bv.mk_bit2bool(x, index), m);
        std::vector<std::string> parameters;
        if (e.tag(to_app(predicate), parameters) != 127 ||
            parameters != std::vector<std::string>{std::to_string(width), std::to_string(index)})
            throw std::runtime_error("incorrect bit predicate parameter transport");
    }
}

void test_indexed_bitwise_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util arith(m);
    expr_ref x(m.mk_const("indexed-x", arith.mk_int()), m);
    expr_ref y(arith.mk_int(2), m);
    std::ostringstream output;
    exporter e(m, output);
    for (unsigned width : {0u, 1u, 8u, 64u}) {
        parameter p(width);
        expr* args[] = {x, y};
        for (auto [kind, tag] : {std::pair{OP_ARITH_BAND, 41u},
                                 std::pair{OP_ARITH_SHL, 42u},
                                 std::pair{OP_ARITH_LSHR, 43u},
                                 std::pair{OP_ARITH_ASHR, 44u}}) {
            expr_ref term(m.mk_app(arith.get_family_id(), kind, 1, &p, 2, args), m);
            std::vector<std::string> parameters;
            if (e.tag(to_app(term), parameters) != tag ||
                parameters != std::vector<std::string>{std::to_string(width)})
                throw std::runtime_error("indexed integer bitwise width or identity was lost");
        }
    }
    sort* signature[] = {arith.mk_int(), arith.mk_int()};
    func_decl_ref named(m.mk_func_decl(symbol("band"), 2, signature, arith.mk_int()), m);
    expr_ref lookalike(m.mk_app(named, x.get(), y.get()), m);
    std::vector<std::string> parameters;
    if (unsigned tag = e.tag(to_app(lookalike), parameters); tag >= 41 && tag <= 44)
        throw std::runtime_error("uninterpreted indexed bitwise lookalike acquired a builtin tag");
    for (int width : {-1, -8}) {
        parameter p(width);
        func_decl_info info(arith.get_family_id(), OP_ARITH_BAND, 1, &p);
        func_decl_ref forged(m.mk_func_decl(symbol("band"), 2, signature, arith.mk_int(), info), m);
        expr_ref term(m.mk_app(forged, x.get(), y.get()), m);
        parameters.clear();
        if (e.tag(to_app(term), parameters) != 0 || !parameters.empty())
            throw std::runtime_error("invalid indexed bitwise width was accepted");
    }
}

void test_legacy_div0_transport() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    bv_util bv(m);
    std::ostringstream output;
    exporter e(m, output);
    for (unsigned width : {1u, 8u, 65u}) {
        expr_ref x(m.mk_const("legacy-div0-x", bv.mk_sort(width)), m);
        for (auto [kind, tag] : {std::pair{OP_BUDIV0, 164u}, std::pair{OP_BUREM0, 165u},
                                 std::pair{OP_BSDIV0, 166u}, std::pair{OP_BSREM0, 167u},
                                 std::pair{OP_BSMOD0, 168u}}) {
            expr_ref term(m.mk_app(bv.get_family_id(), kind, x.get()), m);
            std::vector<std::string> parameters;
            if (e.tag(to_app(term), parameters) != tag ||
                parameters != std::vector<std::string>{std::to_string(width)})
                throw std::runtime_error("legacy bit-vector zero-function identity was lost");
        }
        sort* signature[] = {bv.mk_sort(width)};
        func_decl_ref named(m.mk_func_decl(symbol("bvudiv0"), 1, signature, bv.mk_sort(width)), m);
        expr_ref lookalike(m.mk_app(named, x.get()), m);
        std::vector<std::string> parameters;
        if (e.tag(to_app(lookalike), parameters) != 0)
            throw std::runtime_error("uninterpreted div0 lookalike acquired a builtin tag");
    }
}
}

void tst_arena_unit_tests(char** argv, int argc, int& i) {
    if (i + 2 >= argc) throw std::runtime_error("arena_unit_tests needs cases.tsv and output-directory");
    test_rotation_parameters();
    try {
        test_complex_transport();
        test_transcendental_transport();
        test_quadratic_algebraic_transport();
        test_indexed_integer_transport();
    }
    catch (std::exception const& ex) {
        std::cerr << ex.what() << std::endl;
        throw;
    }
    test_bit_predicate_parameters();
    test_regex_membership_transport();
    test_arithmetic_cast_transport();
    test_floating_point_transport();
    test_finite_field_transport();
    test_pseudo_boolean_transport();
    test_extended_finite_set_names();
    test_boolean_array_transport();
    test_integer_array_function_transport();
    test_model_value_transport();
    test_finite_domain_transport();
    test_indexed_bitwise_transport();
    test_legacy_div0_transport();
    std::ifstream input(argv[++i]);
    std::filesystem::path directory(argv[++i]);
    if (!input) throw std::runtime_error("cannot open arena cases");
    std::filesystem::create_directories(directory);
    std::ofstream results(directory / "native.tsv");
    std::string line;
    while (std::getline(input, line)) {
        std::vector<std::string> fields;
        std::istringstream row(line);
        for (std::string field; std::getline(row, field, '\t');) fields.push_back(field);
        if (fields.size() != 6) throw std::runtime_error("invalid arena case row");
        std::string const& id = fields[0];
        auto start = std::chrono::steady_clock::now();
        try {
            ast_manager m(ast_config{PGM_ENABLED});
            reg_decl_plugins(m);
            scoped_rlimit limit(m.limit(), 2000000);
            cmd_context ctx(false, &m);
            ctx.set_ignore_check(true);
            arith_util arith(m);
            sort* integer = arith.mk_int();
            sort* domains[] = {integer, integer};
            parameter width(8), divisor(3);
            for (auto [name, kind] : {std::pair{"arena_band8", OP_ARITH_BAND},
                                     std::pair{"arena_shl8", OP_ARITH_SHL},
                                     std::pair{"arena_lshr8", OP_ARITH_LSHR},
                                     std::pair{"arena_ashr8", OP_ARITH_ASHR}}) {
                func_decl_ref decl(m.mk_func_decl(arith.get_family_id(), kind, 1, &width, 2, domains, integer), m);
                ctx.insert(symbol(name), decl);
            }
            func_decl_ref divides(m.mk_func_decl(arith.get_family_id(), OP_IDIVIDES, 1, &divisor, 1, domains, m.mk_bool_sort()), m);
            ctx.insert(symbol("arena_divisible3"), divides);
            std::istringstream script(fields[3] + "(assert (= " + fields[4] + " " + fields[5] + "))");
            if (!parse_smt2_commands(ctx, script) || ctx.assertions().size() != 1)
                throw std::runtime_error("fixture parse failed");
            expr *source = nullptr, *expected = nullptr;
            if (!m.is_eq(ctx.assertions().get(0), source, expected)) throw std::runtime_error("fixture is not equality");
            params_ref params;
            bool exact = false;
            bool model_values = false;
            unsigned native_fixture = 0;
            std::istringstream options(fields[2]);
            for (std::string option; options >> option;) {
                auto colon = option.find(':');
                auto key = option.substr(0, colon), value = option.substr(colon + 1);
                if (key == "fixture_exact") { exact = value == "true"; continue; }
                if (key == "fixture_model_values") { model_values = value == "true"; continue; }
                if (key == "fixture_native") { native_fixture = std::stoul(value); continue; }
                if (value == "true" || value == "false") params.set_bool(key.c_str(), value == "true");
                else params.set_uint(key.c_str(), std::stoul(value));
            }
            expr_ref held_source(source, m), held_expected(expected, m);
            if (native_fixture) {
                if (!arena_bv_fixture(native_fixture, m, held_source, held_expected) &&
                    !arena_seq_fixture(native_fixture, m, held_source, held_expected) &&
                    !arena_theory_fixture(native_fixture, m, held_source, held_expected))
                    throw std::runtime_error("unknown native fixture");
                source = held_source; expected = held_expected;
            }
            if (model_values) {
                expr_safe_replace replace(m);
                ptr_vector<expr> todo;
                todo.push_back(source); todo.push_back(expected);
                expr_mark seen;
                while (!todo.empty()) {
                    expr* e = todo.back(); todo.pop_back();
                    if (seen.is_marked(e)) continue;
                    seen.mark(e, true);
                    if (!is_app(e)) continue;
                    auto* a = to_app(e);
                    if (a->get_num_args() == 0 && a->get_family_id() == null_family_id) {
                        auto name = a->get_decl()->get_name().str();
                        if (name == "A" || name == "B") {
                            expr_ref value(m.mk_model_value(name == "A" ? 0 : 1, e->get_sort()), m);
                            replace.insert(e, value);
                        }
                    }
                    for (expr* arg : *a) todo.push_back(arg);
                }
                replace(held_source); replace(held_expected);
                source = held_source; expected = held_expected;
            }
            expr_ref actual(m), normalized_expected(m);
            proof_ref proof(m);
            expr_ref_vector constructor_operands(m);
            if (fields[1] == "arena-construction") {
                if (!is_app(source) || to_app(source)->get_family_id() != arith.get_family_id() ||
                    (to_app(source)->get_decl_kind() != OP_DIV && to_app(source)->get_decl_kind() != OP_IDIV))
                    throw std::runtime_error("unsupported arithmetic constructor");
                auto* decl = to_app(source)->get_decl();
                std::vector<expr*> reverse;
                expr* head = source;
                while (is_app(head) && to_app(head)->get_decl() == decl && to_app(head)->get_num_args() == 2) {
                    if (reverse.size() >= 31) throw std::runtime_error("n-ary construction arity exceeded");
                    reverse.push_back(to_app(head)->get_arg(1));
                    head = to_app(head)->get_arg(0);
                }
                constructor_operands.push_back(head);
                for (auto it = reverse.rbegin(); it != reverse.rend(); ++it)
                    constructor_operands.push_back(*it);
                if (constructor_operands.size() < 3)
                    throw std::runtime_error("n-ary construction needs at least three operands");
                arena_engine::rewrite_arena a(m);
                arena_engine::rewrite_arena_bridge bridge(a);
                arena_engine::rewrite_builder builder(a, params);
                vector<arena_engine::node_id> operands;
                for (auto* operand : constructor_operands) operands.push_back(bridge.import_expr(operand));
                actual = bridge.export_expr(builder.mk_arith(decl->get_decl_kind(), {operands.size(), operands.data()}));
                if (actual != source) throw std::runtime_error("constructor disagrees with native AST left folding");
                proof = m.mk_reflexivity(source);
                normalized_expected = expected;
            }
            else if (fields[1] == "native-helper") {
                if (!arena_seq_rewrite(native_fixture, m, source, actual, params))
                    throw std::runtime_error("native helper declined fixture");
                proof = m.mk_rewrite(source, actual);
                normalized_expected = expected;
            }
            else if (fields[1] == "legacy-local") {
                th_rewriter rw(m, params);
                auto* a = to_app(source);
                actual = rw.mk_app(a->get_decl(), a->get_num_args(), a->get_args());
                proof = m.mk_rewrite(source, actual);
                normalized_expected = expected;
            }
            else if (fields[1] == "legacy-arith-local") {
                arith_rewriter rw(m, params);
                auto* a = to_app(source);
                br_status status = m.is_eq(source) ? rw.mk_eq_core(a->get_arg(0), a->get_arg(1), actual) :
                    rw.mk_app_core(a->get_decl(), a->get_num_args(), a->get_args(), actual);
                if (status == BR_FAILED) throw std::runtime_error("local arithmetic reducer declined fixture");
                proof = m.mk_rewrite(source, actual);
                normalized_expected = expected;
            }
            else if (fields[1] == "certified") {
                arena_engine::rewrite_arena a(m);
                arena_engine::rewrite_arena_bridge bridge(a);
                arena_engine::rewrite_builder builder(a);
                arena_engine::certified_basic_rewriter basic(builder, params);
                arena_engine::certified_arith_rewriter arithmetic(builder, params);
                arena_engine::certified_bv_rewriter bitvectors(builder, params);
                arena_engine::certified_seq_rewriter sequences(builder, params);
                arena_engine::certified_finite_set_rewriter finite_sets(builder, params);
                arena_engine::certified_fpa_rewriter floating_point(builder, params);
                arena_engine::certified_array_rewriter arrays(builder, params);
                auto id = bridge.import_expr(source);
                auto family = to_app(source)->get_family_id();
                arena_engine::certified_rewriter_plugin* plugin = nullptr;
                if (family == m.get_basic_family_id()) plugin = &basic;
                if (family == arith_util(m).get_family_id()) plugin = &arithmetic;
                if (family == bv_util(m).get_family_id()) plugin = &bitvectors;
                if (family == seq_util(m).get_family_id()) plugin = &sequences;
                bool sequence_equality = m.is_eq(source) &&
                    (seq_util(m).is_seq(to_app(source)->get_arg(0)->get_sort()) ||
                     seq_util(m).is_re(to_app(source)->get_arg(0)->get_sort()));
                if (sequence_equality) plugin = &sequences;
                bool finite_set_equality = m.is_eq(source) &&
                    finite_set_util(m).is_finite_set(to_app(source)->get_arg(0)->get_sort());
                if (family == finite_sets.get_family_id() || finite_set_equality) plugin = &finite_sets;
                bool floating_point_equality = m.is_eq(source) &&
                    (fpa_util(m).is_float(to_app(source)->get_arg(0)->get_sort()) ||
                     fpa_util(m).is_rm(to_app(source)->get_arg(0)->get_sort()));
                if (family == floating_point.get_family_id() || floating_point_equality) plugin = &floating_point;
                bool array_equality = m.is_eq(source) &&
                    array_util(m).is_array(to_app(source)->get_arg(0)->get_sort());
                if (family == arrays.get_family_id() || array_equality) plugin = &arrays;
                if (!plugin) throw std::runtime_error("no certified producer for fixture family");
                arena_engine::node_id target;
                auto reduction = sequence_equality || finite_set_equality || floating_point_equality || array_equality ?
                    plugin->reduce_eq(a.arg(id, 0), a.arg(id, 1), target) :
                    plugin->reduce(id, target);
                if (reduction.first == BR_FAILED && array_equality)
                    reduction = basic.reduce(id, target);
                auto [status, label] = reduction;
                if (status == BR_FAILED) throw std::runtime_error("certified producer declined fixture");
                actual = bridge.export_expr(target);
                a.replace(id, target, label);
                proof = a.extract_proof(id);
                normalized_expected = expected;
            }
            else if (fields[1] == "arena") {
                // The replay matrix covers the arena engine with its certified producers, which
                // are opt-in for ordinary callers.
                if (!params.contains("arena_certified")) params.set_bool("arena_certified", true);
                arena_engine::arena_rewriter rw(m, params);
                rw.set_order_eq(params.get_bool("sort_eq", false));
                rw(source, actual, proof);
                if (exact) normalized_expected = expected; else rw(expected, normalized_expected);
            }
            else {
                th_rewriter rw(m, params);
                rw(source, actual, proof);
                if (exact) normalized_expected = expected; else rw(expected, normalized_expected);
            }
            params_ref pp;
            pp.set_bool("flat_assoc", false);
            pp.set_uint("max_depth", UINT_MAX);
            pp.set_uint("max_num_lines", UINT_MAX);
            std::ofstream display(directory / (id + ".actual.smt2"));
            display << mk_ismt2_pp(actual, m, pp) << '\n';
            std::ofstream expected_display(directory / (id + ".expected.smt2"));
            expected_display << mk_ismt2_pp(normalized_expected, m, pp) << '\n';
            std::ofstream source_display(directory / (id + ".source.smt2"));
            source_display << mk_ismt2_pp(source, m, pp) << '\n';
            bool matches = actual == normalized_expected || (!exact && m.are_equal(actual, normalized_expected)) ||
                normal_form_key(m, actual, !exact) == normal_form_key(m, normalized_expected, !exact);
            if (!proof || m.get_fact(proof) != m.mk_eq(source, actual)) throw std::runtime_error("wrong proof conclusion");
            expr_ref_vector conditions(m);
            proof_checker checker(m);
            if (!checker.check(proof, conditions)) throw std::runtime_error("native proof checker rejected");
            std::ofstream saved(directory / (id + ".proof"));
            saved << mk_ismt2_pp(proof, m, pp) << '\n';
            if (!has_quantifiers(source) && !has_quantifiers(actual)) {
                std::ofstream external(directory / (id + ".proof.json"));
                external_exporter(m, external).write(proof, source, actual);
            }
            std::ostringstream fixture;
            fixture << "let fixture_" << id << " () : (proof & expr & expr) =\n";
            exporter replay(m, fixture);
            std::string before = constructor_operands.empty() ? replay.expr_name(source) :
                replay.nary_division_source(to_app(source)->get_decl(), constructor_operands);
            std::string after = replay.expr_name(actual);
            std::string root;
            if (constructor_operands.empty()) root = replay.proof_name(proof);
            else {
                root = "constructor_proof";
                fixture << "  let " << root << " : proof = Rewrite " << before << ' ' << after << " in\n";
            }
            fixture << "  (" << root << ", " << before << ", " << after << ")\n";
            std::ofstream fst(directory / (id + ".fst.inc"));
            fst << fixture.str();
            results << id << '\t' << (!matches ? "MISMATCH" :
                actual == source && constructor_operands.empty() ? "NO_REWRITE" : "PASS") << '\t' << conditions.size();
        }
        catch (z3_exception const& ex) { results << id << "\tERROR\t" << ex.what(); }
        catch (std::exception const& ex) { results << id << "\tERROR\t" << ex.what(); }
        auto elapsed = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count();
        results << '\t' << elapsed << '\n';
        results.flush();
    }
}
