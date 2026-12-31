/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "params/bool_rewriter_params.hpp"
#include "params/bv_rewriter_params.hpp"
#include "ast/arena/arena_bv_rewriter.h"
#include <algorithm>
#include <limits>
#include <optional>
#include <stdexcept>

namespace arena {

rational bv_rewriter::signed_value(rational const& value, unsigned w) const {
    rational normalized = mod2k(value, w);
    return normalized >= pow2(w - 1) ? normalized - pow2(w) : normalized;
}

bool bv_rewriter::concat_changes(argument_view args) const {
    if (args.size() < 2) return true;
    func_decl* prior = nullptr;
    node_id prior_node;
    auto fid = b.bv.get_family_id();
    for (auto n : args) {
        auto* d = b.a.app_decl(n);
        if (d && d->get_family_id() != fid) d = nullptr;
        auto k = d ? d->get_decl_kind() : LAST_BV_OP;
        if (k == OP_CONCAT) return true;
        bool numeral = k == OP_BV_NUM || k == OP_BIT0 || k == OP_BIT1;
        if (numeral && prior) {
            auto pk = prior->get_decl_kind();
            if (pk == OP_BV_NUM || pk == OP_BIT0 || pk == OP_BIT1) return true;
        }
        if (k == OP_EXTRACT && prior && prior->get_decl_kind() == OP_EXTRACT &&
            prior->get_parameter(1).get_int() == d->get_parameter(0).get_int() + 1 &&
            b.equal(b.a.arg(prior_node, 0), b.a.arg(n, 0)))
            return true;
        prior = d;
        prior_node = n;
    }
    return false;
}

node_id bv_rewriter::concat(argument_view args) {
    sbuffer<node_id, 16> todo, pieces;
    for (unsigned i = args.size(); i > 0; --i) todo.push_back(args[i - 1]);
    // Adjacent numerals and contiguous extracts of one term are fused as a run and built
    // once when the run ends, rather than allocating every pairwise intermediate.
    enum class run_kind { none, numeral, extraction } run = run_kind::none;
    unsigned run_length = 0, run_width = 0, high = 0, low = 0;
    rational value;
    node_id run_node, run_term;
    auto flush = [&]() {
        if (run == run_kind::none) return;
        if (run_length == 1) pieces.push_back(run_node);
        else if (run == run_kind::numeral) pieces.push_back(b.bv_number(value, run_width));
        else pieces.push_back(extract_node(high, low, run_term));
        run = run_kind::none;
    };
    while (!todo.empty()) {
        auto n = todo.back(); todo.pop_back();
        if (b.is_bv(n, OP_CONCAT)) {
            for (unsigned i = b.a.num_args(n); i > 0; --i) todo.push_back(b.a.arg(n, i - 1));
            continue;
        }
        rational v;
        if (b.bv_numeral(n, v)) {
            unsigned w = width(n);
            if (run == run_kind::numeral) {
                value = value * pow2(w) + v;
                run_width += w;
                ++run_length;
                continue;
            }
            flush();
            run = run_kind::numeral;
            value = v;
            run_width = w;
            run_node = n;
            run_length = 1;
            continue;
        }
        if (b.is_bv(n, OP_EXTRACT)) {
            auto* d = b.a.get_decl(n);
            unsigned h = d->get_parameter(0).get_int(), l = d->get_parameter(1).get_int();
            auto term = b.a.arg(n, 0);
            if (run == run_kind::extraction && low == h + 1 && b.equal(run_term, term)) {
                low = l;
                ++run_length;
                continue;
            }
            flush();
            run = run_kind::extraction;
            high = h;
            low = l;
            run_term = term;
            run_node = n;
            run_length = 1;
            continue;
        }
        flush();
        pieces.push_back(n);
    }
    flush();
    if (pieces.size() == 1) return pieces[0];
    return b.mk_bv(OP_CONCAT, pieces);
}

// Builds extract(n) with only constant-time folds. Results are returned for full
// normalization, so the remaining extract node is reduced one level at a time and
// memoized, instead of being pushed recursively through a shared DAG.
node_id bv_rewriter::extract_node(unsigned high, unsigned low, node_id n) {
    if (low == 0 && high + 1 == width(n)) return n;
    rational value;
    if (b.bv_numeral(n, value)) return b.bv_number(div(value, pow2(low)), high - low + 1);
    if (b.is_bv(n, OP_EXTRACT)) {
        unsigned offset = b.a.get_decl(n)->get_parameter(1).get_int();
        parameter nested[] = {parameter(high + offset), parameter(low + offset)};
        return b.mk_bv(OP_EXTRACT, {b.a.arg(n, 0)}, 2, nested);
    }
    parameter params[] = {parameter(high), parameter(low)};
    return b.mk_bv(OP_EXTRACT, {n}, 2, params);
}

// Extract declarations probed by the slice rules, created once per (sort, high, low).
func_decl* bv_rewriter::extract_decl(unsigned high, unsigned low, sort* s) {
    uint64_t key = (uint64_t(s->get_id()) << 40) ^ (uint64_t(high) << 20) ^ low;
    func_decl* d = nullptr;
    if (m_extract_decls.find(key, d) && d->get_domain(0) == s &&
        d->get_parameter(0).get_int() == static_cast<int>(high) && d->get_parameter(1).get_int() == static_cast<int>(low))
        return d;
    parameter ps[] = {parameter(high), parameter(low)};
    d = b.m.mk_func_decl(b.bv.get_family_id(), OP_EXTRACT, 2, ps, 1, &s);
    m_pinned_decls.push_back(d);
    m_extract_decls.insert(key, d);
    return d;
}

bool bv_rewriter::single_use(node_id n) const {
    return !b.a.has_ge2_parent(n);
}

node_id bv_rewriter::extract(unsigned high, unsigned low, node_id n) {
    if (low == 0 && high + 1 == width(n)) return n;
    rational value;
    if (b.bv_numeral(n, value)) return b.bv_number(div(value, pow2(low)), high - low + 1);
    parameter params[] = {parameter(high), parameter(low)};
    if (b.is_bv(n, OP_EXTRACT)) {
        unsigned offset = b.a.get_decl(n)->get_parameter(1).get_int();
        parameter nested[] = {parameter(high + offset), parameter(low + offset)};
        return b.mk_bv(OP_EXTRACT, {b.a.arg(n, 0)}, 2, nested);
    }
    if (b.is_bv(n, OP_CONCAT)) {
        unsigned offset = width(n);
        vector<node_id> pieces;
        for (auto child : b.args_view(n)) {
            unsigned w = width(child); offset -= w;
            if (offset > high || offset + w <= low) continue;
            pieces.push_back(extract_node(std::min(high, offset + w - 1) - offset, std::max(low, offset) - offset, child));
        }
        return concat(pieces);
    }
    if (b.is_bv(n, OP_ZERO_EXT) || b.is_bv(n, OP_SIGN_EXT)) {
        auto child = b.a.arg(n, 0);
        unsigned w = width(child);
        if (high < w) return extract_node(high, low, child);
        bool sign = b.is_bv(n, OP_SIGN_EXT);
        unsigned count = high - std::max(low, w) + 1;
        node_id fill;
        if (sign) {
            auto msb = extract_node(w - 1, w - 1, child);
            parameter repeat(count);
            fill = count == 1 ? msb : b.mk_bv(OP_REPEAT, {msb}, 1, &repeat);
        }
        else fill = b.bv_number(rational(0), count);
        if (low >= w) return fill;
        return concat({fill, extract_node(w - 1, low, child)});
    }
    if (b.is_basic(n, OP_ITE)) {
        // As in the legacy rewriter, do not duplicate a shared ite tree. A shared ite is
        // also kept when pushing would build a second ite over non-constant branches.
        auto then_branch = b.a.arg(n, 1), else_branch = b.a.arg(n, 2);
        rational tv, ev;
        bool constant = b.bv_numeral(then_branch, tv) && b.bv_numeral(else_branch, ev);
        if ((single_use(then_branch) || single_use(else_branch) ||
             !b.is_basic(then_branch, OP_ITE) || !b.is_basic(else_branch, OP_ITE)) &&
            (constant || b.can_flatten(n))) {
            auto t = extract_node(high, low, then_branch);
            auto e = extract_node(high, low, else_branch);
            return b.mk_basic(OP_ITE, {b.a.arg(n, 0), t, e});
        }
        return b.mk_bv(OP_EXTRACT, {n}, 2, params);
    }
    auto kind = b.a.get_kind(n) == AST_APP ? b.a.get_decl(n)->get_decl_kind() : LAST_BV_OP;
    bool bitop = b.is_bv(n, OP_BAND) || b.is_bv(n, OP_BOR) || b.is_bv(n, OP_BXOR) || b.is_bv(n, OP_BNOT);
    bool arithmetic = low == 0 && (b.is_bv(n, OP_BADD) || b.is_bv(n, OP_BMUL) || b.is_bv(n, OP_BNEG));
    bool trim = arithmetic;
    if (trim)
        for (auto child : b.args_view(n))
            if (!b.bv_numeral(child, value) && !b.is_bv(child, OP_CONCAT) &&
                !b.is_bv(child, OP_ZERO_EXT) && !b.is_bv(child, OP_SIGN_EXT)) {
                trim = false;
                break;
            }
    if (trim || ((bitop || arithmetic) && opt().bv_extract_prop)) {
        vector<node_id> args;
        for (auto child : b.args_view(n)) args.push_back(extract_node(high, low, child));
        return b.mk_bv(kind, args);
    }
    return b.mk_bv(OP_EXTRACT, {n}, 2, params);
}

node_id bv_rewriter::extension(bool sign, unsigned count, node_id n) {
    if (count == 0) return n;
    rational value;
    if (b.bv_numeral(n, value)) return b.bv_number(sign ? signed_value(value, width(n)) : value, width(n) + count);
    if (b.is_bv(n, sign ? OP_SIGN_EXT : OP_ZERO_EXT)) {
        parameter total(count + b.a.get_decl(n)->get_parameter(0).get_int());
        return b.mk_bv(sign ? OP_SIGN_EXT : OP_ZERO_EXT, {b.a.arg(n, 0)}, 1, &total);
    }
    if (sign && b.is_bv(n, OP_ZERO_EXT) && b.a.get_decl(n)->get_parameter(0).get_int() > 0)
        return extension(false, count + b.a.get_decl(n)->get_parameter(0).get_int(), b.a.arg(n, 0));
    if (!sign) return concat({b.bv_number(rational(0), count), n});
    if (opt().elim_sign_ext) {
        auto msb = extract(width(n) - 1, width(n) - 1, n);
        parameter repeat(count);
        auto fill = count == 1 ? msb : b.mk_bv(OP_REPEAT, {msb}, 1, &repeat);
        return concat({fill, n});
    }
    parameter parameter_count(count);
    return b.mk_bv(OP_SIGN_EXT, {n}, 1, &parameter_count);
}

node_id bv_rewriter::bit(node_id n, unsigned index) {
    auto predicate = [&](node_id child, unsigned position) {
        parameter p(position);
        return b.mk_bv(OP_BIT2BOOL, {child}, 1, &p);
    };
    rational value;
    if (b.bv_numeral(n, value)) return b.boolean(value.get_bit(index));
    if (b.is_bv(n, OP_MKBV)) return b.a.arg(n, index);
    if (b.is_bv(n, OP_EXTRACT)) return predicate(b.a.arg(n, 0), index + b.a.get_decl(n)->get_parameter(1).get_int());
    if (b.is_bv(n, OP_BNOT)) return b.negate(predicate(b.a.arg(n, 0), index));
    // Projecting a bit out of a shared wide bitwise or ite term would copy that term's
    // structure once per projected position. Keep the projection unless at most one
    // operand is symbolic, where it folds to a single projection.
    if (width(n) > 1 && !b.can_flatten(n) &&
        (b.is_bv(n, OP_BAND) || b.is_bv(n, OP_BOR) || b.is_bv(n, OP_BXOR) || b.is_basic(n, OP_ITE))) {
        rational v;
        unsigned symbolic = 0;
        for (unsigned i = b.is_basic(n, OP_ITE) ? 1 : 0, count = b.a.num_args(n); i < count; ++i)
            symbolic += !b.bv_numeral(b.a.arg(n, i), v);
        if (symbolic > 1) {
            parameter position(index);
            return b.mk_bv(OP_BIT2BOOL, {n}, 1, &position);
        }
    }
    if (b.is_bv(n, OP_BAND) || b.is_bv(n, OP_BOR) || b.is_bv(n, OP_BXOR)) {
        decl_kind kind = b.is_bv(n, OP_BAND) ? OP_AND : b.is_bv(n, OP_BOR) ? OP_OR : OP_XOR;
        if (kind == OP_XOR) {
            auto result = predicate(b.a.arg(n, 0), index);
            for (unsigned i = 1, count = b.a.num_args(n); i < count; ++i) {
                auto next = predicate(b.a.arg(n, i), index);
                result = b.mk_basic(OP_XOR, {result, next});
            }
            return result;
        }
        sbuffer<node_id, 3> args;
        for (auto child : b.args_view(n)) args.push_back(predicate(child, index));
        return b.mk_basic(kind, args);
    }
    if (b.is_bv(n, OP_CONCAT)) {
        auto args = b.args_view(n);
        for (unsigned i = args.size(); i > 0; --i) {
            if (index < width(args[i - 1])) return predicate(args[i - 1], index);
            index -= width(args[i - 1]);
        }
    }
    if (b.is_basic(n, OP_ITE)) {
        auto t = predicate(b.a.arg(n, 1), index), e = predicate(b.a.arg(n, 2), index);
        return b.mk_basic(OP_ITE, {b.a.arg(n, 0), t, e});
    }
    parameter position(index);
    return b.mk_bv(OP_BIT2BOOL, {n}, 1, &position);
}

node_id bv_rewriter::bitwise(decl_kind kind, argument_view args, unsigned w) {
    rational all = pow2(w) - rational(1);
    rational constant = kind == OP_BAND ? all : rational(0);
    sbuffer<node_id, 16> todo, symbolic;
    // Allocated only for wide operand lists.
    scoped_ptr<u_map<bool>> seen, complements;
    bool indexed = false;
    for (unsigned i = args.size(); i > 0; --i) todo.push_back(args[i - 1]);
    while (!todo.empty()) {
        auto n = todo.back(); todo.pop_back();
        rational value;
        if (b.bv_numeral(n, value)) {
            constant = kind == OP_BAND ? bitwise_and(constant, value) : kind == OP_BOR ? bitwise_or(constant, value) : bitwise_xor(constant, value);
            continue;
        }
        if (b.is_bv(n, kind) && opt().flat && b.can_flatten(n)) {
            for (unsigned i = b.a.num_args(n); i > 0; --i) todo.push_back(b.a.arg(n, i - 1));
            continue;
        }
        bool duplicate = false;
        // Wide operand lists filter candidates by hash-consed identity, as the legacy
        // rewriter does; the exact scan below runs only on a possible match. Entries
        // removed by XOR cancellation stay indexed, which only costs an unsuccessful scan.
        auto id = [&](node_id x) { return b.a.find(x).index; };
        auto index = [&](node_id x) {
            seen->insert(id(x), true);
            if (b.is_bv(x, OP_BNOT)) complements->insert(id(b.a.arg(x, 0)), true);
        };
        if (symbolic.size() >= 8) {
            if (!indexed) {
                indexed = true;
                seen = alloc(u_map<bool>);
                complements = alloc(u_map<bool>);
                for (auto x : symbolic) index(x);
            }
            bool candidate = seen->contains(id(n)) || complements->contains(id(n)) ||
                             (b.is_bv(n, OP_BNOT) && seen->contains(id(b.a.arg(n, 0))));
            if (!candidate) {
                symbolic.push_back(n);
                index(n);
                continue;
            }
        }
        for (unsigned i = 0; i < symbolic.size(); ++i) {
            auto prior = symbolic[i];
            bool same = b.equal(prior, n);
            bool opposite = (b.is_bv(prior, OP_BNOT) && b.equal(b.a.arg(prior, 0), n)) ||
                            (b.is_bv(n, OP_BNOT) && b.equal(b.a.arg(n, 0), prior));
            if (!same && !opposite) continue;
            duplicate = true;
            if (opposite && kind != OP_BXOR) return b.bv_number(kind == OP_BAND ? rational(0) : all, w);
            if (kind == OP_BXOR) {
                if (opposite) constant = bitwise_xor(constant, all);
                symbolic[i] = symbolic.back(); symbolic.pop_back();
            }
            break;
        }
        if (!duplicate) {
            symbolic.push_back(n);
            if (indexed) index(n);
        }
    }
    if ((kind == OP_BAND && constant.is_zero()) || (kind == OP_BOR && constant == all)) return b.bv_number(constant, w);
    if (kind == OP_BAND && constant != all)
        for (auto n : symbolic) {
            if (!b.is_bv(n, OP_BMUL)) continue;
            unsigned zeros = 0;
            for (auto factor : b.args_view(n)) {
                rational value;
                if (!b.bv_numeral(factor, value)) continue;
                if (value.is_zero()) return b.bv_number(rational(0), w);
                unsigned bits = 0;
                while (bits < w - zeros && !value.get_bit(bits)) {
                    if (!(bits & 255) && !b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    ++bits;
                }
                zeros += bits;
            }
            if (zeros && constant < pow2(zeros))
                return b.bv_number(rational(0), w);
        }
    bool identity = kind == OP_BAND ? constant == all : constant.is_zero();
    if (!identity || symbolic.empty()) symbolic.push_back(b.bv_number(constant, w));
    if ((kind == OP_BOR || kind == OP_BXOR) && symbolic.size() > 1)
        if (auto packed = pack_fields(symbolic, w); packed != node_id{})
            return packed;
    if (opt().bv_sort_ac)
        b.sort_nodes(symbolic);
    return symbolic.size() == 1 ? symbolic[0] : b.mk_bv(kind, symbolic);
}

node_id bv_rewriter::pack_fields(argument_view args, unsigned w) {
    struct field { node_id n; unsigned offset, low, size; };
    vector<field> todo, fields;
    for (auto arg : args) todo.push_back({arg, 0, 0, w});
    unsigned visits = 0;
    while (!todo.empty()) {
        if (++visits > 4096) return {};
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto current = todo.back(); todo.pop_back();
        if (b.is_bv(current.n, OP_CONCAT) && b.can_flatten(current.n)) {
            unsigned offset = current.offset + current.size;
            for (auto child : b.args_view(current.n)) {
                unsigned size = width(child);
                offset -= size;
                todo.push_back({child, offset, 0, size});
            }
            continue;
        }
        rational mask;
        bool known = b.bv_numeral(current.n, mask);
        if (!known && b.is_bv(current.n, OP_BAND))
            for (auto child : b.args_view(current.n)) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                rational value;
                if (!b.bv_numeral(child, value)) continue;
                mask = known ? bitwise_and(mask, value) : value;
                known = true;
            }
        if (known) {
            if (mask.is_zero()) continue;
            current.low = mask.trailing_zeros();
            current.size = mask.get_num_bits() - current.low;
            current.offset += current.low;
        }
        fields.push_back(current);
    }
    if (fields.size() < 2) return {};
    std::sort(fields.begin(), fields.end(), [](field const& x, field const& y) { return x.offset < y.offset; });
    for (unsigned i = 1; i < fields.size(); ++i)
        if (fields[i - 1].offset + fields[i - 1].size > fields[i].offset)
            return {};
    vector<node_id> pieces;
    unsigned offset = w;
    for (unsigned i = fields.size(); i > 0; --i) {
        auto const& part = fields[i - 1];
        unsigned end = part.offset + part.size;
        if (offset > end) pieces.push_back(b.bv_number(rational(0), offset - end));
        pieces.push_back(extract(part.low + part.size - 1, part.low, part.n));
        offset = part.offset;
    }
    if (offset) pieces.push_back(b.bv_number(rational(0), offset));
    return concat(pieces);
}

node_id bv_rewriter::render(monomial const& term, unsigned w) {
    rational modulus = pow2(w);
    rational coefficient = mod(term.coefficient, modulus);
    if (coefficient.is_zero() || term.factors.empty()) return b.bv_number(coefficient, w);
    node_id body = term.factors.size() == 1 ? term.factors[0] : b.mk_bv(OP_BMUL, term.factors);
    if (coefficient.is_one()) return body;
    if (coefficient + rational(1) == modulus) return b.mk_bv(OP_BNEG, {body});
    unsigned shift;
    if (opt().mul2concat && coefficient.is_power_of_two(shift)) {
        auto low = extract(w - shift - 1, 0, body);
        return concat({low, b.bv_number(rational(0), shift)});
    }
    return b.mk_bv(OP_BMUL, {b.bv_number(coefficient, w), body});
}

bv_rewriter::monomial bv_rewriter::monomial_of(argument_view args, rational coefficient, unsigned w) {
    sbuffer<node_id, 3> factors;
    for (auto arg : args) factors.push_back(arg);
    monomial result; result.coefficient = coefficient;
    while (!factors.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = factors.back(); factors.pop_back();
        rational value;
        if (b.bv_numeral(n, value)) result.coefficient *= value;
        else if (b.is_bv(n, OP_BMUL) && b.can_flatten(n)) for (auto child : b.args_view(n)) factors.push_back(child);
        else if (b.is_bv(n, OP_BNEG)) { result.coefficient.neg(); factors.push_back(b.a.arg(n, 0)); }
        else result.factors.push_back(n);
    }
    result.coefficient = mod2k(result.coefficient, w);
    std::sort(result.factors.begin(), result.factors.end(), [&](node_id x, node_id y) { return b.compare(x, y) < 0; });
    return result;
}

bool bv_rewriter::collect(argument_view args, decl_kind kind, unsigned w, vector<monomial>& terms) {
    rational modulus = pow2(w);
    bool combined = false;
    struct item { node_id n; rational coefficient; };
    vector<item> todo;
    for (unsigned i = args.size(); i > 0; --i) todo.push_back({args[i - 1], rational(kind == OP_BNEG || (kind == OP_BSUB && i > 1) ? -1 : 1)});
    constexpr unsigned small_terms = 8;
    scoped_ptr<structural_index> index;
    std::optional<std::unordered_map<uint64_t, vector<unsigned>>> buckets;
    while (!todo.empty()) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto current = todo.back(); todo.pop_back();
        if ((b.is_bv(current.n, OP_BADD) || b.is_bv(current.n, OP_BSUB)) && b.can_flatten(current.n)) {
            bool subtract = b.is_bv(current.n, OP_BSUB);
            for (unsigned i = b.a.num_args(current.n); i > 0; --i)
                todo.push_back({b.a.arg(current.n, i - 1), subtract && i > 1 ? -current.coefficient : current.coefficient});
            continue;
        }
        if (b.is_bv(current.n, OP_BNEG)) { todo.push_back({b.a.arg(current.n, 0), -current.coefficient}); continue; }
        auto term = monomial_of({current.n}, current.coefficient, w);
        // Like legacy poly_rewriter, (* c (+ t_1 ... t_m)) distributes to (+ (* c t_1) ... (* c t_m)),
        // here only over single-use sums, which collect absorbs without copying.
        if (term.factors.size() == 1 && (b.is_bv(term.factors[0], OP_BADD) || b.is_bv(term.factors[0], OP_BSUB)) &&
            b.can_flatten(term.factors[0])) {
            todo.push_back({term.factors[0], term.coefficient});
            continue;
        }
        auto same = [&](monomial const& prior) {
            if (prior.factors.size() != term.factors.size()) return false;
            for (unsigned i = 0; i < term.factors.size(); ++i)
                if (!b.equal(prior.factors[i], term.factors[i])) return false;
            return true;
        };
        auto signature = [&](monomial const& m) {
            uint64_t hash = m.factors.size();
            for (auto factor : m.factors) hash = hash * UINT64_C(1099511628211) ^ index->hash(factor);
            return hash;
        };
        // Few terms are matched directly; structural hashing pays off only for wide sums.
        if (!index && terms.size() >= small_terms) {
            index = alloc(structural_index, b);
            buckets.emplace();
            for (unsigned i = 0; i < terms.size(); ++i)
                (*buckets)[signature(terms[i])].push_back(i);
        }
        monomial* prior = nullptr;
        vector<unsigned>* candidates = nullptr;
        if (index) {
            candidates = &(*buckets)[signature(term)];
            // Bucket mates often share the bounded hash but differ deep in their cones. A
            // budgeted walk over differing child pairs decides most of them; only walks that
            // exhaust the budget consult the memoized cone hashes, whose first use per
            // collect call costs the whole cone.
            auto matches = [&](monomial const& m) {
                constexpr unsigned budget = 32;
                for (unsigned i = 0; i < term.factors.size(); ++i) {
                    auto r = b.try_equal(m.factors[i], term.factors[i], budget);
                    if (r == l_false) return false;
                    if (r == l_undef && !(index->may_equal(m.factors[i], term.factors[i]) &&
                                          b.equal(m.factors[i], term.factors[i])))
                        return false;
                }
                return true;
            };
            for (auto position : *candidates) {
                auto& t = terms[position];
                if (t.factors.size() == term.factors.size() && matches(t)) { prior = &t; break; }
            }
        }
        else {
            for (auto& t : terms)
                if (same(t)) { prior = &t; break; }
        }
        if (prior) {
            prior->coefficient = mod(prior->coefficient + term.coefficient, modulus);
            combined = true;
        }
        else {
            if (candidates) candidates->push_back(terms.size());
            terms.push_back(std::move(term));
        }
    }
    return combined;
}

node_id bv_rewriter::render(vector<monomial> const& terms, unsigned w) {
    vector<node_id> result;
    for (auto const& term : terms) if (!term.coefficient.is_zero()) result.push_back(render(term, w));
    if (result.empty()) return b.bv_number(rational(0), w);
    if (opt().bv_sort_ac)
        b.sort_nodes(result);
    return result.size() == 1 ? result[0] : b.mk_bv(OP_BADD, result);
}

// polynomial renders a sum back to itself when its summands are distinct, already in
// canonical order, and each renders back to itself as a monomial: a plain term (not a
// numeral, negation, product or flattenable sum) with coefficient one, or the negation
// of a plain term with coefficient -1 above width one. Legacy reports such sums unchanged.
// With arena_bv_offset_sum (a2t27) one nonzero numeral summand also renders back to itself
// in place, so offsets such as (bvadd x #x04) skip collect and render.
bool bv_rewriter::sum_changes(argument_view args) const {
    constexpr unsigned small_sum = 8;
    if (args.size() < 2 || args.size() > small_sum) return true;
    rational value;
    bool offset = false;
    auto plain = [&](node_id n) {
        return !b.bv_numeral(n, value) && !b.is_bv(n, OP_BNEG) && !b.is_bv(n, OP_BMUL) &&
               !((b.is_bv(n, OP_BADD) || b.is_bv(n, OP_BSUB)) && b.can_flatten(n));
    };
    auto factor = [&](node_id n) { return b.is_bv(n, OP_BNEG) ? b.a.arg(n, 0) : n; };
    bool wide = b.bv.get_bv_size(b.a.get_sort(args[0])) > 1;
    // A shared summand sharing a term or an offset with another summand is expanded by
    // polynomial (expand_shared).
    auto overlaps = [&](unsigned i) {
        auto s = args[i];
        if (!shared_sum(s) || b.a.num_args(s) > small_sum) return false;
        for (auto inner : b.args_view(s)) {
            bool numeral = b.bv_numeral(inner, value);
            for (unsigned j = 0; j < args.size(); ++j) {
                if (j == i) continue;
                if (numeral ? b.bv_numeral(args[j], value) : b.equal(factor(inner), factor(args[j]))) return true;
            }
        }
        return false;
    };
    for (unsigned i = 0; i < args.size(); ++i)
        if (overlaps(i)) return true;
    for (unsigned i = 0; i < args.size(); ++i) {
        auto n = args[i];
        if (opt().offset_sum && !offset && b.bv_numeral(n, value)) {
            if (value.is_zero()) return true;
            offset = true;
            if (i > 0 && opt().bv_sort_ac && b.compare(args[i - 1], n) > 0) return true;
            continue;
        }
        if (b.is_bv(n, OP_BNEG) ? !wide || !plain(b.a.arg(n, 0)) : !plain(n))
            return true;
        for (unsigned j = 0; j < i; ++j)
            if (b.equal(factor(args[j]), factor(n))) return true;
        if (i > 0 && opt().bv_sort_ac && b.compare(args[i - 1], n) > 0) return true;
    }
    return false;
}

node_id bv_rewriter::polynomial(decl_kind kind, argument_view args, unsigned w) {
    if (kind == OP_BMUL) {
        auto product = monomial_of(args, rational(1), w);
        // Legacy flattens nested products; collect keeps a shared product opaque. Flatten it
        // when the product stays small, so (* (* s t) (* s t)) and (* s s t t) agree.
        {
            constexpr unsigned max_factors = 8;
            unsigned total = 0;
            bool nested = false;
            for (auto f : product.factors) {
                if (b.is_bv(f, OP_BMUL)) { nested = true; total += b.a.num_args(f); }
                else ++total;
            }
            if (nested && total <= max_factors) {
                vector<node_id> flat;
                for (auto f : product.factors) {
                    if (b.is_bv(f, OP_BMUL)) for (auto c : b.args_view(f)) flat.push_back(c);
                    else flat.push_back(f);
                }
                auto coefficient = product.coefficient;
                product = monomial_of(flat, coefficient, w);
            }
        }
        node_id expanded;
        if (opt().som && sum_of_monomials(product, args.size(), w, expanded)) return expanded;
        // Like legacy mk_mul_hoist: (* x (bvshl z u)) --> (bvshl (* x z) u), so products that
        // differ only in where a shift sits share one normal form.
        for (unsigned i = 0; i < product.factors.size(); ++i) {
            auto f = product.factors[i];
            if (!b.is_bv(f, OP_BSHL) || product.coefficient.is_zero() ||
                product.factors.size() + !product.coefficient.is_one() < 2) continue;
            auto shifted = product;
            shifted.factors[i] = b.a.arg(f, 0);
            auto inner = render(shifted, w);
            return b.mk_bv(OP_BSHL, {inner, b.a.arg(f, 1)});
        }
        return render(product, w);
    }
    vector<monomial> terms;
    collect(args, kind, w, terms);
    expand_shared(terms, w);
    if (opt().hoist_mul && hoist_multiplication(terms, w)) {
        vector<node_id> summands;
        for (auto const& t : terms) if (!t.coefficient.is_zero()) summands.push_back(render(t, w));
        if (summands.empty()) return b.bv_number(rational(0), w);
        return summands.size() == 1 ? summands[0] : b.mk_bv(OP_BADD, summands);
    }
    return render(terms, w);
}

// Legacy poly_rewriter hoist_multiplication: two summands sharing a factor merge,
// c1*x*y + c2*x*z --> x*(c1*y + c2*z), each summand merging at most once per pass.
bool bv_rewriter::hoist_multiplication(vector<monomial>& terms, unsigned w) {
    constexpr unsigned max_terms = 64;
    if (terms.size() < 2 || terms.size() > max_terms) return false;
    bool_vector valid(terms.size(), true);
    bool change = false;
    for (unsigned k = 0; k < terms.size(); ++k) {
        if (terms[k].coefficient.is_zero()) continue;
        for (unsigned j = 0; j < k && valid[k]; ++j) {
            if (!valid[j] || terms[j].coefficient.is_zero()) continue;
            bool shares = false;
            for (auto x : terms[j].factors) {
                for (auto y : terms[k].factors)
                    if (b.equal(x, y)) { shares = true; break; }
                if (shares) break;
            }
            if (!shares) continue;
            monomial rest_j, rest_k, merged;
            rest_j.coefficient = terms[j].coefficient;
            rest_k.coefficient = terms[k].coefficient;
            bool_vector used(terms[k].factors.size(), false);
            for (auto x : terms[j].factors) {
                bool found = false;
                for (unsigned i = 0; i < terms[k].factors.size() && !found; ++i)
                    if (!used[i] && b.equal(x, terms[k].factors[i])) used[i] = found = true;
                (found ? merged.factors : rest_j.factors).push_back(x);
            }
            for (unsigned i = 0; i < terms[k].factors.size(); ++i)
                if (!used[i]) rest_k.factors.push_back(terms[k].factors[i]);
            node_id inner = b.mk_bv(OP_BADD, {render(rest_j, w), render(rest_k, w)});
            merged.coefficient = rational(1);
            merged.factors.push_back(inner);
            terms[j] = std::move(merged);
            terms[k].coefficient = rational(0);
            valid[j] = valid[k] = false;
            change = true;
        }
    }
    return change;
}

// Legacy poly_rewriter with som: (* (+ a b) c) --> (+ (* a c) (* b c)), giving up when the
// expansion has more than som_blowup times as many monomials as the product has arguments.
bool bv_rewriter::sum_of_monomials(monomial const& product, unsigned arity, unsigned w, node_id& result) {
    struct choice { node_id n; bool negate; };
    vector<vector<choice>> alternatives;
    bool any = false;
    unsigned total = 1, limit = opt().som_blowup * std::max(arity, 1u);
    for (auto f : product.factors) {
        vector<choice> options;
        if (b.is_bv(f, OP_BADD) || b.is_bv(f, OP_BSUB)) {
            bool subtract = b.is_bv(f, OP_BSUB);
            for (unsigned i = 0; i < b.a.num_args(f); ++i) options.push_back({b.a.arg(f, i), subtract && i > 0});
            any = true;
        }
        else options.push_back({f, false});
        total *= options.size();
        if (total > limit) return false;
        alternatives.push_back(std::move(options));
    }
    if (!any || product.coefficient.is_zero()) return false;
    rational modulus = pow2(w);
    vector<monomial> terms;
    unsigned_vector it(alternatives.size(), 0u);
    sbuffer<node_id, 4> chosen;
    while (true) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        chosen.reset();
        rational coefficient = product.coefficient;
        for (unsigned i = 0; i < alternatives.size(); ++i) {
            auto const& c = alternatives[i][it[i]];
            chosen.push_back(c.n);
            if (c.negate) coefficient.neg();
        }
        auto term = monomial_of(chosen, coefficient, w);
        monomial* prior = nullptr;
        for (auto& t : terms) {
            if (t.factors.size() != term.factors.size()) continue;
            bool same = true;
            for (unsigned i = 0; same && i < term.factors.size(); ++i) same = b.equal(t.factors[i], term.factors[i]);
            if (same) { prior = &t; break; }
        }
        if (prior) prior->coefficient = mod(prior->coefficient + term.coefficient, modulus);
        else terms.push_back(std::move(term));
        unsigned i = 0;
        for (; i < it.size(); ++i) {
            if (++it[i] < alternatives[i].size()) break;
            it[i] = 0;
        }
        if (i == it.size()) break;
    }
    result = render(terms, w);
    return true;
}

bool bv_rewriter::shared_sum(node_id n) const {
    return (b.is_bv(n, OP_BADD) || b.is_bv(n, OP_BSUB)) && !b.can_flatten(n);
}

// collect keeps a shared sum opaque, so it is not copied into every user. Legacy flattens it,
// so (bvsub (bvadd x 16) x) with a shared (bvadd x 16) cancels x, and (bvadd (bvadd x 1) 1)
// merges its offsets. Expand shared summands, recursively and within a summand budget, when
// that does not increase the number of terms, i.e. when terms cancel or merge; the result is
// then no larger than the sums it replaces.
void bv_rewriter::expand_shared(vector<monomial>& terms, unsigned w) {
    constexpr unsigned max_summands = 32;
    auto is_sum = [&](monomial const& t) {
        return t.factors.size() == 1 && (b.is_bv(t.factors[0], OP_BADD) || b.is_bv(t.factors[0], OP_BSUB));
    };
    unsigned live = 0;
    bool any = false;
    for (auto const& t : terms) {
        if (t.coefficient.is_zero()) continue;
        ++live;
        any |= is_sum(t) && shared_sum(t.factors[0]);
    }
    if (!any || live > max_summands) return;
    rational modulus = pow2(w);
    vector<monomial> expanded, todo;
    auto add = [&](monomial const& m) {
        for (auto& e : expanded) {
            if (e.factors.size() != m.factors.size()) continue;
            bool same = true;
            for (unsigned i = 0; same && i < m.factors.size(); ++i) same = b.equal(e.factors[i], m.factors[i]);
            if (same) { e.coefficient = mod(e.coefficient + m.coefficient, modulus); return; }
        }
        expanded.push_back(m);
    };
    for (auto const& t : terms)
        if (!t.coefficient.is_zero()) todo.push_back(t);
    unsigned summands = todo.size();
    while (!todo.empty()) {
        auto t = todo.back(); todo.pop_back();
        if (t.coefficient.is_zero()) continue;
        if (is_sum(t)) {
            node_id s = t.factors[0];
            bool subtract = b.is_bv(s, OP_BSUB);
            summands += b.a.num_args(s);
            if (summands > max_summands) return;
            for (unsigned i = 0; i < b.a.num_args(s); ++i)
                todo.push_back(monomial_of({b.a.arg(s, i)}, subtract && i > 0 ? -t.coefficient : t.coefficient, w));
        }
        else add(t);
    }
    unsigned after = 0;
    for (auto const& e : expanded) after += !e.coefficient.is_zero();
    if (after <= live) terms = std::move(expanded);
}

// Low bits known to be zero (sea's zeroLow), by a depth-bounded structural analysis.
unsigned bv_rewriter::low_zeros(node_id n, unsigned depth) const {
    unsigned w = width(n);
    rational value;
    if (b.bv_numeral(n, value)) return value.is_zero() ? w : value.trailing_zeros();
    if (depth == 0) return 0;
    if (b.is_bv(n, OP_BMUL)) {
        unsigned total = 0;
        for (auto child : b.args_view(n)) total += low_zeros(child, depth - 1);
        return std::min(total, w);
    }
    if (b.is_bv(n, OP_BADD) || b.is_bv(n, OP_BAND) || b.is_bv(n, OP_BOR) || b.is_bv(n, OP_BXOR) || b.is_basic(n, OP_ITE)) {
        // An AND is zero where any operand is; the other operations only where all are.
        bool conjunction = b.is_bv(n, OP_BAND);
        unsigned result = conjunction ? 0 : w;
        auto args = b.args_view(n);
        for (unsigned i = b.is_basic(n, OP_ITE) ? 1 : 0; i < args.size(); ++i) {
            unsigned z = low_zeros(args[i], depth - 1);
            result = conjunction ? std::max(result, z) : std::min(result, z);
            if (result == (conjunction ? w : 0)) break;
        }
        return result;
    }
    if (b.is_bv(n, OP_CONCAT)) {
        auto args = b.args_view(n);
        unsigned total = 0;
        for (unsigned i = args.size(); i-- > 0;) {
            unsigned z = low_zeros(args[i], depth - 1);
            total += z;
            if (z < width(args[i])) break;
        }
        return total;
    }
    if (b.is_bv(n, OP_BSHL) && b.bv_numeral(b.a.arg(n, 1), value))
        return value >= rational(w) ? w : std::min(w, low_zeros(b.a.arg(n, 0), depth - 1) + value.get_unsigned());
    return 0;
}

unsigned bv_rewriter::low_zeros(monomial const& term, unsigned w) const {
    rational c = mod(term.coefficient, pow2(w));
    if (c.is_zero()) return w;
    unsigned total = c.trailing_zeros();
    for (auto f : term.factors) total += low_zeros(f, 4);
    return std::min(total, w);
}

br_status bv_rewriter::normalize_eq(node_id lhs, node_id rhs, node_id& result) {
    auto additive = [&](node_id n) {
        return b.is_bv(n, OP_BADD) || b.is_bv(n, OP_BSUB) || b.is_bv(n, OP_BNEG);
    };
    if (!additive(lhs) && !additive(rhs)) return BR_FAILED;
    // Without numerals, products or two equal summands, collect neither combines terms
    // nor finds an offset, so the equation is left unchanged; check that cheaply first.
    {
        sbuffer<node_id, 8> todo, leaves;
        todo.push_back(lhs);
        todo.push_back(rhs);
        bool simple = true;
        rational value;
        while (simple && !todo.empty()) {
            auto n = todo.back(); todo.pop_back();
            if (((b.is_bv(n, OP_BADD) || b.is_bv(n, OP_BSUB)) && b.can_flatten(n)) || b.is_bv(n, OP_BNEG))
                for (auto child : b.args_view(n)) todo.push_back(child);
            else if (b.is_bv(n, OP_BMUL) || b.bv_numeral(n, value) || leaves.size() >= 8)
                simple = false;
            else {
                for (auto prior : leaves)
                    if (b.equal(prior, n)) { simple = false; break; }
                leaves.push_back(n);
            }
        }
        if (simple) return BR_FAILED;
    }
    unsigned w = width(lhs);
    rational modulus = pow2(w);
    vector<monomial> terms;
    bool combined = collect({lhs, rhs}, OP_BSUB, w, terms);
    bool offset = false;
    for (auto const& term : terms)
        offset |= term.factors.empty() && !term.coefficient.is_zero();
    // A nonzero constant difference with a bit below every term's known zero bits refutes the
    // equation (sea's bv.eq.low-zero2).
    {
        rational constant(0);
        for (auto const& term : terms)
            if (term.factors.empty()) constant += term.coefficient;
        constant = mod(constant, modulus);
        if (!constant.is_zero()) {
            // Every term needs more known zero bits than the constant has; stop at the first that does not.
            unsigned needed = constant.trailing_zeros() + 1;
            bool refuted = true;
            for (auto const& term : terms)
                if (!term.factors.empty() && low_zeros(term, w) < needed) { refuted = false; break; }
            if (refuted) {
                result = b.boolean(false);
                return BR_DONE;
            }
        }
    }
    // Leave irredundant equations available to query-aware variable selection.
    if (!combined && !offset) return BR_FAILED;
    unsigned scores[] = {0, 0};
    for (auto const& term : terms) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (term.factors.empty() || term.coefficient.is_zero()) continue;
        scores[0] += term.coefficient + rational(1) != modulus;
        scores[1] += !term.coefficient.is_one();
    }
    unsigned chosen = terms.size(), score = UINT_MAX;
    for (unsigned i = 0; i < terms.size(); ++i) {
        if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto const& term = terms[i];
        if (term.factors.empty() || term.coefficient.is_zero()) continue;
        bool positive = term.coefficient.is_one();
        if (!positive && term.coefficient + rational(1) != modulus) continue;
        unsigned cost = scores[positive ? 0 : 1] - (w > 1);
        if (cost < score || (cost == score && std::lexicographical_compare(
                term.factors.begin(), term.factors.end(), terms[chosen].factors.begin(), terms[chosen].factors.end(),
                [&](node_id x, node_id y) { return b.compare(x, y) < 0; }))) {
            chosen = i;
            score = cost;
        }
    }
    node_id left, right;
    if (chosen < terms.size()) {
        auto term = terms[chosen];
        rational scale = term.coefficient.is_one() ? rational(-1) : rational(1);
        terms[chosen].coefficient = rational(0);
        term.coefficient = rational(1);
        left = render(term, w);
        for (auto& other : terms) other.coefficient = mod(other.coefficient * scale, modulus);
        right = render(terms, w);
    }
    else {
        left = render(terms, w);
        right = b.bv_number(rational(0), w);
    }
    if ((b.equal(lhs, left) && b.equal(rhs, right)) ||
        (b.equal(lhs, right) && b.equal(rhs, left))) return BR_FAILED;
    result = b.mk_basic(OP_EQ, {left, right});
    return BR_REWRITE_FULL;
}

br_status bv_rewriter::divide(decl_kind kind, node_id lhs, node_id rhs, node_id& result) {
    unsigned w = width(lhs);
    rational x, y;
    bool nx = b.bv_numeral(lhs, x), ny = b.bv_numeral(rhs, y);
    bool regular = kind == OP_BUDIV || kind == OP_BSDIV || kind == OP_BUREM || kind == OP_BSREM || kind == OP_BSMOD;
    bool hardware = !regular || opt().hi_div0;
    bool signed_op = kind == OP_BSDIV || kind == OP_BSDIV_I || kind == OP_BSREM || kind == OP_BSREM_I || kind == OP_BSMOD || kind == OP_BSMOD_I;
    bool quotient = kind == OP_BUDIV || kind == OP_BUDIV_I || kind == OP_BSDIV || kind == OP_BSDIV_I;
    auto fixed_kind = kind == OP_BUDIV ? OP_BUDIV_I : kind == OP_BSDIV ? OP_BSDIV_I : kind == OP_BUREM ? OP_BUREM_I : kind == OP_BSREM ? OP_BSREM_I : OP_BSMOD_I;
    auto zero_kind = kind == OP_BUDIV ? OP_BUDIV0 : kind == OP_BSDIV ? OP_BSDIV0 : kind == OP_BUREM ? OP_BUREM0 : kind == OP_BSREM ? OP_BSREM0 : OP_BSMOD0;
    if (ny && y.is_zero()) {
        if (!hardware) { result = b.mk_bv(zero_kind, {lhs}); return BR_REWRITE_FULL; }
        if (!quotient) { result = lhs; return BR_DONE; }
        auto all = b.bv_number(rational(-1), w);
        if (!signed_op) result = all;
        else if (nx) result = b.bv_number(signed_value(x, w).is_neg() ? rational(1) : rational(-1), w);
        else {
            auto sign = bit(lhs, w - 1);
            auto one = b.bv_number(rational(1), w);
            result = b.mk_basic(OP_ITE, {sign, one, all});
        }
        return BR_REWRITE_FULL;
    }
    if (nx && ny) {
        if (signed_op) { x = signed_value(x, w); y = signed_value(y, w); }
        rational value;
        if (quotient) value = signed_op ? machine_div(x, y) : div(x, y);
        else if (!signed_op) value = mod(x, y);
        else {
            value = x - machine_div(x, y) * y;
            if ((kind == OP_BSMOD || kind == OP_BSMOD_I) && !value.is_zero() && value.is_neg() != y.is_neg()) value += y;
        }
        result = b.bv_number(value, w);
        return BR_DONE;
    }
    if (ny && y.is_one()) { result = quotient ? lhs : b.bv_number(rational(0), w); return BR_DONE; }
    if (ny && signed_op && signed_value(y, w).is_minus_one()) {
        result = quotient ? b.mk_bv(OP_BNEG, {lhs}) : b.bv_number(rational(0), w);
        return BR_REWRITE_FULL;
    }
    unsigned shift;
    if (ny && !signed_op && y.is_power_of_two(shift)) {
        if (quotient) result = b.mk_bv(OP_BLSHR, {lhs, b.bv_number(rational(shift), w)});
        else result = bitwise(OP_BAND, {lhs, b.bv_number(y - rational(1), w)}, w);
        return BR_REWRITE_FULL;
    }
    if (regular) {
        auto fixed = b.mk_bv(fixed_kind, {lhs, rhs});
        if (hardware || ny) result = fixed;
        else {
            auto zero = b.bv_number(rational(0), w);
            auto condition = b.mk_basic(OP_EQ, {rhs, zero});
            auto undefined = b.mk_bv(zero_kind, {lhs});
            result = b.mk_basic(OP_ITE, {condition, undefined, fixed});
        }
        return BR_REWRITE_FULL;
    }
    return BR_FAILED;
}

br_status bv_rewriter::compare(decl_kind kind, node_id lhs, node_id rhs, node_id& result) {
    bool sign = kind == OP_SLEQ || kind == OP_SGEQ || kind == OP_SLT || kind == OP_SGT;
    bool strict = kind == OP_ULT || kind == OP_UGT || kind == OP_SLT || kind == OP_SGT;
    bool greater = kind == OP_UGEQ || kind == OP_UGT || kind == OP_SGEQ || kind == OP_SGT;
    if (greater) std::swap(lhs, rhs);
    if (b.equal(lhs, rhs)) { result = b.boolean(!strict); return BR_DONE; }
    unsigned w = width(lhs);
    rational x, y;
    bool nx = b.bv_numeral(lhs, x), ny = b.bv_numeral(rhs, y);
    if (sign) { if (nx) x = signed_value(x, w); if (ny) y = signed_value(y, w); }
    if (nx && ny) { result = b.boolean(strict ? x < y : x <= y); return BR_DONE; }
    // The bounds are big numbers for wide sorts; only a numeral side can equal one.
    if (nx || ny) {
        rational minimum = sign ? -pow2(w - 1) : rational(0);
        rational maximum = sign ? pow2(w - 1) - rational(1) : pow2(w) - rational(1);
        if ((nx && x == minimum && !strict) || (ny && y == maximum && !strict)) { result = b.boolean(true); return BR_DONE; }
        if ((ny && y == minimum && strict) || (nx && x == maximum && strict)) { result = b.boolean(false); return BR_DONE; }
        if (!strict && ((ny && y == minimum) || (nx && x == maximum))) { result = b.mk_basic(OP_EQ, {lhs, rhs}); return BR_REWRITE_FULL; }
    }
    if (strict) { result = b.negate(b.mk_bv(sign ? OP_SLEQ : OP_ULEQ, {rhs, lhs})); return BR_REWRITE_FULL; }
    if (greater) { result = b.mk_bv(sign ? OP_SLEQ : OP_ULEQ, {lhs, rhs}); return BR_REWRITE_FULL; }
    if (nx == ny) return BR_FAILED;
    rational modulus = pow2(w), half = pow2(w - 1);
    // Unsigned value of the numeral side, offset by 2^(w-1) for signed orders.
    rational c = mod(nx ? x : y, modulus);
    node_id term = nx ? rhs : lhs;
    // cmp.slice: x <=u 2^k-1 and 2^w-2^k <=u x test the high bits; signed comparisons against
    // -1 and 0 test the sign bit. These results are no larger than the comparison.
    unsigned k;
    // The slice is new unless the query already has it; only then is the rewrite no larger.
    auto has_slice = [&](unsigned high, unsigned low) {
        return b.a.find_app(extract_decl(high, low, b.a.get_sort(term)), {term}) != node_id{};
    };
    if (!sign && ny && (c + rational(1)).is_power_of_two(k) && k > 0 && k < w && has_slice(w - 1, k)) {
        result = b.mk_basic(OP_EQ, {extract(w - 1, k, term), b.bv_number(rational(0), w - k)});
        return BR_REWRITE_FULL;
    }
    if (!sign && nx && (modulus - c).is_power_of_two(k) && k > 0 && k < w && has_slice(w - 1, k)) {
        result = b.mk_basic(OP_EQ, {extract(w - 1, k, term), b.bv_number(pow2(w - k) - rational(1), w - k)});
        return BR_REWRITE_FULL;
    }
    // The sign-bit test adds an extract unless the query already has one.
    if (sign && ny && c == modulus - rational(1) && has_slice(w - 1, w - 1)) { result = bit(term, w - 1); return BR_REWRITE_FULL; }
    if (sign && nx && c.is_zero() && has_slice(w - 1, w - 1)) { result = b.negate(bit(term, w - 1)); return BR_REWRITE_FULL; }
    // cmp.range: (t + k) op c restricts t to a cyclic interval [lo, hi]. Only a private sum is
    // rewritten, and only when the interval is all values or a single bound.
    if (b.is_bv(term, OP_BADD) && b.a.num_args(term) == 2 && single_use(term) && b.can_flatten(term)) {
        rational k0;
        node_id t;
        if (b.bv_numeral(b.a.arg(term, 0), k0)) t = b.a.arg(term, 1);
        else if (b.bv_numeral(b.a.arg(term, 1), k0)) t = b.a.arg(term, 0);
        rational ignored;
        if (t != node_id{} && !b.bv_numeral(t, ignored)) {
            if (sign) { c = mod(c + half, modulus); k0 = mod(k0 + half, modulus); }
            // ny: t + k0 <= c; nx: c <= t + k0 (shifted values).
            rational lo = ny ? mod(-k0, modulus) : mod(c - k0, modulus);
            rational hi = ny ? mod(c - k0, modulus) : mod(-k0 - rational(1), modulus);
            if (mod(hi - lo, modulus) == modulus - rational(1)) { result = b.boolean(true); return BR_DONE; }
            if (lo <= hi && lo.is_zero()) {
                result = b.mk_bv(OP_ULEQ, {t, b.bv_number(hi, w)});
                return BR_REWRITE_FULL;
            }
            if (lo <= hi && hi == modulus - rational(1)) {
                result = b.mk_bv(OP_ULEQ, {b.bv_number(lo, w), t});
                return BR_REWRITE_FULL;
            }
        }
    }
    return BR_FAILED;
}

node_id bv_rewriter::rotate(bool left, unsigned amount, node_id n) {
    unsigned w = width(n); amount %= w;
    if (amount == 0) return n;
    rational value;
    if (b.bv_numeral(n, value)) {
        if (left) value = value * pow2(amount) + div(value, pow2(w - amount));
        else value = div(value, pow2(amount)) + mod2k(value, amount) * pow2(w - amount);
        return b.bv_number(value, w);
    }
    if (left) return concat({extract(w - amount - 1, 0, n), extract(w - 1, w - amount, n)});
    return concat({extract(amount - 1, 0, n), extract(w - 1, amount, n)});
}

node_id bv_rewriter::overflow(decl_kind kind, argument_view args) {
    unsigned w = width(args[0]);
    auto minimum = b.bv_number(-pow2(w - 1), w);
    if (kind == OP_BNEG_OVFL) return b.mk_basic(OP_EQ, {args[0], minimum});
    if (kind == OP_BSDIV_OVFL) {
        auto lhs = b.mk_basic(OP_EQ, {args[0], minimum});
        auto rhs = b.mk_basic(OP_EQ, {args[1], b.bv_number(rational(-1), w)});
        return b.mk_basic(OP_AND, {lhs, rhs});
    }
    if (kind == OP_BUADD_OVFL) return b.mk_bv(OP_ULT, {b.mk_bv(OP_BADD, args), args[0]});
    if (kind == OP_BUSUB_OVFL) return b.mk_bv(OP_ULT, args);
    if (kind == OP_BSADD_OVFL || kind == OP_BSSUB_OVFL) {
        auto value = b.mk_bv(kind == OP_BSADD_OVFL ? OP_BADD : OP_BSUB, args);
        auto sx = bit(args[0], w - 1), sy = bit(args[1], w - 1), sr = bit(value, w - 1);
        auto same = b.mk_basic(OP_EQ, {sx, sy});
        auto changed = b.negate(b.mk_basic(OP_EQ, {sx, sr}));
        return b.mk_basic(OP_AND, {kind == OP_BSADD_OVFL ? same : b.negate(same), changed});
    }
    if (w > std::numeric_limits<unsigned>::max() / 2) throw std::overflow_error("bit-vector overflow proof width exhausted");
    bool sign = kind != OP_BUMUL_NO_OVFL && kind != OP_BUMUL_OVFL;
    auto lhs = extension(sign, w, args[0]), rhs = extension(sign, w, args[1]);
    auto value = b.mk_bv(OP_BMUL, {lhs, rhs});
    if (!sign) {
        auto high = extract(2 * w - 1, w, value);
        auto no_overflow = b.mk_basic(OP_EQ, {high, b.bv_number(rational(0), w)});
        return kind == OP_BUMUL_NO_OVFL ? no_overflow : b.negate(no_overflow);
    }
    auto lower = b.bv_number(-pow2(w - 1), 2 * w);
    auto upper = b.bv_number(pow2(w - 1) - rational(1), 2 * w);
    auto above = b.mk_bv(OP_SLEQ, {value, upper});
    auto below = b.mk_bv(OP_SLEQ, {lower, value});
    if (kind == OP_BSMUL_NO_OVFL) return above;
    if (kind == OP_BSMUL_NO_UDFL) return below;
    return b.negate(b.mk_basic(OP_AND, {above, below}));
}

std::pair<br_status, symbol> bv_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (b.equal(lhs, rhs)) { result = b.boolean(true); return {BR_DONE, symbol::null}; }
    unsigned w = width(lhs);
    rational x, y;
    bool nx = b.bv_numeral(lhs, x), ny = b.bv_numeral(rhs, y);
    if (nx && ny) { result = b.boolean(x == y); return {BR_DONE, symbol::null}; }
    if (nx) { std::swap(lhs, rhs); std::swap(nx, ny); std::swap(x, y); }
    if (ny && b.is_bv(lhs, OP_BMUL)) {
        rational coefficient(1), value, inverse;
        node_id term;
        bool supported = true;
        for (auto factor : b.args_view(lhs)) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (b.bv_numeral(factor, value))
                coefficient = mod(coefficient * value, pow2(w));
            else if (term == node_id{}) term = factor;
            else { supported = false; break; }
        }
        // bv.eq.low-zero: c*t = y is false when y has a set bit below c's (and t's) low zero bits.
        if (supported && term != node_id{} && !coefficient.is_zero() && !y.is_zero()) {
            unsigned zeros = std::min(w, coefficient.trailing_zeros() + low_zeros(term, 4));
            if (!y.is_zero() && y.trailing_zeros() < zeros) { result = b.boolean(false); return {BR_DONE, symbol::null}; }
        }
        if (supported && term != node_id{} && coefficient.is_odd() && coefficient.mult_inverse(w, inverse)) {
            auto value = b.bv_number(mod(inverse * y, pow2(w)), w);
            result = b.mk_basic(OP_EQ, {term, value});
            return {BR_REWRITE_FULL, symbol::null};
        }
    }
    // bv.eq.ext: concat(fill, z) = K where fill repeats z's sign bit (elim_sign_ext form, or
    // sign_extend itself) is false unless K's extension bits copy K's source sign bit.
    if (ny && (b.is_bv(lhs, OP_SIGN_EXT) || (b.is_bv(lhs, OP_CONCAT) && b.a.num_args(lhs) >= 2))) {
        node_id z;
        if (b.is_bv(lhs, OP_SIGN_EXT)) z = b.a.arg(lhs, 0);
        else {
            // The fill is any sequence of (repeated) copies of the source's sign bit.
            unsigned last = b.a.num_args(lhs) - 1;
            auto source = b.a.arg(lhs, last);
            unsigned ws = width(source);
            bool fills = true;
            for (unsigned i = 0; fills && i < last; ++i) {
                auto fill = b.a.arg(lhs, i);
                if (b.is_bv(fill, OP_REPEAT)) fill = b.a.arg(fill, 0);
                fills = b.is_bv(fill, OP_EXTRACT) && width(fill) == 1 &&
                    b.a.get_decl(fill)->get_parameter(1).get_int() == static_cast<int>(ws - 1) &&
                    b.equal(b.a.arg(fill, 0), source);
            }
            if (fills) z = source;
        }
        if (z != node_id{}) {
            unsigned wz = width(z);
            rational top = div(y, pow2(wz - 1));
            if (!top.is_zero() && top != pow2(w - wz + 1) - rational(1)) {
                result = b.boolean(false);
                return {BR_DONE, symbol::null};
            }
            // A shared extension stays in the query, so the narrowed equality would add nodes.
            if (single_use(lhs)) {
                result = b.mk_basic(OP_EQ, {z, b.bv_number(mod2k(y, wz), wz)});
                return {BR_REWRITE_FULL, symbol::null};
            }
        }
    }
    if (ny && b.is_bv(lhs, OP_CONCAT)) {
        bool constants = false;
        rational value;
        for (auto child : b.args_view(lhs)) constants |= b.bv_numeral(child, value);
        if (constants) {
            sbuffer<node_id, 3> pieces;
            unsigned offset = w, remaining = 0;
            rational expected(0);
            for (auto child : b.args_view(lhs)) {
                unsigned size = width(child);
                offset -= size;
                auto part = mod2k(div(y, pow2(offset)), size);
                if (b.bv_numeral(child, value)) {
                    if (value != part) { result = b.boolean(false); return {BR_DONE, symbol::null}; }
                }
                else {
                    pieces.push_back(child);
                    remaining += size;
                    expected = expected * pow2(size) + part;
                }
            }
            if (pieces.empty()) result = b.boolean(true);
            else {
                auto unknown = concat(pieces);
                auto target = b.bv_number(expected, remaining);
                result = b.mk_basic(OP_EQ, {unknown, target});
            }
            return {BR_REWRITE_FULL, symbol::null};
        }
    }
    if (w == 1 && ny && opt().bit2bool) {
        auto value = bit(lhs, 0);
        result = y.is_one() ? value : b.negate(value);
        return {BR_REWRITE_FULL, symbol::null};
    }
    if (opt().split_concat_eq && (b.is_bv(lhs, OP_CONCAT) || b.is_bv(rhs, OP_CONCAT))) {
        vector<node_id> pieces;
        auto sides = b.args_view(b.is_bv(lhs, OP_CONCAT) ? lhs : rhs);
        auto opposite = b.is_bv(lhs, OP_CONCAT) ? rhs : lhs;
        unsigned offset = w;
        for (auto child : sides) {
            unsigned length = width(child); offset -= length;
            auto slice = extract(offset + length - 1, offset, opposite);
            pieces.push_back(b.mk_basic(OP_EQ, {child, slice}));
        }
        result = b.mk_basic(OP_AND, pieces);
        return {BR_REWRITE_FULL, symbol::null};
    }
    if (b.is_bv(lhs, OP_BNEG) && b.is_bv(rhs, OP_BNEG)) {
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
        return {BR_REWRITE_FULL, symbol::null};
    }
    return {normalize_eq(lhs, rhs, result), symbol::null};
}

void bv_rewriter::get_candidates(node_id n, candidate_ids& candidates) const {
    if (b.is_bv(n, OP_EXTRACT)) {
        auto child = b.a.arg(n, 0);
        bool low = b.a.get_decl(n)->get_parameter(1).get_int() == 0;
        if (b.is_bv(child, OP_BAND) || b.is_bv(child, OP_BOR) || b.is_bv(child, OP_BXOR) || b.is_bv(child, OP_BNOT) ||
            (low && (b.is_bv(child, OP_BADD) || b.is_bv(child, OP_BMUL) || b.is_bv(child, OP_BNEG))))
            candidates.push_back(0);
    }
    if (b.is_bv(n, OP_BAND) || b.is_bv(n, OP_BOR) || b.is_bv(n, OP_BXOR))
        for (auto child : b.args_view(n))
            if (b.is_bv(child, OP_CONCAT)) { candidates.push_back(1); break; }
    if ((b.is_bv(n, OP_BAND) || b.is_bv(n, OP_BOR) || b.is_bv(n, OP_BXOR)) && b.a.num_args(n) == 2 &&
        b.is_bv(b.a.arg(n, 0), OP_CONCAT) && b.is_bv(b.a.arg(n, 1), OP_CONCAT)) {
        // Splitting at one side's cuts builds the same term as splitting at both (candidate 1)
        // when the other side's cuts are among them; only distinct targets are worth a trial.
        auto cuts = [&](node_id child, sbuffer<unsigned, 8>& out) {
            unsigned offset = width(n);
            for (auto part : b.args_view(child)) { offset -= width(part); out.push_back(offset); }
        };
        sbuffer<unsigned, 8> left, right;
        cuts(b.a.arg(n, 0), left);
        cuts(b.a.arg(n, 1), right);
        auto subset = [](sbuffer<unsigned, 8> const& xs, sbuffer<unsigned, 8> const& ys) {
            // Both lists are strictly decreasing.
            unsigned j = 0;
            for (unsigned x : xs) {
                while (j < ys.size() && ys[j] > x) ++j;
                if (j == ys.size() || ys[j] != x) return false;
            }
            return true;
        };
        if (!subset(right, left)) candidates.push_back(4);
        if (!subset(left, right)) candidates.push_back(5);
    }
    if (b.is_bv(n, OP_BMUL) && b.a.num_args(n) == 2) {
        rational value;
        unsigned shift;
        for (auto child : b.args_view(n))
            if (b.bv_numeral(child, value) && value.is_power_of_two(shift) && shift)
                candidates.push_back(2);
    }
    if ((b.is_bv(n, OP_BAND) || b.is_bv(n, OP_BOR)) && b.a.num_args(n) == 2) {
        auto inner = b.is_bv(n, OP_BAND) ? OP_BOR : OP_BAND;
        if (b.is_bv(b.a.arg(n, 0), inner) && b.is_bv(b.a.arg(n, 1), inner) &&
            b.a.num_args(b.a.arg(n, 0)) == 2 && b.a.num_args(b.a.arg(n, 1)) == 2)
            candidates.push_back(3);
    }
}

bool bv_rewriter::apply_candidate(node_id n, unsigned id, node_id& result, symbol& rule) {
    candidate_ids available;
    get_candidates(n, available);
    if (std::find(available.begin(), available.end(), id) == available.end()) return false;
    if (id == 0) {
        auto child = b.a.arg(n, 0);
        sbuffer<node_id, 3> children;
        for (auto operand : b.args_view(child)) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            children.push_back(b.mk_bv(OP_EXTRACT, {operand}, 2, b.a.get_decl(n)->get_parameters()));
        }
        result = b.mk_bv(b.a.get_decl(child)->get_decl_kind(), children);
        rule = symbol("arena.bv.lookahead.extract");
    }
    else if (id == 1 || id == 4 || id == 5) {
        unsigned w = width(n);
        sbuffer<unsigned, 8> cuts;
        cuts.push_back(0); cuts.push_back(w);
        auto args = b.args_view(n);
        for (unsigned index = 0; index < args.size(); ++index) {
            if ((id == 4 && index != 0) || (id == 5 && index != 1)) continue;
            auto child = args[index];
            if (!b.is_bv(child, OP_CONCAT)) continue;
            unsigned offset = w;
            for (auto part : b.args_view(child)) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                offset -= width(part);
                cuts.push_back(offset);
                if (cuts.size() > opt().lookahead_max_nodes) return false;
            }
        }
        std::sort(cuts.begin(), cuts.end());
        cuts.shrink(static_cast<unsigned>(std::unique(cuts.begin(), cuts.end()) - cuts.begin()));
        sbuffer<node_id, 3> pieces;
        for (unsigned i = cuts.size() - 1; i > 0; --i) {
            parameter bounds[] = {parameter(cuts[i] - 1), parameter(cuts[i - 1])};
            sbuffer<node_id, 3> children;
            for (auto operand : b.args_view(n)) {
                if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                children.push_back(b.mk_bv(OP_EXTRACT, {operand}, 2, bounds));
            }
            pieces.push_back(b.mk_bv(b.a.get_decl(n)->get_decl_kind(), children));
        }
        result = b.mk_bv(OP_CONCAT, pieces);
        rule = symbol(id == 4 ? "arena.bv.lookahead.concat.left" :
                      id == 5 ? "arena.bv.lookahead.concat.right" : "arena.bv.lookahead.concat");
    }
    else if (id == 2) {
        rational value;
        unsigned shift = 0;
        auto operand = b.a.arg(n, 1);
        if (!b.bv_numeral(b.a.arg(n, 0), value)) {
            operand = b.a.arg(n, 0);
            b.bv_numeral(b.a.arg(n, 1), value);
        }
        if (!value.is_power_of_two(shift) || !shift || shift >= width(n)) return false;
        parameter bounds[] = {parameter(width(n) - shift - 1), parameter(0)};
        auto low = b.mk_bv(OP_EXTRACT, {operand}, 2, bounds);
        auto zero = b.bv_number(rational(0), shift);
        result = b.mk_bv(OP_CONCAT, {low, zero});
        rule = symbol("arena.bv.lookahead.mul");
    }
    else {
        auto lhs = b.a.arg(n, 0), rhs = b.a.arg(n, 1);
        node_id common;
        unsigned first = 0, second = 0;
        for (unsigned i = 0; i < 2; ++i)
            for (unsigned j = 0; j < 2; ++j) {
                auto child = b.a.arg(lhs, i);
                if (b.equal(child, b.a.arg(rhs, j)) && (common == node_id{} || b.compare(child, common) < 0)) {
                    common = child; first = i; second = j;
                }
            }
        if (common == node_id{}) return false;
        auto rest = b.mk_bv(b.a.get_decl(n)->get_decl_kind(), {b.a.arg(lhs, 1 - first), b.a.arg(rhs, 1 - second)});
        result = b.mk_bv(b.a.get_decl(lhs)->get_decl_kind(), {common, rest});
        rule = symbol("arena.bv.lookahead.factor");
    }
    return true;
}

std::pair<br_status, symbol> bv_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != b.bv.get_family_id()) return {BR_FAILED, symbol::null};
    auto args = b.args_view(n);
    auto* decl = b.a.get_decl(n);
    auto kind = decl->get_decl_kind();
    rational x, y;
    switch (kind) {
    case OP_BADD: case OP_BSUB: case OP_BMUL: case OP_BNEG:
        if (kind == OP_BADD && !sum_changes(args)) return {BR_FAILED, symbol::null};
        result = polynomial(kind, args, width(n));
        break;
    case OP_BAND: case OP_BOR: case OP_BXOR: result = bitwise(kind, args, width(n)); break;
    case OP_BNAND: case OP_BNOR: case OP_BXNOR: {
        if (args.empty()) return {BR_FAILED, symbol::null};
        auto value = bitwise(kind == OP_BNAND ? OP_BAND : kind == OP_BNOR ? OP_BOR : OP_BXOR, args, width(n));
        // Binary XNOR folds introduce one complement per additional operand.
        result = kind == OP_BXNOR && args.size() > 1 && args.size() % 2 == 1 ?
            value : b.mk_bv(OP_BNOT, {value});
        break;
    }
    case OP_BNOT:
        if (b.bv_numeral(args[0], x)) result = b.bv_number(bitwise_not(width(n), x), width(n));
        else if (b.is_bv(args[0], OP_BNOT)) result = b.a.arg(args[0], 0);
        // ~(-x) = x - 1 (legacy bv_not_simpl: ~(-1 * x) --> x + -1); never larger.
        else if (b.is_bv(args[0], OP_BNEG)) result = b.mk_bv(OP_BADD, {b.a.arg(args[0], 0), b.bv_number(rational(-1), width(n))});
        else if (opt().bv_not_simpl && b.is_bv(args[0], OP_CONCAT)) {
            vector<node_id> pieces;
            for (auto child : b.args_view(args[0])) pieces.push_back(b.mk_bv(OP_BNOT, {child}));
            result = concat(pieces);
        }
        else return {BR_FAILED, symbol::null};
        break;
    case OP_CONCAT:
        if (!concat_changes(args)) return {BR_FAILED, symbol::null};
        result = concat(args);
        break;
    case OP_EXTRACT: result = extract(decl->get_parameter(0).get_int(), decl->get_parameter(1).get_int(), args[0]); break;
    case OP_ZERO_EXT: case OP_SIGN_EXT: result = extension(kind == OP_SIGN_EXT, decl->get_parameter(0).get_int(), args[0]); break;
    case OP_REPEAT: {
        unsigned count = decl->get_parameter(0).get_int();
        vector<node_id> pieces(count, args[0]); result = concat(pieces); break;
    }
    case OP_BUDIV: case OP_BSDIV: case OP_BUREM: case OP_BSREM: case OP_BSMOD:
    case OP_BUDIV_I: case OP_BSDIV_I: case OP_BUREM_I: case OP_BSREM_I: case OP_BSMOD_I:
        return {divide(kind, args[0], args[1], result), symbol::null};
    case OP_ULEQ: case OP_UGEQ: case OP_ULT: case OP_UGT: case OP_SLEQ: case OP_SGEQ: case OP_SLT: case OP_SGT:
        return {compare(kind, args[0], args[1], result), symbol::null};
    case OP_BSHL: case OP_BLSHR: case OP_BASHR: {
        unsigned w = width(n);
        bool nx = b.bv_numeral(args[0], x), ny = b.bv_numeral(args[1], y);
        if (ny && y.is_zero()) result = args[0];
        else if (nx && x.is_zero()) result = args[0];
        else if (kind == OP_BLSHR && b.equal(args[0], args[1])) result = b.bv_number(rational(0), w);
        else if (ny && y >= rational(w)) {
            if (kind != OP_BASHR) result = b.bv_number(rational(0), w);
            else { auto sign = bit(args[0], w - 1); result = b.mk_basic(OP_ITE, {sign, b.bv_number(rational(-1), w), b.bv_number(rational(0), w)}); }
        }
        else if (nx && ny) {
            unsigned amount = y.get_unsigned();
            rational value = kind == OP_BSHL ? x * pow2(amount) :
                             div(kind == OP_BASHR ? signed_value(x, w) : x, pow2(amount));
            result = b.bv_number(value, w);
        }
        else if (ny && kind == OP_BSHL) result = concat({extract(w - y.get_unsigned() - 1, 0, args[0]), b.bv_number(rational(0), y.get_unsigned())});
        else if (ny && kind == OP_BLSHR) result = concat({b.bv_number(rational(0), y.get_unsigned()), extract(w - 1, y.get_unsigned(), args[0])});
        else if (ny && kind == OP_BASHR) {
            unsigned amount = y.get_unsigned();
            auto sign = extract(w - 1, w - 1, args[0]);
            rational s;
            bool known = b.bv_numeral(sign, s);
            node_id inner = b.is_bv(args[0], OP_BASHR) ? args[0] : node_id{};
            rational r1;
            // Like legacy: keep (bvashr x k) unless its sign bit is known; merge nested shifts.
            if (!known && !opt().ashr_expand) {
                if (inner != node_id{} && b.bv_numeral(b.a.arg(inner, 1), r1)) {
                    r1 += y;
                    if (r1 > rational(w)) r1 = rational(w);
                    result = b.mk_bv(OP_BASHR, {b.a.arg(inner, 0), b.bv_number(r1, w)});
                }
                else return {BR_FAILED, symbol::null};
            }
            else {
                parameter count(amount);
                auto fill = known ? b.bv_number(s.is_zero() ? rational(0) : pow2(amount) - rational(1), amount)
                                  : amount == 1 ? sign : b.mk_bv(OP_REPEAT, {sign}, 1, &count);
                auto upper = extract(w - 1, amount, args[0]);
                result = concat({fill, upper});
            }
        }
        else return {BR_FAILED, symbol::null};
        break;
    }
    case OP_ROTATE_LEFT: case OP_ROTATE_RIGHT: result = rotate(kind == OP_ROTATE_LEFT, decl->get_parameter(0).get_int(), args[0]); break;
    case OP_EXT_ROTATE_LEFT: case OP_EXT_ROTATE_RIGHT:
        if (!b.bv_numeral(args[1], y)) return {BR_FAILED, symbol::null};
        result = rotate(kind == OP_EXT_ROTATE_LEFT, mod(y, rational(width(n))).get_unsigned(), args[0]); break;
    case OP_BIT2BOOL:
        result = bit(args[0], decl->get_parameter(0).get_int());
        if (result == n) return {BR_FAILED, symbol::null};
        break;
    case OP_MKBV: {
        vector<node_id> pieces;
        for (unsigned i = args.size(); i > 0; --i) pieces.push_back(b.mk_basic(OP_ITE, {args[i - 1], b.bv_number(rational(1), 1), b.bv_number(rational(0), 1)}));
        result = concat(pieces); break;
    }
    case OP_BCOMP: case OP_BREDOR: case OP_BREDAND: {
        node_id condition;
        if (kind == OP_BCOMP) condition = b.mk_basic(OP_EQ, args);
        else { auto constant = b.bv_number(kind == OP_BREDOR ? rational(0) : rational(-1), width(args[0])); condition = b.mk_basic(OP_EQ, {args[0], constant}); if (kind == OP_BREDOR) condition = b.negate(condition); }
        result = b.mk_basic(OP_ITE, {condition, b.bv_number(rational(1), 1), b.bv_number(rational(0), 1)}); break;
    }
    case OP_INT2BV: {
        unsigned w = width(n);
        if (b.numeral(args[0], x)) result = b.bv_number(x, w);
        else if (b.is_bv(args[0], OP_UBV2INT) || b.is_bv(args[0], OP_SBV2INT)) {
            auto child = b.a.arg(args[0], 0); unsigned old = width(child);
            result = old >= w ? extract(w - 1, 0, child) : extension(b.is_bv(args[0], OP_SBV2INT), w - old, child);
        }
        else if (b.is_arith(args[0], OP_ADD) || b.is_arith(args[0], OP_MUL) || b.is_arith(args[0], OP_SUB) || b.is_arith(args[0], OP_UMINUS)) {
            vector<node_id> converted; parameter length(w);
            for (auto child : b.args_view(args[0])) converted.push_back(b.mk_bv(OP_INT2BV, {child}, 1, &length));
            auto op = b.a.get_decl(args[0])->get_decl_kind();
            result = b.mk_bv(op == OP_ADD ? OP_BADD : op == OP_MUL ? OP_BMUL : op == OP_SUB ? OP_BSUB : OP_BNEG, converted);
        }
        else return {BR_FAILED, symbol::null};
        break;
    }
    case OP_UBV2INT: case OP_SBV2INT:
        if (b.bv_numeral(args[0], x)) result = b.number(kind == OP_SBV2INT ? signed_value(x, width(args[0])) : x, b.arith.mk_int());
        else if (kind == OP_SBV2INT) {
            auto unsigned_value = b.mk_bv(OP_UBV2INT, args);
            auto modulus = b.number(pow2(width(args[0])), b.arith.mk_int());
            auto negative = b.mk_arith(OP_SUB, {unsigned_value, modulus});
            result = b.mk_basic(OP_ITE, {bit(args[0], width(args[0]) - 1), negative, unsigned_value});
        }
        else if (b.is_bv(args[0], OP_CONCAT)) {
            unsigned offset = width(args[0]); vector<node_id> summands;
            for (auto child : b.args_view(args[0])) {
                offset -= width(child); auto value = b.mk_bv(OP_UBV2INT, {child});
                if (offset) value = b.mk_arith(OP_MUL, {b.number(pow2(offset), b.arith.mk_int()), value});
                summands.push_back(value);
            }
            result = summands.size() == 1 ? summands[0] : b.mk_arith(OP_ADD, summands);
        }
        else return {BR_FAILED, symbol::null};
        break;
    case OP_CARRY: {
        auto ab = b.mk_basic(OP_AND, {args[0], args[1]}), ac = b.mk_basic(OP_AND, {args[0], args[2]}), bc = b.mk_basic(OP_AND, {args[1], args[2]});
        result = b.mk_basic(OP_OR, {ab, ac, bc}); break;
    }
    case OP_XOR3: { auto first = b.mk_basic(OP_XOR, {args[0], args[1]}); result = b.mk_basic(OP_XOR, {first, args[2]}); break; }
    case OP_BUMUL_NO_OVFL: case OP_BSMUL_NO_OVFL: case OP_BSMUL_NO_UDFL: case OP_BUMUL_OVFL: case OP_BSMUL_OVFL:
    case OP_BSDIV_OVFL: case OP_BNEG_OVFL: case OP_BUADD_OVFL: case OP_BSADD_OVFL: case OP_BUSUB_OVFL: case OP_BSSUB_OVFL:
        result = overflow(kind, args); break;
    default: return {BR_FAILED, symbol::null};
    }
    return {BR_REWRITE_FULL, symbol::null};
}

}
