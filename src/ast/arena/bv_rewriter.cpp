/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "params/bool_rewriter_params.hpp"
#include "params/bv_rewriter_params.hpp"
#include "ast/arena/bv_rewriter.h"
#include <algorithm>
#include <limits>
#include <stdexcept>

namespace arena {

rational bv_rewriter::signed_value(rational const& value, unsigned w) const {
    rational normalized = mod2k(value, w);
    return normalized >= rational::power_of_two(w - 1) ? normalized - rational::power_of_two(w) : normalized;
}

node_id bv_rewriter::concat(argument_view args) {
    vector<node_id> todo;
    for (unsigned i = args.size(); i > 0; --i) todo.push_back(args[i - 1]);
    vector<node_id> pieces;
    while (!todo.empty()) {
        auto n = todo.back(); todo.pop_back();
        if (b.is_bv(n, OP_CONCAT)) {
            for (unsigned i = b.a.num_args(n); i > 0; --i) todo.push_back(b.a.arg(n, i - 1));
            continue;
        }
        if (!pieces.empty()) {
            auto prior = pieces.back();
            rational x, y;
            if (b.bv_numeral(prior, x) && b.bv_numeral(n, y)) {
                pieces.back() = b.bv_number(x * rational::power_of_two(width(n)) + y, width(prior) + width(n));
                continue;
            }
            if (b.is_bv(prior, OP_EXTRACT) && b.is_bv(n, OP_EXTRACT) && b.equal(b.a.arg(prior, 0), b.a.arg(n, 0))) {
                auto* p = b.a.get_decl(prior); auto* q = b.a.get_decl(n);
                if (p->get_parameter(1).get_int() == q->get_parameter(0).get_int() + 1) {
                    pieces.back() = extract(p->get_parameter(0).get_int(), q->get_parameter(1).get_int(), b.a.arg(n, 0));
                    continue;
                }
            }
        }
        pieces.push_back(n);
    }
    if (pieces.size() == 1) return pieces[0];
    return b.mk_bv(OP_CONCAT, pieces);
}

node_id bv_rewriter::extract(unsigned high, unsigned low, node_id n) {
    if (low == 0 && high + 1 == width(n)) return n;
    rational value;
    if (b.bv_numeral(n, value)) return b.bv_number(div(value, rational::power_of_two(low)), high - low + 1);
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
            pieces.push_back(extract(std::min(high, offset + w - 1) - offset, std::max(low, offset) - offset, child));
        }
        return concat(pieces);
    }
    if (b.is_bv(n, OP_ZERO_EXT) || b.is_bv(n, OP_SIGN_EXT)) {
        auto child = b.a.arg(n, 0);
        unsigned w = width(child);
        if (high < w) return extract(high, low, child);
        bool sign = b.is_bv(n, OP_SIGN_EXT);
        unsigned count = high - std::max(low, w) + 1;
        node_id fill;
        if (sign) {
            auto msb = extract(w - 1, w - 1, child);
            parameter repeat(count);
            fill = count == 1 ? msb : b.mk_bv(OP_REPEAT, {msb}, 1, &repeat);
        }
        else fill = b.bv_number(rational(0), count);
        if (low >= w) return fill;
        return concat({fill, extract(w - 1, low, child)});
    }
    if (b.is_basic(n, OP_ITE)) {
        auto t = extract(high, low, b.a.arg(n, 1));
        auto e = extract(high, low, b.a.arg(n, 2));
        return b.mk_basic(OP_ITE, {b.a.arg(n, 0), t, e});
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
    if (trim || ((bitop || arithmetic) && bv_rewriter_params(*m_params).bv_extract_prop())) {
        vector<node_id> args;
        for (auto child : b.args_view(n)) args.push_back(extract(high, low, child));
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
    if (bv_rewriter_params(*m_params).elim_sign_ext()) {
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
    rational all = rational::power_of_two(w) - rational(1);
    rational constant = kind == OP_BAND ? all : rational(0);
    vector<node_id> todo, symbolic;
    for (unsigned i = args.size(); i > 0; --i) todo.push_back(args[i - 1]);
    while (!todo.empty()) {
        auto n = todo.back(); todo.pop_back();
        rational value;
        if (b.bv_numeral(n, value)) {
            constant = kind == OP_BAND ? bitwise_and(constant, value) : kind == OP_BOR ? bitwise_or(constant, value) : bitwise_xor(constant, value);
            continue;
        }
        if (b.is_bv(n, kind) && bool_rewriter_params(*m_params).flat() && b.can_flatten(n)) {
            for (unsigned i = b.a.num_args(n); i > 0; --i) todo.push_back(b.a.arg(n, i - 1));
            continue;
        }
        bool duplicate = false;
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
        if (!duplicate) symbolic.push_back(n);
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
            if (zeros && constant < rational::power_of_two(zeros))
                return b.bv_number(rational(0), w);
        }
    bool identity = kind == OP_BAND ? constant == all : constant.is_zero();
    if (!identity || symbolic.empty()) symbolic.push_back(b.bv_number(constant, w));
    if ((kind == OP_BOR || kind == OP_BXOR) && symbolic.size() > 1)
        if (auto packed = pack_fields(symbolic, w); packed != node_id{})
            return packed;
    if (bv_rewriter_params(*m_params).bv_sort_ac())
        std::sort(symbolic.begin(), symbolic.end(), [&](node_id x, node_id y) { return b.compare(x, y) < 0; });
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
    rational modulus = rational::power_of_two(w);
    rational coefficient = mod(term.coefficient, modulus);
    if (coefficient.is_zero() || term.factors.empty()) return b.bv_number(coefficient, w);
    node_id body = term.factors.size() == 1 ? term.factors[0] : b.mk_bv(OP_BMUL, term.factors);
    if (coefficient.is_one()) return body;
    if (coefficient + rational(1) == modulus) return b.mk_bv(OP_BNEG, {body});
    unsigned shift;
    if (bv_rewriter_params(*m_params).mul2concat() && coefficient.is_power_of_two(shift)) {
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
    rational modulus = rational::power_of_two(w);
    bool combined = false;
    struct item { node_id n; rational coefficient; };
    vector<item> todo;
    for (unsigned i = args.size(); i > 0; --i) todo.push_back({args[i - 1], rational(kind == OP_BNEG || (kind == OP_BSUB && i > 1) ? -1 : 1)});
    structural_index index(b);
    std::unordered_map<uint64_t, vector<unsigned>> buckets;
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
        bool merged = false;
        uint64_t hash = term.factors.size();
        for (auto factor : term.factors) hash = hash * UINT64_C(1099511628211) ^ index.hash(factor);
        auto& candidates = buckets[hash];
        for (auto position : candidates) {
            auto& prior = terms[position];
            if (prior.factors.size() != term.factors.size()) continue;
            bool same = true;
            for (unsigned i = 0; i < term.factors.size(); ++i) same &= b.equal(prior.factors[i], term.factors[i]);
            if (same) {
                prior.coefficient = mod(prior.coefficient + term.coefficient, modulus);
                merged = combined = true;
                break;
            }
        }
        if (!merged) {
            candidates.push_back(terms.size());
            terms.push_back(std::move(term));
        }
    }
    return combined;
}

node_id bv_rewriter::render(vector<monomial> const& terms, unsigned w) {
    vector<node_id> result;
    for (auto const& term : terms) if (!term.coefficient.is_zero()) result.push_back(render(term, w));
    if (result.empty()) return b.bv_number(rational(0), w);
    if (bv_rewriter_params(*m_params).bv_sort_ac()) std::sort(result.begin(), result.end(), [&](node_id x, node_id y) { return b.compare(x, y) < 0; });
    return result.size() == 1 ? result[0] : b.mk_bv(OP_BADD, result);
}

node_id bv_rewriter::polynomial(decl_kind kind, argument_view args, unsigned w) {
    if (kind == OP_BMUL) return render(monomial_of(args, rational(1), w), w);
    vector<monomial> terms;
    collect(args, kind, w, terms);
    return render(terms, w);
}

br_status bv_rewriter::normalize_eq(node_id lhs, node_id rhs, node_id& result) {
    auto additive = [&](node_id n) {
        return b.is_bv(n, OP_BADD) || b.is_bv(n, OP_BSUB) || b.is_bv(n, OP_BNEG);
    };
    if (!additive(lhs) && !additive(rhs)) return BR_FAILED;
    unsigned w = width(lhs);
    rational modulus = rational::power_of_two(w);
    vector<monomial> terms;
    bool combined = collect({lhs, rhs}, OP_BSUB, w, terms);
    bool offset = false;
    for (auto const& term : terms)
        offset |= term.factors.empty() && !term.coefficient.is_zero();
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
    bool hardware = !regular || bv_rewriter_params(*m_params).hi_div0();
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
    rational minimum = sign ? -rational::power_of_two(w - 1) : rational(0);
    rational maximum = sign ? rational::power_of_two(w - 1) - rational(1) : rational::power_of_two(w) - rational(1);
    if ((nx && x == minimum && !strict) || (ny && y == maximum && !strict)) { result = b.boolean(true); return BR_DONE; }
    if ((ny && y == minimum && strict) || (nx && x == maximum && strict)) { result = b.boolean(false); return BR_DONE; }
    if (!strict && ((ny && y == minimum) || (nx && x == maximum))) { result = b.mk_basic(OP_EQ, {lhs, rhs}); return BR_REWRITE_FULL; }
    if (strict) { result = b.negate(b.mk_bv(sign ? OP_SLEQ : OP_ULEQ, {rhs, lhs})); return BR_REWRITE_FULL; }
    if (greater) { result = b.mk_bv(sign ? OP_SLEQ : OP_ULEQ, {lhs, rhs}); return BR_REWRITE_FULL; }
    return BR_FAILED;
}

node_id bv_rewriter::rotate(bool left, unsigned amount, node_id n) {
    unsigned w = width(n); amount %= w;
    if (amount == 0) return n;
    rational value;
    if (b.bv_numeral(n, value)) {
        if (left) value = value * rational::power_of_two(amount) + div(value, rational::power_of_two(w - amount));
        else value = div(value, rational::power_of_two(amount)) + mod2k(value, amount) * rational::power_of_two(w - amount);
        return b.bv_number(value, w);
    }
    if (left) return concat({extract(w - amount - 1, 0, n), extract(w - 1, w - amount, n)});
    return concat({extract(amount - 1, 0, n), extract(w - 1, amount, n)});
}

node_id bv_rewriter::overflow(decl_kind kind, argument_view args) {
    unsigned w = width(args[0]);
    auto minimum = b.bv_number(-rational::power_of_two(w - 1), w);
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
    auto lower = b.bv_number(-rational::power_of_two(w - 1), 2 * w);
    auto upper = b.bv_number(rational::power_of_two(w - 1) - rational(1), 2 * w);
    auto above = b.mk_bv(OP_SLEQ, {value, upper});
    auto below = b.mk_bv(OP_SLEQ, {lower, value});
    if (kind == OP_BSMUL_NO_OVFL) return above;
    if (kind == OP_BSMUL_NO_UDFL) return below;
    return b.negate(b.mk_basic(OP_AND, {above, below}));
}

br_status bv_rewriter::reduce_eq(node_id lhs, node_id rhs, node_id& result) {
    if (b.equal(lhs, rhs)) { result = b.boolean(true); return BR_DONE; }
    unsigned w = width(lhs);
    rational x, y;
    bool nx = b.bv_numeral(lhs, x), ny = b.bv_numeral(rhs, y);
    if (nx && ny) { result = b.boolean(x == y); return BR_DONE; }
    if (nx) { std::swap(lhs, rhs); std::swap(nx, ny); std::swap(x, y); }
    if (ny && b.is_bv(lhs, OP_BMUL)) {
        rational coefficient(1), value, inverse;
        node_id term;
        bool supported = true;
        for (auto factor : b.args_view(lhs)) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (b.bv_numeral(factor, value))
                coefficient = mod(coefficient * value, rational::power_of_two(w));
            else if (term == node_id{}) term = factor;
            else { supported = false; break; }
        }
        if (supported && term != node_id{} && coefficient.is_odd() && coefficient.mult_inverse(w, inverse)) {
            auto value = b.bv_number(mod(inverse * y, rational::power_of_two(w)), w);
            result = b.mk_basic(OP_EQ, {term, value});
            return BR_REWRITE_FULL;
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
                auto part = mod2k(div(y, rational::power_of_two(offset)), size);
                if (b.bv_numeral(child, value)) {
                    if (value != part) { result = b.boolean(false); return BR_DONE; }
                }
                else {
                    pieces.push_back(child);
                    remaining += size;
                    expected = expected * rational::power_of_two(size) + part;
                }
            }
            if (pieces.empty()) result = b.boolean(true);
            else {
                auto unknown = concat(pieces);
                auto target = b.bv_number(expected, remaining);
                result = b.mk_basic(OP_EQ, {unknown, target});
            }
            return BR_REWRITE_FULL;
        }
    }
    if (w == 1 && ny && bv_rewriter_params(*m_params).bit2bool()) {
        auto value = bit(lhs, 0);
        result = y.is_one() ? value : b.negate(value);
        return BR_REWRITE_FULL;
    }
    if (bv_rewriter_params(*m_params).split_concat_eq() && (b.is_bv(lhs, OP_CONCAT) || b.is_bv(rhs, OP_CONCAT))) {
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
        return BR_REWRITE_FULL;
    }
    if (b.is_bv(lhs, OP_BNEG) && b.is_bv(rhs, OP_BNEG)) {
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
        return BR_REWRITE_FULL;
    }
    return normalize_eq(lhs, rhs, result);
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
        candidates.push_back(4); candidates.push_back(5);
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
                if (cuts.size() > arena_params(*m_params).lookahead_max_nodes()) return false;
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

br_status bv_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_APP || b.a.get_decl(n)->get_family_id() != b.bv.get_family_id()) return BR_FAILED;
    auto args = b.args_view(n);
    auto* decl = b.a.get_decl(n);
    auto kind = decl->get_decl_kind();
    rational x, y;
    switch (kind) {
    case OP_BADD: case OP_BSUB: case OP_BMUL: case OP_BNEG: result = polynomial(kind, args, width(n)); break;
    case OP_BAND: case OP_BOR: case OP_BXOR: result = bitwise(kind, args, width(n)); break;
    case OP_BNAND: case OP_BNOR: case OP_BXNOR: {
        if (args.empty()) return BR_FAILED;
        auto value = bitwise(kind == OP_BNAND ? OP_BAND : kind == OP_BNOR ? OP_BOR : OP_BXOR, args, width(n));
        // Binary XNOR folds introduce one complement per additional operand.
        result = kind == OP_BXNOR && args.size() > 1 && args.size() % 2 == 1 ?
            value : b.mk_bv(OP_BNOT, {value});
        break;
    }
    case OP_BNOT:
        if (b.bv_numeral(args[0], x)) result = b.bv_number(bitwise_not(width(n), x), width(n));
        else if (b.is_bv(args[0], OP_BNOT)) result = b.a.arg(args[0], 0);
        else if (bv_rewriter_params(*m_params).bv_not_simpl() && b.is_bv(args[0], OP_CONCAT)) {
            vector<node_id> pieces;
            for (auto child : b.args_view(args[0])) pieces.push_back(b.mk_bv(OP_BNOT, {child}));
            result = concat(pieces);
        }
        else return BR_FAILED;
        break;
    case OP_CONCAT: result = concat(args); break;
    case OP_EXTRACT: result = extract(decl->get_parameter(0).get_int(), decl->get_parameter(1).get_int(), args[0]); break;
    case OP_ZERO_EXT: case OP_SIGN_EXT: result = extension(kind == OP_SIGN_EXT, decl->get_parameter(0).get_int(), args[0]); break;
    case OP_REPEAT: {
        unsigned count = decl->get_parameter(0).get_int();
        vector<node_id> pieces(count, args[0]); result = concat(pieces); break;
    }
    case OP_BUDIV: case OP_BSDIV: case OP_BUREM: case OP_BSREM: case OP_BSMOD:
    case OP_BUDIV_I: case OP_BSDIV_I: case OP_BUREM_I: case OP_BSREM_I: case OP_BSMOD_I:
        return divide(kind, args[0], args[1], result);
    case OP_ULEQ: case OP_UGEQ: case OP_ULT: case OP_UGT: case OP_SLEQ: case OP_SGEQ: case OP_SLT: case OP_SGT:
        return compare(kind, args[0], args[1], result);
    case OP_BSHL: case OP_BLSHR: case OP_BASHR: {
        unsigned w = width(n);
        bool nx = b.bv_numeral(args[0], x), ny = b.bv_numeral(args[1], y);
        if (ny && y.is_zero()) result = args[0];
        else if (nx && x.is_zero()) result = args[0];
        else if (ny && y >= rational(w)) {
            if (kind != OP_BASHR) result = b.bv_number(rational(0), w);
            else { auto sign = bit(args[0], w - 1); result = b.mk_basic(OP_ITE, {sign, b.bv_number(rational(-1), w), b.bv_number(rational(0), w)}); }
        }
        else if (nx && ny) {
            unsigned amount = y.get_unsigned();
            rational value = kind == OP_BSHL ? x * rational::power_of_two(amount) :
                             div(kind == OP_BASHR ? signed_value(x, w) : x, rational::power_of_two(amount));
            result = b.bv_number(value, w);
        }
        else if (ny && kind == OP_BSHL) result = concat({extract(w - y.get_unsigned() - 1, 0, args[0]), b.bv_number(rational(0), y.get_unsigned())});
        else if (ny && kind == OP_BLSHR) result = concat({b.bv_number(rational(0), y.get_unsigned()), extract(w - 1, y.get_unsigned(), args[0])});
        else if (ny && kind == OP_BASHR) {
            unsigned amount = y.get_unsigned();
            auto sign = extract(w - 1, w - 1, args[0]);
            parameter count(amount);
            auto fill = amount == 1 ? sign : b.mk_bv(OP_REPEAT, {sign}, 1, &count);
            auto upper = extract(w - 1, amount, args[0]);
            result = concat({fill, upper});
        }
        else return BR_FAILED;
        break;
    }
    case OP_ROTATE_LEFT: case OP_ROTATE_RIGHT: result = rotate(kind == OP_ROTATE_LEFT, decl->get_parameter(0).get_int(), args[0]); break;
    case OP_EXT_ROTATE_LEFT: case OP_EXT_ROTATE_RIGHT:
        if (!b.bv_numeral(args[1], y)) return BR_FAILED;
        result = rotate(kind == OP_EXT_ROTATE_LEFT, mod(y, rational(width(n))).get_unsigned(), args[0]); break;
    case OP_BIT2BOOL: result = bit(args[0], decl->get_parameter(0).get_int()); break;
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
        else return BR_FAILED;
        break;
    }
    case OP_UBV2INT: case OP_SBV2INT:
        if (b.bv_numeral(args[0], x)) result = b.number(kind == OP_SBV2INT ? signed_value(x, width(args[0])) : x, b.arith.mk_int());
        else if (kind == OP_SBV2INT) {
            auto unsigned_value = b.mk_bv(OP_UBV2INT, args);
            auto modulus = b.number(rational::power_of_two(width(args[0])), b.arith.mk_int());
            auto negative = b.mk_arith(OP_SUB, {unsigned_value, modulus});
            result = b.mk_basic(OP_ITE, {bit(args[0], width(args[0]) - 1), negative, unsigned_value});
        }
        else if (b.is_bv(args[0], OP_CONCAT)) {
            unsigned offset = width(args[0]); vector<node_id> summands;
            for (auto child : b.args_view(args[0])) {
                offset -= width(child); auto value = b.mk_bv(OP_UBV2INT, {child});
                if (offset) value = b.mk_arith(OP_MUL, {b.number(rational::power_of_two(offset), b.arith.mk_int()), value});
                summands.push_back(value);
            }
            result = summands.size() == 1 ? summands[0] : b.mk_arith(OP_ADD, summands);
        }
        else return BR_FAILED;
        break;
    case OP_CARRY: {
        auto ab = b.mk_basic(OP_AND, {args[0], args[1]}), ac = b.mk_basic(OP_AND, {args[0], args[2]}), bc = b.mk_basic(OP_AND, {args[1], args[2]});
        result = b.mk_basic(OP_OR, {ab, ac, bc}); break;
    }
    case OP_XOR3: { auto first = b.mk_basic(OP_XOR, {args[0], args[1]}); result = b.mk_basic(OP_XOR, {first, args[2]}); break; }
    case OP_BUMUL_NO_OVFL: case OP_BSMUL_NO_OVFL: case OP_BSMUL_NO_UDFL: case OP_BUMUL_OVFL: case OP_BSMUL_OVFL:
    case OP_BSDIV_OVFL: case OP_BNEG_OVFL: case OP_BUADD_OVFL: case OP_BSADD_OVFL: case OP_BUSUB_OVFL: case OP_BSSUB_OVFL:
        result = overflow(kind, args); break;
    default: return BR_FAILED;
    }
    return BR_REWRITE_FULL;
}

}
