/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#include "util/gparams.h"
#include "ast/arena2/arena2_rewriter.h"
#include "ast/arena2/arena2_seq_rewriter.h"
#include "ast/arena2/arena2_char_rewriter.h"
#include "ast/arena2/rewrite_arena2.h"
#include "ast/reg_decl_plugins.h"
#include "ast/ast_pp.h"
#include <iostream>

namespace {

void check(ast_manager& m, expr* source, expr* expected, params_ref const& params = params_ref()) {
    expr_ref input(source, m), want(expected, m), output(m), again(m);
    arena2::rewrite_arena a(m);
    arena2::rewrite_arena_bridge bridge(a);
    arena2::arena_rewriter rw(a, params);
    auto imported = bridge.import_expr(input);
    auto count = a.num_nodes();
    rw(input, output);
    if (output != want)
        std::cerr << "arena sequence rewrite: " << mk_pp(input, m) << " -> " << mk_pp(output, m)
                  << ", expected " << mk_pp(want, m) << '\n';
    ENSURE(output == want);
    rw(output, again);
    ENSURE(again == output);
    ENSURE(a.num_nodes() == count && a.check_invariant());
    ENSURE(bridge.export_expr(imported) == input);
}

// arena1 proves these rewrites only in its certified plugins (arena_certified), which arena2 does
// not port (ARENA2_PLAN.md step E): the native plugins must leave the source unchanged.
void check_certified(ast_manager& m, expr* source, expr* /*certified_result*/) {
    check(m, source, source);
}

void strings() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util q(m);
    arith_util ar(m);
    expr_ref s(m.mk_const(symbol("s"), q.mk_string_sort()), m);
    expr_ref e(q.str.mk_string(zstring()), m), abc(q.str.mk_string(zstring("abc")), m);
    expr_ref t(m.mk_const(symbol("t"), q.mk_string_sort()), m);
    expr_ref u(m.mk_const(symbol("u"), q.mk_string_sort()), m);
    auto replace_all = [&](expr* source, expr* needle, expr* replacement) {
        expr* args[] = {source, needle, replacement};
        return expr_ref(m.mk_app(q.get_family_id(), OP_SEQ_REPLACE_ALL, 3, args), m);
    };
    check(m, replace_all(s, e, t), s);
    check(m, replace_all(s, t, t), s);
    check_certified(m, replace_all(e, s, e), e);
    check_certified(m, m.mk_eq(q.str.mk_concat(s, t), q.str.mk_concat(s, u)), m.mk_eq(t, u));
    check_certified(m, m.mk_eq(q.str.mk_concat(t, s), q.str.mk_concat(u, s)), m.mk_eq(t, u));
    expr_ref a(q.str.mk_string(zstring("a")), m), bc(q.str.mk_string(zstring("bc")), m);
    expr_ref b(q.str.mk_string(zstring("b")), m), x(q.str.mk_string(zstring("x")), m);
    expr_ref zero(ar.mk_int(0), m), one(ar.mk_int(1), m), two(ar.mk_int(2), m), minus(ar.mk_int(-1), m);
    expr_ref huge(ar.mk_numeral(rational("1000000000000000000000000"), true), m);
    check(m, q.str.mk_concat(e, q.str.mk_concat(a, bc)), abc);
    check(m, q.str.mk_concat(e, s), s);
    check(m, q.str.mk_length(q.str.mk_concat(a, s)), ar.mk_add(one, q.str.mk_length(s)));
    check(m, q.str.mk_substr(abc, one, huge), bc);
    check(m, q.str.mk_substr(abc, huge, one), e);
    check(m, q.str.mk_substr(s, minus, one), e);
    check(m, q.str.mk_substr(s, zero, q.str.mk_length(s)), s);
    check(m, q.str.mk_substr(s, zero, zero), e);
    check(m, q.str.mk_at(abc, one), b);
    check(m, q.str.mk_at(abc, minus), e);
    check(m, q.str.mk_at(e, zero), e);
    check(m, q.str.mk_nth(abc, two), q.mk_char('c'));
    expr_ref undefined_nth(q.str.mk_nth(abc, huge), m);
    check(m, undefined_nth, undefined_nth);
    check(m, q.str.mk_contains(abc, bc), m.mk_true());
    check(m, q.str.mk_contains(abc, x), m.mk_false());
    check(m, q.str.mk_contains(s, e), m.mk_true());
    check(m, q.str.mk_prefix(a, abc), m.mk_true());
    check(m, q.str.mk_suffix(bc, abc), m.mk_true());
    check(m, q.str.mk_prefix(bc, abc), m.mk_false());
    check(m, q.str.mk_index(abc, bc, zero), one);
    check(m, q.str.mk_index(abc, e, ar.mk_int(3)), ar.mk_int(3));
    check(m, q.str.mk_index(abc, e, huge), minus);
    check(m, q.str.mk_index(abc, a, minus), minus);
    check(m, q.str.mk_last_index(abc, e), ar.mk_int(3));
    check(m, q.str.mk_replace(abc, b, x), q.str.mk_string(zstring("axc")));
    check(m, q.str.mk_replace(s, e, x), q.str.mk_concat(x, s));
    check(m, q.str.mk_replace(s, x, x), s);
    expr_ref self_replaced(q.str.mk_replace(s, t, s), m);
    expr_ref self_prefix(q.str.mk_prefix(self_replaced, t), m);
    expr_ref prefix(q.str.mk_prefix(s, t), m);
    expr_ref self_suffix(q.str.mk_suffix(self_replaced, t), m);
    expr_ref suffix(q.str.mk_suffix(s, t), m);
    check_certified(m, self_prefix, prefix);
    check_certified(m, self_suffix, suffix);
    expr_ref other_replaced(q.str.mk_replace(s, t, u), m);
    expr_ref other_prefix(q.str.mk_prefix(other_replaced, t), m);
    check(m, other_prefix, other_prefix);
    expr_ref repeated(q.str.mk_string(zstring("aaaa")), m), pattern(q.str.mk_string(zstring("aa")), m);
    expr* replace_all_args[] = {repeated, pattern, b};
    check(m, m.mk_app(q.get_family_id(), OP_SEQ_REPLACE_ALL, 3, replace_all_args), q.str.mk_string(zstring("bb")));
    replace_all_args[1] = e;
    check(m, m.mk_app(q.get_family_id(), OP_SEQ_REPLACE_ALL, 3, replace_all_args), replace_all_args[0]);
    check(m, q.str.mk_stoi(q.str.mk_string(zstring("00042"))), ar.mk_int(42));
    check(m, q.str.mk_stoi(e), minus);
    check(m, q.str.mk_stoi(q.str.mk_string(zstring("-1"))), minus);
    check(m, q.str.mk_itos(minus), e);
    check(m, q.str.mk_itos(huge), q.str.mk_string(zstring("1000000000000000000000000")));
    check(m, q.str.mk_to_code(a), ar.mk_int('a'));
    check(m, q.str.mk_to_code(abc), minus);
    check(m, q.str.mk_from_code(ar.mk_int('a')), a);
    check(m, q.str.mk_from_code(huge), e);
    check(m, q.str.mk_is_digit(q.str.mk_string(zstring("9"))), m.mk_true());
    check(m, q.str.mk_is_digit(q.str.mk_string(zstring("99"))), m.mk_false());
    check(m, q.str.mk_lex_lt(a, abc), m.mk_true());
    check(m, q.str.mk_lex_le(s, s), m.mk_true());
    check(m, m.mk_eq(a, bc), m.mk_false());
    unsigned unicode_chars[] = {0, 0x10000, 0x2ffff};
    expr_ref unicode(q.str.mk_string(zstring(3, unicode_chars)), m);
    check(m, q.str.mk_length(unicode), ar.mk_int(3));
    check(m, q.str.mk_to_code(q.str.mk_at(unicode, one)), ar.mk_int(0x10000));
    expr_ref unicode_digit(q.str.mk_string(zstring(0xff19u)), m);
    check(m, q.str.mk_is_digit(unicode_digit), m.mk_false());
    check(m, q.str.mk_stoi(unicode_digit), minus);
    check(m, q.str.mk_from_code(minus), e);
    check(m, q.str.mk_from_code(ar.mk_int(q.max_char())), q.str.mk_string(zstring(q.max_char())));
    check(m, q.str.mk_from_code(ar.mk_int(q.max_char() + 1)), e);
    bv_util bv(m);
    check(m, q.str.mk_ubv2s(bv.mk_numeral(rational(255), 8)), q.str.mk_string(zstring("255")));
    check(m, q.str.mk_sbv2s(bv.mk_numeral(rational(255), 8)), q.str.mk_string(zstring("-1")));
}

void sequences_and_characters() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util q(m);
    arith_util ar(m);
    bv_util bv(m);
    expr_ref x(m.mk_const(symbol("x"), ar.mk_int()), m), y(m.mk_const(symbol("y"), ar.mk_int()), m);
    sort_ref ints(q.str.mk_seq(ar.mk_int()), m);
    expr_ref p(m.mk_const(symbol("p"), ints), m), r(m.mk_const(symbol("r"), ints), m);
    expr_ref t(m.mk_const(symbol("t"), ints), m);
    check_certified(m, m.mk_eq(q.str.mk_concat(p, r), q.str.mk_concat(p, t)), m.mk_eq(r, t));
    check_certified(m, m.mk_eq(q.str.mk_concat(r, p), q.str.mk_concat(t, p)), m.mk_eq(r, t));
    expr_ref unit(q.str.mk_unit(x), m), other(q.str.mk_unit(y), m), e(q.str.mk_empty(ints), m);
    auto replace_all = [&](expr* source, expr* needle, expr* replacement) {
        expr* args[] = {source, needle, replacement};
        return expr_ref(m.mk_app(q.get_family_id(), OP_SEQ_REPLACE_ALL, 3, args), m);
    };
    check(m, replace_all(p, e, r), p);
    check(m, replace_all(p, r, r), p);
    check_certified(m, replace_all(e, p, e), e);
    expr_ref self_replaced(q.str.mk_replace(p, r, p), m);
    expr_ref self_prefix(q.str.mk_prefix(self_replaced, r), m);
    expr_ref prefix(q.str.mk_prefix(p, r), m);
    expr_ref self_suffix(q.str.mk_suffix(self_replaced, r), m);
    expr_ref suffix(q.str.mk_suffix(p, r), m);
    check_certified(m, self_prefix, prefix);
    check_certified(m, self_suffix, suffix);
    expr_ref zero(ar.mk_int(0), m), one(ar.mk_int(1), m);
    check(m, q.str.mk_concat(e, unit), unit);
    check(m, q.str.mk_length(unit), one);
    check(m, q.str.mk_at(unit, zero), unit);
    check(m, q.str.mk_nth(unit, zero), x);
    check(m, m.mk_eq(unit, other), m.mk_eq(x, y));
    check(m, m.mk_eq(e, unit), m.mk_false());
    expr_ref c(m.mk_const(symbol("ch"), q.mk_char_sort()), m), a(q.mk_char('a'), m), digit(q.mk_char('7'), m);
    auto cf = q.get_char_family_id();
    check(m, q.mk_le(c, c), m.mk_true());
    check(m, q.mk_le(q.mk_char(0), c), m.mk_true());
    check(m, q.mk_le(c, q.mk_char(q.max_char())), m.mk_true());
    check(m, q.mk_le(a, digit), m.mk_false());
    check(m, q.mk_char2int(a), ar.mk_int('a'));
    check(m, q.mk_char_is_digit(digit), m.mk_true());
    check(m, q.mk_char_is_digit(a), m.mk_false());
    check(m, m.mk_app(cf, OP_CHAR_TO_BV, a.get()), bv.mk_numeral(rational('a'), q.num_bits()));
    check(m, m.mk_app(cf, OP_CHAR_FROM_BV, bv.mk_numeral(rational('a'), q.num_bits())), a);
    check(m, m.mk_app(cf, OP_CHAR_FROM_BV, m.mk_app(cf, OP_CHAR_TO_BV, c.get())), c);
    expr_ref out_of_range(m.mk_app(cf, OP_CHAR_FROM_BV, bv.mk_numeral(rational(q.max_char() + 1), q.num_bits())), m);
    check(m, out_of_range, out_of_range);
    check(m, m.mk_eq(a, digit), m.mk_false());
    params_ref params;
    params.set_bool("coalesce_chars", false);
    expr_ref singleton(q.str.mk_unit(a), m), text(q.str.mk_string(zstring("a")), m);
    check(m, singleton, singleton, params);
    check(m, text, singleton, params);
    check(m, q.str.mk_unit(a), text);
}

void regular_expressions() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util q(m);
    sort_ref rs(q.re.mk_re(q.mk_string_sort()), m);
    expr_ref e(q.str.mk_string(zstring()), m), a(q.str.mk_string(zstring("a")), m);
    expr_ref b(q.str.mk_string(zstring("b")), m), ab(q.str.mk_string(zstring("ab")), m);
    expr_ref ra(q.re.mk_to_re(a), m), rb(q.re.mk_to_re(b), m), eps(q.re.mk_to_re(e), m);
    expr_ref none(q.re.mk_empty(rs), m), all(q.re.mk_full_seq(rs), m), any(q.re.mk_full_char(rs), m);
    check(m, q.re.mk_union(none, ra), ra);
    check(m, q.re.mk_inter(all, ra), ra);
    check(m, q.re.mk_concat(eps, ra), ra);
    check(m, q.re.mk_concat(none, ra), none);
    check(m, q.re.mk_diff(ra, ra), none);
    check(m, q.re.mk_complement(q.re.mk_complement(ra)), ra);
    check(m, q.re.mk_star(none), eps);
    check(m, q.re.mk_plus(none), none);
    check(m, q.re.mk_opt(none), eps);
    check(m, q.re.mk_range(b, a), none);
    check(m, q.re.mk_range(a, a), ra);
    check(m, q.re.mk_in_re(ab, q.re.mk_concat(ra, rb)), m.mk_true());
    check(m, q.re.mk_in_re(a, q.re.mk_concat(ra, rb)), m.mk_false());
    check(m, q.re.mk_in_re(ab, q.re.mk_star(q.re.mk_union(ra, rb))), m.mk_true());
    check(m, q.re.mk_in_re(ab, q.re.mk_star(ra)), m.mk_false());
    check(m, q.re.mk_in_re(e, q.re.mk_plus(ra)), m.mk_false());
    check(m, q.re.mk_in_re(e, q.re.mk_plus(q.re.mk_opt(ra))), m.mk_true());
    check(m, q.re.mk_in_re(e, q.re.mk_inter(eps, q.re.mk_complement(ra))), m.mk_true());
    check(m, q.re.mk_in_re(e, q.re.mk_inter(eps, q.re.mk_complement(eps))), m.mk_false());
    check(m, q.re.mk_in_re(e, q.re.mk_concat(q.re.mk_opt(ra), q.re.mk_opt(rb))), m.mk_true());
    check(m, q.re.mk_in_re(a, q.re.mk_range(a, b)), m.mk_true());
    check(m, q.re.mk_in_re(ab, any), m.mk_false());
    check(m, q.re.mk_in_re(ab, q.re.mk_complement(ra)), m.mk_true());
    check(m, q.re.mk_in_re(a, q.re.mk_inter(q.re.mk_range(a, b), q.re.mk_complement(rb))), m.mk_true());
    expr_ref symbolic(m.mk_const(symbol("r"), rs), m);
    expr_ref unknown(q.re.mk_in_re(ab, symbolic), m);
    check(m, unknown, unknown);
    expr_ref unsupported(q.re.mk_reverse(symbolic), m);
    check(m, unsupported, unsupported);
    expr_ref bound(m.mk_const(symbol("range_bound"), q.mk_string_sort()), m);
    expr_ref symbolic_range(q.re.mk_range(bound, bound), m);
    check(m, symbolic_range, symbolic_range);
}

void native_payload_barrier() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util q(m);
    arith_util ar(m);
    expr_ref input(q.str.mk_length(q.str.mk_string(zstring("abc"))), m), expected(ar.mk_int(3), m);
    arena2::rewrite_arena a(m);
    arena2::rewrite_arena_bridge bridge(a);
    arena2::rewrite_builder builder(a);
    arena2::seq_rewriter seq_rw(builder);
    arena2::char_rewriter char_rw(builder);
    auto id = bridge.import_expr(input);
    auto expected_id = bridge.import_expr(expected);
    auto asts = m.get_num_asts();
    arena2::node_id result;
    ENSURE(seq_rw.reduce(id, result).first == BR_DONE);
    ENSURE(m.get_num_asts() == asts && builder.equal(result, expected_id));
    expr_ref char_input(q.mk_char2int(q.mk_char('a')), m), char_expected(ar.mk_int('a'), m);
    id = bridge.import_expr(char_input);
    expected_id = bridge.import_expr(char_expected);
    asts = m.get_num_asts();
    ENSURE(char_rw.reduce(id, result).first == BR_DONE);
    ENSURE(m.get_num_asts() == asts && builder.equal(result, expected_id));
    expr_ref seq_symbol(m.mk_const(symbol("unknown_seq"), q.mk_string_sort()), m);
    expr_ref nth(q.str.mk_nth(seq_symbol, ar.mk_int(-1)), m);
    id = bridge.import_expr(nth);
    auto nodes = a.num_nodes();
    ENSURE(seq_rw.reduce(id, result).first == BR_FAILED && a.num_nodes() == nodes);
    params_ref params;
    params.set_bool("coalesce_chars", false);
    seq_rw.updt_params(params);
    expr_ref unit(q.str.mk_unit(q.mk_char('a')), m);
    id = bridge.import_expr(unit);
    ENSURE(seq_rw.reduce(id, result).first == BR_FAILED);
}

void regex_union_budget() {
    for (auto mode : {PGM_DISABLED, PGM_ENABLED}) {
        ast_manager m(ast_config{mode});
        reg_decl_plugins(m);
        seq_util q(m);
        sort_ref regex(q.re.mk_re(q.mk_string_sort()), m);
        expr_ref r(m.mk_const(symbol("budget_r"), regex), m);
        {
            params_ref params;
            arena2::rewrite_arena a(m);
            arena2::rewrite_arena_bridge bridge(a);
            arena2::rewrite_builder b(a, params);
            arena2::seq_rewriter native(b, params);
            for (unsigned leaves : {2048u, 2049u}) {
                expr_ref body(q.re.mk_star(r), m);
                for (unsigned i = 1; i < leaves; ++i) body = q.re.mk_union(body, r);
                expr_ref input(q.re.mk_star(body), m);
                auto n = bridge.import_expr(input);
                arena2::node_id result;
                auto status = native.reduce(n, result).first;
                ENSURE(status == (leaves == 2048 ? BR_REWRITE_FULL : BR_FAILED));
                if (status != BR_FAILED) ENSURE(bridge.export_expr(result));
            }
        }
    }
}

void benchmark_gap_rules() {
    ast_manager m;
    reg_decl_plugins(m);
    seq_util q(m);
    arith_util ar(m);
    expr_ref x(m.mk_const(symbol("gap_x"), q.mk_string_sort()), m);
    expr_ref y(m.mk_const(symbol("gap_y"), q.mk_string_sort()), m);
    expr_ref n(m.mk_const(symbol("gap_n"), ar.mk_int()), m);
    expr_ref chunk(q.str.mk_string(zstring("alphabet")), m), needle(q.str.mk_string(zstring("pha")), m);
    expr_ref source(q.str.mk_concat(x, q.str.mk_concat(chunk, y)), m);
    check(m, q.str.mk_contains(source, needle), m.mk_true());
    params_ref params;
    params.set_bool("coalesce_chars", false);
    check(m, q.str.mk_contains(source, needle), m.mk_true(), params);
    expr_ref missing(q.str.mk_contains(q.str.mk_concat(x, chunk), q.str.mk_string(zstring("xyz"))), m);
    check(m, missing, missing);
    expr_ref zero(ar.mk_int(0), m), minus_one(ar.mk_int(-1), m);
    check(m, q.str.mk_stoi(q.str.mk_itos(n)), m.mk_ite(ar.mk_ge(n, zero), n, minus_one));
    check(m, q.str.mk_stoi(q.str.mk_itos(n)), m.mk_ite(ar.mk_ge(n, zero), n, minus_one), params);
    expr_ref negative(ar.mk_mul(ar.mk_int(-1), n), m);
    check(m, q.str.mk_stoi(q.str.mk_itos(negative)), m.mk_ite(ar.mk_le(n, zero), negative, minus_one));
    check(m, q.str.mk_stoi(q.str.mk_itos(ar.mk_int(-7))), minus_one);
    check(m, q.str.mk_stoi(q.str.mk_itos(ar.mk_int(7))), ar.mk_int(7));
    expr_ref a(q.re.mk_to_re(q.str.mk_string(zstring("68"))), m);
    expr_ref b(q.re.mk_range(q.str.mk_string(zstring("3")), q.str.mk_string(zstring("9"))), m);
    expr_ref closure(q.re.mk_star(q.re.mk_union(a, b)), m);
    check(m, q.re.mk_star(q.re.mk_union(q.re.mk_star(a), b)), closure);
    check(m, q.re.mk_star(q.re.mk_union(q.re.mk_plus(a), b)), closure);
    check(m, q.re.mk_star(q.re.mk_union(q.re.mk_star(q.re.mk_plus(a)), b)), closure);
    expr_ref ra(q.re.mk_to_re(q.str.mk_string(zstring("564"))), m);
    expr_ref rb(q.re.mk_to_re(q.str.mk_string(zstring("5"))), m);
    check(m, q.re.mk_concat(ra, rb), q.re.mk_to_re(q.str.mk_string(zstring("5645"))));
    check(m, q.re.mk_in_re(q.str.mk_string(zstring("68683")),
                         q.re.mk_star(q.re.mk_union(q.re.mk_plus(a), b))), m.mk_true());
    check(m, q.re.mk_in_re(q.str.mk_string(zstring()),
                         q.re.mk_star(q.re.mk_union(q.re.mk_plus(a), b))), m.mk_true());

    arena2::rewrite_arena arena(m);
    arena2::rewrite_arena_bridge bridge(arena);
    arena2::rewrite_builder builder(arena);
    arena2::seq_rewriter native(builder);
    expr_ref contains(q.str.mk_contains(source, needle), m), yes(m.mk_true(), m);
    auto input = bridge.import_expr(contains);
    auto expected = bridge.import_expr(yes);
    auto asts = m.get_num_asts();
    arena2::node_id result;
    ENSURE(native.reduce(input, result).first == BR_DONE);
    ENSURE(m.get_num_asts() == asts && builder.equal(result, expected));
}

}

void tst_arena2_seq_rewriter() {
    struct reset_globals { ~reset_globals() { gparams::reset(); } } reset;
    regex_union_budget();
    strings();
    sequences_and_characters();
    regular_expressions();
    native_payload_barrier();
    benchmark_gap_rules();
}
