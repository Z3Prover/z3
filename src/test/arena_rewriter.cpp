/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_rewriter.h"
#include "ast/arena/rewriter_plugin.h"
#include "ast/arena/certified_rewrite_builder.h"
#include "ast/arena/certified_basic_rewriter.h"
#include "ast/arena/certified_arith_rewriter.h"
#include "ast/arena/certified_bv_rewriter.h"
#include "ast/arena/generated/Z3ArenaPilot.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/arena/rewrite_arena_proof.h"
#include "ast/reg_decl_plugins.h"
#include "ast/array_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/ast_smt2_pp.h"
#include "ast/proofs/proof_checker.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "solver/solver.h"
#include "smt/smt_solver.h"
#include <iostream>
#include <filesystem>
#include <fstream>
#include <limits>
#include <sstream>

using arena::rewrite_arena;
using arena::rewrite_arena_bridge;
using arena::arena_rewriter;

static void valid(ast_manager& m, expr* formula, ptr_vector<expr> const* finite = nullptr) {
    expr_ref simplified(m);
    th_rewriter reference(m);
    if (finite) {
        bv_util bv(m);
        unsigned bits = 0;
        for (auto variable : *finite) bits += bv.get_bv_size(variable);
        ENSURE(bits <= 8);
        for (unsigned assignment = 0; assignment < (1u << bits); ++assignment) {
            expr_safe_replace substitute(m);
            unsigned offset = 0;
            for (auto variable : *finite) {
                unsigned width = bv.get_bv_size(variable);
                expr_ref value(bv.mk_numeral(rational((assignment >> offset) & ((1u << width) - 1)), width), m);
                substitute.insert(variable, value);
                offset += width;
            }
            substitute(formula, simplified);
            reference(simplified);
            ENSURE(m.is_true(simplified));
        }
        return;
    }
    reference(formula, simplified);
    if (m.is_true(simplified)) return;
    solver_ref s = mk_smt_solver(m, params_ref(), symbol::null);
    expr_ref negated(m.mk_not(simplified), m);
    s->assert_expr(negated);
    scoped_rlimit limit(m.limit(), 1000000);
    auto status = s->check_sat(0, nullptr);
    if (status != l_false) std::cerr << "native rewrite equivalence " << (status == l_undef ? "unknown" : "counterexample")
                                  << " (" << s->reason_unknown() << "): " << mk_pp(formula, m) << "\n";
    ENSURE(status == l_false);
}

static void check(ast_manager& m, expr* source, expr* expected = nullptr, params_ref const& params = params_ref(),
                  ptr_vector<expr> const* finite = nullptr) {
    expr_ref before(source, m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena_rewriter rewriter(a, params);
    auto id = bridge.import_expr(before);
    auto mark = a.mark();
    auto nodes = a.num_nodes();
    auto result = rewriter.rewrite(id);
    expr_ref after = bridge.export_expr(result);
    if (expected && after != expected) {
        std::cerr << "native arena result: " << mk_pp(before, m) << " -> " << mk_pp(after, m)
                  << ", expected " << mk_pp(expected, m) << "\n";
        ENSURE(after == expected);
    }
    expr_ref equality(m.mk_eq(before, after), m);
    valid(m, equality, finite);
    ENSURE(a.check_invariant());
    auto stable_nodes = a.num_nodes();
    ENSURE(rewriter.rewrite(id) == result);
    ENSURE(rewriter.num_steps() == 0);
    ENSURE(a.num_nodes() == stable_nodes);
    if (m.proofs_enabled()) {
        proof_ref proof = a.extract_proof(id);
        ENSURE(m.get_fact(proof) == equality);
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(proof, conditions));
        for (expr* condition : conditions) valid(m, condition, finite);
    }
    a.rollback(mark);
    ENSURE(bridge.export_expr(id) == before);
    ENSURE(a.num_nodes() == nodes);
    ENSURE(a.check_invariant());
    auto again = rewriter.rewrite(id);
    ENSURE(bridge.export_expr(again) == after);
    ENSURE(rewriter.num_steps() > 0);
}

static void boolean_rules() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    expr_ref q(m.mk_const(symbol("q"), m.mk_bool_sort()), m);
    expr_ref np(m.mk_not(p), m), nq(m.mk_not(q), m);
    expr_ref both(m.mk_and(p, q), m), either(m.mk_or(p, q), m);
    check(m, m.mk_and(p, np), m.mk_false());
    check(m, m.mk_or(p, np), m.mk_true());
    check(m, m.mk_and(p, either), p);
    check(m, m.mk_or(p, both), p);
    check(m, m.mk_eq(np, nq), m.mk_eq(p, q));
    check(m, m.mk_ite(np, m.mk_false(), m.mk_true()), p);
    check(m, m.mk_implies(p, q));
    check(m, m.mk_xor(p, p), m.mk_false());
    expr* distinct[] = {p, q, np};
    check(m, m.mk_distinct(3, distinct), m.mk_false());
    bv_util bv(m);
    expr_ref bit_zero(m.mk_app(bv.get_family_id(), OP_BIT0), m), numeral_zero(bv.mk_numeral(rational(0), 1), m);
    expr_ref bit_one(m.mk_app(bv.get_family_id(), OP_BIT1), m);
    expr* equal_literals[] = {bit_zero, numeral_zero, bit_one};
    check(m, m.mk_distinct(3, equal_literals), m.mk_false());
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref shared(m.mk_and(p, m.mk_true()), m);
    expr_ref shared_parent(m.mk_app(f.get(), shared.get(), shared.get()), m);
    expr_ref expected_parent(m.mk_app(f.get(), p.get(), p.get()), m);
    check(m, shared_parent, expected_parent);
    params_ref params;
    params.set_bool("elim_and", true);
    params.set_bool("elim_ite", true);
    check(m, both, nullptr, params);
    check(m, m.mk_ite(p, q, nq), nullptr, params);
}

static void arithmetic_rules() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    arith_util arith(m);
    expr_ref x(m.mk_const(symbol("x"), arith.mk_int()), m);
    expr_ref y(m.mk_const(symbol("y"), arith.mk_int()), m);
    expr_ref z(m.mk_const(symbol("z"), arith.mk_real()), m);
    expr_ref zero(arith.mk_int(0), m), one(arith.mk_int(1), m), two(arith.mk_int(2), m);
    expr_ref five(arith.mk_int(5), m), seven(arith.mk_int(7), m);
    expr_ref minus_seven(arith.mk_int(-7), m), minus_three(arith.mk_int(-3), m), three(arith.mk_int(3), m);
    expr_ref sum(arith.mk_add(x, y), m), negx(arith.mk_uminus(x), m), twice(arith.mk_mul(two, x), m);
    check(m, arith.mk_add(sum, negx), y);
    check(m, arith.mk_sub(sum, y), x);
    check(m, arith.mk_mul(zero, sum), zero);
    check(m, arith.mk_lt(twice, five), arith.mk_le(x, two));
    check(m, m.mk_eq(twice, five), m.mk_false());
    check(m, arith.mk_idiv(minus_seven, three), minus_three);
    check(m, arith.mk_mod(minus_seven, minus_three), two);
    check(m, arith.mk_rem(minus_seven, minus_three), arith.mk_int(-2));
    check(m, arith.mk_idiv(x, x));
    check(m, arith.mk_mod(x, x));
    check(m, arith.mk_div(z, z));
    expr_ref fraction(arith.mk_numeral(rational(-7, 2), false), m);
    check(m, arith.mk_to_int(fraction), arith.mk_int(-4));
    check(m, arith.mk_is_int(fraction), m.mk_false());
    params_ref params;
    params.set_bool("som", true);
    check(m, arith.mk_mul(sum, sum), nullptr, params);
    params.reset();
    params.set_bool("hoist_mul", true);
    expr_ref xz(arith.mk_mul(x, y), m), xx(arith.mk_mul(x, x), m);
    check(m, arith.mk_add(xz, xx), nullptr, params);
    params.reset();
    params.set_bool("mul_to_power", true);
    check(m, xx, nullptr, params);
}

static void bv_constants() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    th_rewriter reference(m);
    decl_kind kinds[] = {OP_BADD, OP_BSUB, OP_BMUL, OP_BAND, OP_BOR, OP_BXOR, OP_BUDIV, OP_BSDIV,
        OP_BUREM, OP_BSREM, OP_BSMOD, OP_BSHL, OP_BLSHR, OP_BASHR, OP_ULEQ, OP_SLEQ,
        OP_ULT, OP_SLT, OP_EXT_ROTATE_LEFT, OP_EXT_ROTATE_RIGHT, OP_BUADD_OVFL, OP_BSADD_OVFL,
        OP_BUSUB_OVFL, OP_BSSUB_OVFL, OP_BSMUL_NO_OVFL, OP_BSMUL_NO_UDFL, OP_BUMUL_NO_OVFL};
    for (unsigned width : {1u, 3u}) {
        for (unsigned x = 0; x < (1u << width); ++x) {
            expr_ref lhs(bv.mk_numeral(rational(x), width), m);
            for (unsigned y = 0; y < (1u << width); ++y) {
                expr_ref rhs(bv.mk_numeral(rational(y), width), m);
                for (auto kind : kinds) {
                    expr_ref source(m.mk_app(bv.get_family_id(), kind, lhs, rhs), m), expected(m);
                    reference(source, expected);
                    check(m, source, expected);
                }
            }
        }
    }
}

static void bv_symbolic() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    bv_util bv(m);
    arith_util arith(m);
    expr_ref x(m.mk_const(symbol("x"), bv.mk_sort(8)), m), y(m.mk_const(symbol("y"), bv.mk_sort(8)), m);
    expr_ref i(m.mk_const(symbol("i"), arith.mk_int()), m);
    expr_ref zero(bv.mk_numeral(rational(0), 8), m), two(bv.mk_numeral(rational(2), 8), m);
    expr_ref all(bv.mk_numeral(rational(255), 8), m);
    expr_ref nx(bv.mk_bv_not(x), m), sum(bv.mk_bv_add(x, y), m), neg(bv.mk_bv_neg(x), m);
    check(m, bv.mk_bv_and(x, nx), zero);
    check(m, bv.mk_bv_or(x, nx), all);
    check(m, bv.mk_bv_add(sum, neg), y);
    check(m, bv.mk_bv_udiv(x, two));
    check(m, bv.mk_bv_urem(x, two));
    check(m, bv.mk_bv_sdiv(x, zero));
    check(m, bv.mk_bv_ashr(x, all));
    expr_ref high(bv.mk_extract(7, 4, x), m), low(bv.mk_extract(3, 0, x), m);
    check(m, bv.mk_concat(high, low), x);
    expr_ref joined(bv.mk_concat(x, y), m);
    check(m, bv.mk_extract(11, 4, joined));
    check(m, bv.mk_zero_extend(8, x));
    check(m, bv.mk_sign_extend(8, x));
    check(m, bv.mk_bit2bool(sum, 2));
    expr_ref small_x(bv.mk_extract(2, 0, x), m), small_y(bv.mk_extract(2, 0, y), m);
    check(m, bv.mk_bvsmul_no_ovfl(small_x, small_y));
    check(m, bv.mk_bvsmul_no_udfl(small_x, small_y));
    check(m, bv.mk_bvumul_no_ovfl(small_x, small_y));
    expr_ref cx(m.mk_const(symbol("cx"), bv.mk_sort(3)), m), cy(m.mk_const(symbol("cy"), bv.mk_sort(3)), m);
    ptr_vector<expr> finite;
    finite.push_back(cx);
    finite.push_back(cy);
    expr_ref ix(bv.mk_ubv2int(cx), m), iy(bv.mk_ubv2int(cy), m), isum(arith.mk_add(ix, iy), m);
    check(m, bv.mk_int2bv(3, isum), nullptr, params_ref(), &finite);
    check(m, bv.mk_int2bv(8, i));
    expr_ref bit(m.mk_const(symbol("bit"), bv.mk_sort(1)), m), bit_one(bv.mk_numeral(rational(1), 1), m);
    check(m, m.mk_eq(bit, bit_one), bv.mk_bit2bool(bit, 0));
    params_ref params;
    params.set_bool("bv_sort_ac", false);
    check(m, bv.mk_bv_and(x, y), nullptr, params);
    check(m, sum, nullptr, params);
}

static void driver_state() {
    ast_manager m;
    reg_decl_plugins(m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena_rewriter rewriter(a);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref deep(p, m);
    for (unsigned i = 0; i < 4096; ++i) deep = m.mk_app(f.get(), deep.get());
    auto id = bridge.import_expr(deep);
    auto nodes = a.num_nodes();
    ENSURE(rewriter.rewrite(id) == id);
    ENSURE(a.num_nodes() == nodes);
    ENSURE(rewriter.num_steps() == 4097);
    rewriter.rewrite(id);
    ENSURE(rewriter.num_steps() == 0);
    rewriter.updt_params(params_ref());
    rewriter.rewrite(id);
    ENSURE(rewriter.num_steps() == 4097);
    expr_ref source(m.mk_and(p, m.mk_true()), m);
    auto parent = bridge.import_expr(source);
    auto mark = a.mark();
    auto records = a.num_undo_records();
    auto proof_records = a.num_proof_records();
    params_ref params;
    params.set_uint("max_steps", 1);
    rewriter.updt_params(params);
    bool rejected = false;
    try { rewriter.rewrite(parent); }
    catch (rewriter_exception const&) { rejected = true; }
    ENSURE(rejected);
    ENSURE(a.num_undo_records() == records);
    ENSURE(a.num_proof_records() == proof_records);
    ENSURE(bridge.export_expr(parent) == source);
    ENSURE(a.check_invariant());
    rewriter.updt_params(params_ref());
    rejected = false;
    try {
        scoped_rlimit limit(m.limit(), 2);
        rewriter.rewrite(parent);
    }
    catch (rewriter_exception const&) { rejected = true; }
    ENSURE(rejected);
    ENSURE(a.num_undo_records() == records);
    ENSURE(a.num_proof_records() == proof_records);
    ENSURE(bridge.export_expr(parent) == source);
    ENSURE(bridge.export_expr(rewriter.rewrite(parent)) == p);
    a.rollback(mark);
    ENSURE(bridge.export_expr(parent) == source);
}

static void depth_ordering() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    expr_ref q(m.mk_const(symbol("q"), m.mk_bool_sort()), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref deep(p, m);
    for (unsigned i = 0; i < 4; ++i) deep = m.mk_not(deep);
    expr_ref shallow(m.mk_and(q, m.mk_true()), m);
    expr_ref source(m.mk_app(f.get(), deep.get(), shallow.get()), m);
    expr_ref expected(m.mk_app(f.get(), p.get(), q.get()), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena_rewriter rewriter(a);
    auto id = bridge.import_expr(source);
    auto shallow_id = a.arg(id, 1);
    unsigned begin = a.num_proof_records();
    rewriter.rewrite(id);
    ENSURE(bridge.export_expr(id) == expected);
    unsigned replacements = 0;
    for (unsigned i = begin; i < a.num_proof_records(); ++i) {
        auto record = a.get_proof_record(i);
        if (record.tag != rewrite_arena::proof_record::kind::replacement) continue;
        if (replacements++ == 0) ENSURE(record.node == shallow_id);
    }
    ENSURE(replacements == 3);
    ENSURE(a.check_invariant());
    check(m, source, expected);
}

static void depth_growing_replacement() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    expr_ref q(m.mk_const(symbol("q"), m.mk_bool_sort()), m);
    expr_ref r(m.mk_const(symbol("r"), m.mk_bool_sort()), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref conjunction(m.mk_and(p, q), m), left(conjunction, m), right(r, m);
    for (unsigned i = 0; i < 2; ++i) left = m.mk_not(left);
    for (unsigned i = 0; i < 4; ++i) right = m.mk_not(right);
    expr_ref source(m.mk_app(f.get(), left.get(), right.get()), m);
    expr_ref np(m.mk_not(p), m), nq(m.mk_not(q), m);
    expr_ref disjunction(m.mk_or(np, nq), m), normalized(m.mk_not(disjunction), m);
    expr_ref expected(m.mk_app(f.get(), normalized.get(), r.get()), m);
    params_ref params;
    params.set_bool("elim_and", true);
    params.set_bool("sort_disjunctions", false);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena_rewriter rewriter(a, params);
    auto id = bridge.import_expr(source);
    auto left_inner = a.arg(a.arg(id, 0), 0);
    auto right_outer = a.arg(id, 1);
    unsigned begin = a.num_proof_records();
    rewriter.rewrite(id);
    ENSURE(bridge.export_expr(id) == expected);
    bool right_rewritten = false, left_rewritten = false;
    for (unsigned i = begin; i < a.num_proof_records(); ++i) {
        auto record = a.get_proof_record(i);
        if (record.tag != rewrite_arena::proof_record::kind::replacement) continue;
        if (record.node == right_outer) right_rewritten = true;
        if (record.node == left_inner) {
            ENSURE(right_rewritten);
            left_rewritten = true;
        }
    }
    ENSURE(left_rewritten);
    ENSURE(a.check_invariant());
    check(m, source, expected, params);
}

class test_array_plugin : public arena::rewriter_plugin {
    arena::rewrite_builder b;
    family_id m_family;
    bool m_enabled = false;
    unsigned& m_destroyed;
public:
    test_array_plugin(rewrite_arena& a, family_id family, unsigned& destroyed):
        b(a), m_family(family), m_destroyed(destroyed) {}
    ~test_array_plugin() override { ++m_destroyed; }
    family_id get_family_id() const override { return m_family; }
    void updt_params(params_ref const& params) override { m_enabled = params.get_bool("test_array_rewriting", false); }
    br_status reduce(arena::node_id n, arena::node_id& result) override {
        if (!m_enabled || !b.is(n, m_family, OP_SELECT)) return BR_FAILED;
        auto a = b.a.arg(n, 0);
        if (!b.is(a, m_family, OP_STORE) || !b.equal(b.a.arg(n, 1), b.a.arg(a, 1))) return BR_FAILED;
        result = b.a.arg(a, 2);
        return BR_REWRITE_FULL;
    }
    br_status reduce_eq(arena::node_id lhs, arena::node_id rhs, arena::node_id& result) override {
        if (!m_enabled || !b.is(lhs, m_family, OP_CONST_ARRAY) || !b.is(rhs, m_family, OP_CONST_ARRAY)) return BR_FAILED;
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
        return BR_REWRITE_FULL;
    }
};

static void plugin_registration() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util arrays(m);
    sort_ref s(arrays.mk_array_sort(arith.mk_int(), m.mk_bool_sort()), m);
    expr_ref a0(m.mk_const(symbol("a"), s), m);
    expr_ref i(m.mk_const(symbol("i"), arith.mk_int()), m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    expr* store_args[] = {a0, i, p};
    expr_ref store(arrays.mk_store(3, store_args), m), source(arrays.mk_select(store, i), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    unsigned destroyed = 0;
    {
        params_ref params;
        params.set_bool("test_array_rewriting", true);
        arena_rewriter rewriter(a, params);
        ENSURE(params.get_bool("test_array_rewriting", false));
        auto id = bridge.import_expr(source);
        auto mark = a.mark();
        ENSURE(rewriter.rewrite(id) == id);
        ENSURE(bridge.export_expr(id) == source);
        rewriter.register_plugin(alloc(test_array_plugin, a, arrays.get_family_id(), destroyed));
        ENSURE(bridge.export_expr(rewriter.rewrite(id)) == p);
        ENSURE(rewriter.num_steps() > 0);
        proof_ref proof = a.extract_proof(id);
        ENSURE(m.get_fact(proof) == m.mk_eq(source, p));
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(proof, conditions));
        for (expr* condition : conditions) valid(m, condition);
        a.rollback(mark);
        params.set_bool("test_array_rewriting", false);
        rewriter.updt_params(params);
        ENSURE(bridge.export_expr(rewriter.rewrite(id)) == source);
        params.set_bool("test_array_rewriting", true);
        rewriter.updt_params(params);
        ENSURE(params.get_bool("test_array_rewriting", false));
        ENSURE(bridge.export_expr(rewriter.rewrite(id)) == p);

        expr_ref lhs(arrays.mk_const_array(s, m.mk_true()), m), rhs(arrays.mk_const_array(s, p), m);
        expr_ref equality(m.mk_eq(lhs, rhs), m);
        auto eq = bridge.import_expr(equality);
        ENSURE(bridge.export_expr(rewriter.rewrite(eq)) == p);
        valid(m, m.mk_eq(equality, p));
        bool rejected = false;
        try { rewriter.register_plugin(alloc(test_array_plugin, a, arrays.get_family_id(), destroyed)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && destroyed == 1);
        rejected = false;
        try { rewriter.register_plugin(alloc(test_array_plugin, a, null_family_id, destroyed)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && destroyed == 2);
        rewriter.updt_params(params);
        ENSURE(bridge.export_expr(rewriter.rewrite(eq)) == p);
        ENSURE(a.check_invariant());
    }
    ENSURE(destroyed == 3);
}

class counted_array_plugin : public test_array_plugin {
    arena::rewrite_builder b;
    family_id m_family;
    unsigned& m_selects;
    unsigned& m_equalities;
public:
    counted_array_plugin(rewrite_arena& a, family_id family, unsigned& destroyed,
                         unsigned& selects, unsigned& equalities):
        test_array_plugin(a, family, destroyed), b(a), m_family(family), m_selects(selects), m_equalities(equalities) {}
    br_status reduce(arena::node_id n, arena::node_id& result) override {
        if (b.is(n, m_family, OP_SELECT)) ++m_selects;
        return test_array_plugin::reduce(n, result);
    }
    br_status reduce_eq(arena::node_id lhs, arena::node_id rhs, arena::node_id& result) override {
        ++m_equalities;
        return test_array_plugin::reduce_eq(lhs, rhs, result);
    }
};

// These test doubles exercise dispatch; only the generated built-in modules claim F* certification.
class test_certified_array_plugin : public arena::certified_rewriter_plugin {
    arena::rewrite_builder b;
    family_id m_family;
    unsigned& m_destroyed;
    unsigned& m_selects;
    unsigned& m_equalities;
    bool m_enabled = false;
public:
    test_certified_array_plugin(rewrite_arena& a, family_id family, unsigned& destroyed,
                               unsigned& selects, unsigned& equalities):
        b(a), m_family(family), m_destroyed(destroyed), m_selects(selects), m_equalities(equalities) {}
    ~test_certified_array_plugin() override { ++m_destroyed; }
    family_id get_family_id() const override { return m_family; }
    void updt_params(params_ref const& params) override {
        m_enabled = params.get_bool("test_certified_array", false);
    }
    br_status reduce(arena::node_id n, arena::node_id& result, symbol& rule) override {
        if (!b.is(n, m_family, OP_SELECT)) return BR_FAILED;
        ++m_selects;
        auto a = b.a.arg(n, 0);
        if (!m_enabled || !b.is(a, m_family, OP_STORE) || !b.equal(b.a.arg(n, 1), b.a.arg(a, 1))) {
            b.number(rational(123456), b.arith.mk_int());
            rule = symbol("test.discarded");
            return BR_FAILED;
        }
        result = b.a.arg(a, 2);
        rule = symbol("test.array.select_store");
        return BR_REWRITE_FULL;
    }
    br_status reduce_eq(arena::node_id lhs, arena::node_id rhs, arena::node_id& result, symbol& rule) override {
        ++m_equalities;
        if (!m_enabled || !b.is(lhs, m_family, OP_CONST_ARRAY) || !b.is(rhs, m_family, OP_CONST_ARRAY)) return BR_FAILED;
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
        rule = symbol("test.array.const_eq");
        return BR_REWRITE_FULL;
    }
};

static void certified_dispatch() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util arrays(m);
    sort_ref s(arrays.mk_array_sort(arith.mk_int(), m.mk_bool_sort()), m);
    expr_ref array(m.mk_const(symbol("cert_array"), s), m);
    expr_ref i(m.mk_const(symbol("cert_index"), arith.mk_int()), m);
    expr_ref p(m.mk_const(symbol("cert_value"), m.mk_bool_sort()), m);
    expr* args[] = {array, i, p};
    expr_ref store(arrays.mk_store(3, args), m);
    expr_ref source(arrays.mk_select(store, i), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    unsigned native_destroyed = 0, certified_destroyed = 0;
    unsigned native_selects = 0, native_equalities = 0, certified_selects = 0, certified_equalities = 0;
    {
        params_ref params;
        params.set_bool("test_certified_array", true);
        arena_rewriter rewriter(a, params);
        rewriter.register_plugin(alloc(counted_array_plugin, a, arrays.get_family_id(), native_destroyed,
                                      native_selects, native_equalities));
        auto id = bridge.import_expr(source);
        auto mark = a.mark();
        ENSURE(bridge.export_expr(rewriter.rewrite(id)) == source);
        ENSURE(native_selects == 1);
        rewriter.register_certified_plugin(alloc(test_certified_array_plugin, a, arrays.get_family_id(),
                                                certified_destroyed, certified_selects, certified_equalities));
        ENSURE(bridge.export_expr(rewriter.rewrite(id)) == p);
        ENSURE(certified_selects == 1 && native_selects == 1);
        ENSURE(a.explain(id)[0] == symbol("test.array.select_store"));
        a.rollback(mark);
        params.set_bool("test_certified_array", false);
        params.set_bool("test_array_rewriting", true);
        rewriter.updt_params(params);
        auto nodes = a.num_nodes();
        ENSURE(bridge.export_expr(rewriter.rewrite(id)) == p);
        ENSURE(certified_selects == 2 && native_selects == 2);
        ENSURE(a.num_nodes() == nodes);
        ENSURE(a.explain(id)[0] == symbol("select"));
        a.rollback(mark);
        params.set_bool("test_certified_array", true);
        rewriter.updt_params(params);
        expr_ref lhs(arrays.mk_const_array(s, m.mk_true()), m);
        expr_ref rhs(arrays.mk_const_array(s, p), m);
        expr_ref equality(m.mk_eq(lhs, rhs), m);
        auto eq = bridge.import_expr(equality);
        ENSURE(bridge.export_expr(rewriter.rewrite(eq)) == p);
        ENSURE(certified_equalities > 0 && native_equalities == 0);
        valid(m, m.mk_eq(equality, p));
        bool rejected = false;
        try { rewriter.register_certified_plugin(alloc(test_certified_array_plugin, a, arrays.get_family_id(),
                                                      certified_destroyed, certified_selects, certified_equalities)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && certified_destroyed == 1);
        rejected = false;
        try { rewriter.register_certified_plugin(alloc(test_certified_array_plugin, a, null_family_id,
                                                      certified_destroyed, certified_selects, certified_equalities)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && certified_destroyed == 2);
    }
    ENSURE(native_destroyed == 1 && certified_destroyed == 3);
}

static void verified_pilot() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    arith_util arith(m);
    bv_util bv(m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena::rewrite_builder builder(a);
    arena::certified_rewrite_builder checker(builder);
    using rule = arena::verified_rule;
    expr_ref p(m.mk_const(symbol("pilot_p"), m.mk_bool_sort()), m);
    expr_ref q(m.mk_const(symbol("pilot_q"), m.mk_bool_sort()), m);
    expr_ref x(m.mk_const(symbol("pilot_x"), arith.mk_int()), m);
    expr_ref y(m.mk_const(symbol("pilot_y"), arith.mk_int()), m);
    expr_ref r(m.mk_const(symbol("pilot_r"), arith.mk_real()), m);
    expr_ref bits(m.mk_const(symbol("pilot_bits"), bv.mk_sort(8)), m);
    expr_ref other_bits(m.mk_const(symbol("pilot_other_bits"), bv.mk_sort(8)), m);
    expr_ref zero(arith.mk_int(0), m), two(arith.mk_int(2), m), five(arith.mk_int(5), m);
    expr_ref real_zero(arith.mk_numeral(rational(0), false), m);
    expr_ref np(m.mk_not(p), m), not_not(m.mk_not(np), m);
    expr_ref add_zero(arith.mk_add(x, zero), m);
    expr_ref twice(arith.mk_mul(two, x), m), rounded(arith.mk_lt(twice, five), m);
    expr_ref rounded_result(arith.mk_le(x, two), m);
    expr_ref full_extract(bv.mk_extract(7, 0, bits), m);
    auto test = [&](expr* source, expr* target, rule expected) {
        expr_ref before(source, m), after(target, m);
        auto from = bridge.import_expr(before), to = bridge.import_expr(after);
        auto records = a.num_undo_records();
        ENSURE(checker.check(from, to) == expected);
        ENSURE(a.num_undo_records() == records);
    };
    test(not_not, p, rule::not_not);
    test(not_not, q, rule::none);
    test(not_not, x, rule::none);
    func_decl_ref fake_not(m.mk_func_decl(symbol("not"), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref fake_inner(m.mk_app(fake_not.get(), p.get()), m);
    expr_ref fake_outer(m.mk_app(fake_not.get(), fake_inner.get()), m);
    test(fake_outer, p, rule::none);
    test(add_zero, x, rule::add_zero);
    test(arith.mk_add(zero, x), x, rule::add_zero);
    test(arith.mk_add(r, real_zero), r, rule::add_zero);
    test(add_zero, y, rule::none);
    test(arith.mk_add(x, two), x, rule::none);
    test(add_zero, r, rule::none);
    test(rounded, rounded_result, rule::int_lt_round);
    expr_ref three(arith.mk_int(3), m), minus_one(arith.mk_int(-1), m), minus_three(arith.mk_int(-3), m);
    expr_ref minus_two(arith.mk_int(-2), m), minus_five(arith.mk_int(-5), m);
    expr_ref wrong_bound(arith.mk_le(x, three), m);
    test(rounded, wrong_bound, rule::none);
    test(rounded, arith.mk_lt(x, two), rule::none);
    test(rounded, arith.mk_le(y, two), rule::none);
    expr_ref zero_bound(arith.mk_lt(twice, zero), m);
    expr_ref zero_bound_result(arith.mk_le(x, minus_one), m);
    test(zero_bound, zero_bound_result, rule::int_lt_round);
    expr_ref negative_bound(arith.mk_lt(twice, minus_five), m);
    expr_ref negative_result(arith.mk_le(x, minus_three), m);
    test(negative_bound, negative_result, rule::int_lt_round);
    expr_ref negative_twice(arith.mk_mul(minus_two, x), m);
    test(arith.mk_lt(negative_twice, five), rounded_result, rule::none);
    expr_ref zero_times(arith.mk_mul(zero, x), m);
    test(arith.mk_lt(zero_times, five), rounded_result, rule::none);
    expr_ref maximum(arith.mk_numeral(rational(INT32_MAX), true), m);
    expr_ref minimum(arith.mk_numeral(rational(INT32_MIN), true), m);
    expr_ref maximum_times(arith.mk_mul(maximum, x), m);
    expr_ref maximum_bound(arith.mk_lt(maximum_times, maximum), m);
    expr_ref maximum_result(arith.mk_le(x, zero), m);
    test(maximum_bound, maximum_result, rule::int_lt_round);
    test(rounded, arith.mk_le(x, maximum), rule::none);
    test(rounded, arith.mk_le(x, minimum), rule::none);
    expr_ref near_minimum(arith.mk_numeral(rational(INT32_MIN) + rational(2), true), m);
    test(rounded, arith.mk_le(x, near_minimum), rule::none);
    expr_ref huge(arith.mk_numeral(rational::power_of_two(80), true), m);
    expr_ref huge_times(arith.mk_mul(huge, x), m);
    test(arith.mk_lt(huge_times, five), rounded_result, rule::none);
    test(arith.mk_lt(twice, huge), rounded_result, rule::none);
    expr_ref real_twice(arith.mk_mul(two, r), m);
    expr_ref real_bound(arith.mk_lt(real_twice, five), m);
    expr_ref real_result(arith.mk_le(r, two), m);
    test(real_bound, real_result, rule::none);
    test(full_extract, bits, rule::extract_full);
    test(full_extract, other_bits, rule::none);
    test(bv.mk_extract(6, 0, bits), bits, rule::none);
    test(bv.mk_extract(7, 1, bits), bits, rule::none);
    test(full_extract, bv.mk_numeral(rational(0), 7), rule::none);
    for (unsigned width : {1u, 65u, 256u}) {
        expr_ref wide(m.mk_const(symbol("pilot_wide"), bv.mk_sort(width)), m);
        test(bv.mk_extract(width - 1, 0, wide), wide, rule::extract_full);
    }
    params_ref params;
    arena::certified_basic_rewriter basic(builder, params);
    arena::certified_arith_rewriter arithmetic(builder, params);
    arena::certified_bv_rewriter bitvectors(builder, params);
    auto reduce = [&](arena::certified_rewriter_plugin& plugin, expr* source, expr* target, rule expected) {
        expr_ref before(source, m), after(target, m);
        auto mark = a.mark();
        auto id = bridge.import_expr(before);
        auto nodes = a.num_nodes();
        arena::node_id result;
        symbol label;
        auto status = plugin.reduce(id, result, label);
        if (expected == rule::none) {
            ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
        }
        else {
            ENSURE(status != BR_FAILED);
            ENSURE(bridge.export_expr(result) == after);
            ENSURE(checker.check(id, result) == expected);
            ENSURE(label == to_app(before)->get_decl()->get_name());
        }
        a.rollback(mark);
    };
    reduce(basic, not_not, p, rule::not_not);
    reduce(arithmetic, add_zero, x, rule::add_zero);
    reduce(arithmetic, rounded, rounded_result, rule::int_lt_round);
    reduce(arithmetic, negative_bound, negative_result, rule::int_lt_round);
    reduce(arithmetic, zero_bound, zero_bound_result, rule::int_lt_round);
    reduce(arithmetic, maximum_bound, maximum_result, rule::int_lt_round);
    reduce(arithmetic, real_bound, nullptr, rule::none);
    reduce(basic, rounded, nullptr, rule::none);
    reduce(bitvectors, full_extract, bits, rule::extract_full);
    reduce(bitvectors, not_not, nullptr, rule::none);
    auto driver = [&](expr* source, expr* target) {
        check(m, source, target, params);
        rewrite_arena local(m);
        rewrite_arena_bridge local_bridge(local);
        arena_rewriter rewriter(local, params);
        expr_ref before(source, m), after(target, m);
        auto id = local_bridge.import_expr(before);
        ENSURE(local_bridge.export_expr(rewriter.rewrite(id)) == after);
        auto reasons = local.explain(id);
        ENSURE(reasons.size() == 1 && reasons[0] == to_app(before)->get_decl()->get_name());
        proof_ref proof = local.extract_proof(id);
        ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
        ENSURE(m.get_rewrite_rule(proof) == reasons[0]);
    };
    driver(not_not, p);
    driver(add_zero, x);
    driver(arith.mk_add(r, real_zero), r);
    driver(rounded, rounded_result);
    driver(negative_bound, negative_result);
    driver(full_extract, bits);
    check(m, arith.mk_add(x, y), nullptr, params);
    auto variable = a.mk_var(0, m.mk_bool_sort());
    auto negated = builder.mk_basic(OP_NOT, {variable});
    auto double_negated = builder.mk_basic(OP_NOT, {negated});
    ENSURE(checker.check(double_negated, variable) == rule::not_not);
    auto mark = a.mark();
    auto temporary = a.mk_var(211, m.mk_bool_sort());
    auto temporary_not = builder.mk_basic(OP_NOT, {temporary});
    auto temporary_not_not = builder.mk_basic(OP_NOT, {temporary_not});
    ENSURE(checker.check(temporary_not_not, temporary) == rule::not_not);
    a.rollback(mark);
    auto reused = a.mk_var(211, arith.mk_int());
    ENSURE(reused.index == temporary.index);
    auto reused_sum = builder.mk_arith(OP_ADD, {reused, bridge.import_expr(zero)});
    ENSURE(checker.check(reused_sum, reused) == rule::add_zero);
    ENSURE(checker.check(reused_sum, bridge.import_expr(p)) == rule::none);
    a.rollback(mark);
}

static void deferred_proofs() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m), np(m.mk_not(p), m);
    expr_ref source(m.mk_not(np), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena_rewriter rewriter(a);
    auto id = bridge.import_expr(source);
    auto asts = m.get_num_asts();
    ENSURE(bridge.export_expr(rewriter.rewrite(id)) == p);
    ENSURE(m.get_num_asts() == asts);
    auto reasons = a.explain(id);
    ENSURE(reasons.size() == 1 && reasons[0] == to_app(source)->get_decl()->get_name());
    proof_ref proof = a.extract_proof(id);
    ENSURE(m.get_num_asts() > asts);
    ENSURE(m.get_rewrite_rule(proof) == reasons[0]);
    ENSURE(m.get_fact(proof) == m.mk_eq(source, p));
    std::ostringstream serialized;
    serialized << mk_ismt2_pp(proof, m);
    ENSURE(serialized.str().find("(_ rewrite not)") != std::string::npos);
}

static void certified_bv_groups() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    arena::rewrite_builder b(a);
    params_ref params;
    params.set_bool("split_concat_eq", true);
    params.set_bool("bv_extract_prop", true);
    params.set_bool("bv_not_simpl", true);
    arena::certified_bv_rewriter certified(b, params);
    auto bv = [&](decl_kind op, vector<arena::node_id> const& args) { return b.mk_bv(op, args); };
    auto param = [&](decl_kind op, unsigned count, arena::node_id n) {
        parameter p(count);
        return b.mk_bv(op, {n}, 1, &p);
    };
    auto extract = [&](unsigned high, unsigned low, arena::node_id n) {
        parameter ps[] = {parameter(high), parameter(low)};
        return b.mk_bv(OP_EXTRACT, {n}, 2, ps);
    };
    unsigned successful = 0;
    unsigned missing = 0;
    ptr_vector<expr> const* finite = nullptr;
    ptr_vector<expr> const* boundaries = nullptr;
    auto validate = [&](expr* fact) {
        if (!boundaries) { valid(m, fact, finite); return; }
        unsigned w = b.bv.get_bv_size((*boundaries)[0]);
        rational values[] = {rational(0), rational(1), rational::power_of_two(w - 1) - rational(1),
                             rational::power_of_two(w - 1), rational::power_of_two(w) - rational(1)};
        for (auto x : values) for (auto y : values) {
            expr_safe_replace substitute(m);
            expr_ref vx(b.bv.mk_numeral(x, w), m), vy(b.bv.mk_numeral(y, w), m);
            substitute.insert((*boundaries)[0], vx);
            substitute.insert((*boundaries)[1], vy);
            expr_ref concrete(m);
            substitute(fact, concrete);
            valid(m, concrete);
        }
    };
    auto run = [&](arena::node_id source, bool succeeds = true, bool equality = false) {
        auto mark = a.mark();
        expr_ref before = bridge.export_expr(source);
        arena::node_id result;
        auto label = a.get_decl(source)->get_name();
        auto nodes = a.num_nodes();
        auto status = equality ? certified.reduce_eq(a.arg(source, 0), a.arg(source, 1), result, label)
                               : certified.reduce(source, result, label);
        if (!succeeds) {
            ENSURE(status == BR_FAILED && a.num_nodes() == nodes);
        }
        else if (status == BR_FAILED) {
            std::cerr << "Uncertified BV application " << successful + missing + 1 << ": " << mk_pp(before, m) << "\n";
            ENSURE(a.num_nodes() == nodes);
            ++missing;
        }
        else {
            ENSURE(status != BR_FAILED);
            ENSURE(label == a.get_decl(source)->get_name());
            expr_ref after = bridge.export_expr(result);
            expr_ref fact(m.mk_eq(before, after), m);
            validate(fact);
            a.replace(source, result, label);
            proof_ref proof = a.extract_proof(source);
            proof_checker checker(m);
            expr_ref_vector conditions(m);
            ENSURE(checker.check(proof, conditions));
            for (expr* condition : conditions) validate(condition);
            ENSURE(a.check_invariant());
            ++successful;
        }
        a.rollback(mark);
        ENSURE(bridge.export_expr(source) == before);
    };
    for (unsigned w : {1u, 4u, 65u, 256u}) {
        expr_ref ex(m.mk_const(symbol("certified_x"), b.bv.mk_sort(w)), m);
        expr_ref ey(m.mk_const(symbol("certified_y"), b.bv.mk_sort(w)), m);
        ptr_vector<expr> variables;
        variables.push_back(ex);
        variables.push_back(ey);
        auto x = bridge.import_expr(ex), y = bridge.import_expr(ey);
        auto zero = b.bv_number(rational(0), w), one = b.bv_number(rational(1), w);
        auto all = b.bv_number(rational(-1), w);
        auto nx = bv(OP_BNOT, {x}), neg = bv(OP_BNEG, {x});
        run(bv(OP_BNOT, {nx}));
        run(bv(OP_BNEG, {neg}));
        run(param(OP_ZERO_EXT, 0, x));
        run(param(OP_SIGN_EXT, 0, x));
        run(bv(OP_BADD, {x, zero}));
        run(bv(OP_BADD, {zero, x}));
        run(bv(OP_BMUL, {x, one}));
        run(bv(OP_BMUL, {one, x}));
        run(bv(OP_BMUL, {x, zero}));
        run(bv(OP_BSUB, {x, x}));
        run(bv(OP_BSUB, {x, y}));
        for (auto op : {OP_BAND, OP_BOR, OP_BXOR}) {
            run(bv(op, {x, x}));
            run(bv(op, {x, nx}));
        }
        for (auto op : {OP_BNAND, OP_BNOR, OP_BXNOR}) run(bv(op, {x, y}));
        run(bv(OP_BAND, {x, all}));
        run(bv(OP_BOR, {x, zero}));
        run(bv(OP_BXOR, {x, all}));
        run(bv(OP_BNOT, {zero}));
        run(bv(OP_BNOT, {all}));
        for (auto op : {OP_BSHL, OP_BLSHR, OP_BASHR}) {
            run(bv(op, {x, zero}));
            run(bv(op, {zero, y}));
        }
        run(param(OP_ROTATE_LEFT, w, x));
        run(param(OP_ROTATE_RIGHT, 2 * w, x));
        run(bv(OP_EXT_ROTATE_LEFT, {x, b.bv_number(rational(w), w)}));
        run(bv(OP_EXT_ROTATE_RIGHT, {x, b.bv_number(rational(2 * w), w)}));
        run(param(OP_REPEAT, 1, x));
        run(param(OP_REPEAT, 3, x));
        for (auto op : {OP_ULT, OP_ULEQ, OP_UGT, OP_UGEQ, OP_SLT, OP_SLEQ, OP_SGT, OP_SGEQ}) run(bv(op, {x, x}));
        run(bv(OP_ULT, {x, y}));
        run(bv(OP_SGT, {x, y}));
        run(bv(OP_ULEQ, {zero, x}));
        run(bv(OP_ULT, {x, zero}));
        run(bv(OP_ULEQ, {x, zero}));
        if (w <= 4) finite = &variables;
        else boundaries = &variables;
        for (auto op : {OP_BUDIV, OP_BUREM, OP_BSDIV, OP_BSREM, OP_BSMOD}) {
            run(bv(op, {x, one}));
            run(bv(op, {x, zero}));
            run(bv(op, {x, y}));
        }
        run(bv(OP_BSDIV, {x, all}));
        run(bv(OP_BSREM, {x, all}));
        run(bv(OP_BSMOD, {x, all}));
        run(bv(OP_BNEG_OVFL, {x}));
        for (auto op : {OP_BSDIV_OVFL, OP_BUADD_OVFL, OP_BUSUB_OVFL, OP_BSADD_OVFL, OP_BSSUB_OVFL}) run(bv(op, {x, y}));
        for (auto op : {OP_BUMUL_NO_OVFL, OP_BUMUL_OVFL, OP_BSMUL_NO_OVFL, OP_BSMUL_NO_UDFL, OP_BSMUL_OVFL}) run(bv(op, {x, y}));
        finite = boundaries = nullptr;
        auto sum = bv(OP_BADD, {x, y});
        run(bv(OP_BADD, {sum, x}));
        run(bv(OP_BNEG, {sum}));
        auto product = bv(OP_BMUL, {x, y});
        run(bv(OP_BMUL, {product, x}));
        auto conjunction = bv(OP_BAND, {x, y});
        run(bv(OP_BAND, {conjunction, x}));
        auto joined = bv(OP_CONCAT, {x, y});
        run(bv(OP_CONCAT, {joined, x}));
        run(bv(OP_BNOT, {joined}));
        run(param(OP_ZERO_EXT, 3, x));
        run(param(OP_SIGN_EXT, 3, x));
        auto extended = param(OP_ZERO_EXT, 2, x);
        run(param(OP_ZERO_EXT, 3, extended));
        run(param(OP_SIGN_EXT, 3, extended));
        run(extract(w - 1, 0, extended));
        run(extract(w + 1, 0, extended));
        run(extract(w + 1, w, extended));
        auto sign_extended = param(OP_SIGN_EXT, 2, x);
        run(param(OP_SIGN_EXT, 3, sign_extended));
        run(extract(w + 1, 0, sign_extended));
        run(extract(w + 1, w, sign_extended));
        run(extract(w - 1, 0, joined));
        run(extract(2 * w - 1, w, joined));
        auto high = extract(2 * w - 1, w, joined), low = extract(w - 1, 0, joined);
        run(bv(OP_CONCAT, {high, low}));
        auto nested = extract(w - 1, 0, joined);
        run(extract(w - 1, 0, nested));
        auto unsigned_int = bv(OP_UBV2INT, {x}), signed_int = bv(OP_SBV2INT, {x});
        if (w <= 4) finite = &variables;
        else boundaries = &variables;
        run(param(OP_INT2BV, w, unsigned_int));
        run(param(OP_INT2BV, w + 2, unsigned_int));
        run(param(OP_INT2BV, w, signed_int));
        run(param(OP_INT2BV, w + 2, signed_int));
        run(bv(OP_SBV2INT, {x}));
        run(bv(OP_UBV2INT, {joined}));
        auto integer_sum = b.mk_arith(OP_ADD, {unsigned_int, signed_int});
        auto integer_product = b.mk_arith(OP_MUL, {unsigned_int, signed_int});
        auto integer_difference = b.mk_arith(OP_SUB, {unsigned_int, signed_int});
        auto integer_negative = b.mk_arith(OP_UMINUS, {unsigned_int});
        run(param(OP_INT2BV, w, integer_sum));
        run(param(OP_INT2BV, w, integer_product));
        run(param(OP_INT2BV, w, integer_difference));
        run(param(OP_INT2BV, w, integer_negative));
        auto large_integer = b.number(rational::power_of_two(100) + rational(1), b.arith.mk_int());
        auto large_sum = b.mk_arith(OP_ADD, {large_integer, unsigned_int});
        run(param(OP_INT2BV, w, large_sum));
        finite = boundaries = nullptr;
        run(bv(OP_BCOMP, {x, y}));
        run(bv(OP_BREDOR, {x}));
        run(bv(OP_BREDAND, {x}));
        run(b.mk_basic(OP_EQ, {neg, bv(OP_BNEG, {y})}), true, true);
        run(b.mk_basic(OP_EQ, {joined, bv(OP_CONCAT, {y, x})}), true, true);
        run(param(OP_BIT2BOOL, 0, nx));
        run(param(OP_BIT2BOOL, 0, low));
        run(param(OP_BIT2BOOL, 0, joined));
        run(param(OP_BIT2BOOL, 0, conjunction));
        if (w == 1) run(b.mk_basic(OP_EQ, {x, one}), true, true);
        if (w > 1) {
            auto amount = b.bv_number(rational(1), w);
            run(bv(OP_BSHL, {x, amount}));
            run(bv(OP_BLSHR, {x, amount}));
            auto large = b.bv_number(rational(w), w);
            run(bv(OP_BSHL, {x, large}));
            run(bv(OP_BLSHR, {x, large}));
            run(bv(OP_BASHR, {x, large}));
            run(param(OP_ROTATE_LEFT, 1, x));
            run(param(OP_ROTATE_RIGHT, 1, x));
            run(bv(OP_EXT_ROTATE_LEFT, {x, amount}));
            run(bv(OP_EXT_ROTATE_RIGHT, {x, amount}));
            auto two = b.bv_number(rational(2), w);
            run(bv(OP_BUDIV, {x, two}));
            run(bv(OP_BUREM, {x, two}));
            run(extract(w, w - 1, joined));
            run(extract(w - 2, 0, nested));
            run(extract(w - 2, 0, conjunction));
            if (w <= 4) finite = &variables;
            else boundaries = &variables;
            for (auto operand : {sum, product, neg}) run(extract(w - 2, 0, operand));
            run(param(OP_INT2BV, w - 1, unsigned_int));
            finite = boundaries = nullptr;
            run(bv(OP_BASHR, {x, amount}), false);
        }
        run(bv(OP_BADD, {x, y}), false);
        run(bv(OP_ULEQ, {x, y}), false);
    }
    expr_ref ep(m.mk_const(symbol("certified_p"), m.mk_bool_sort()), m);
    expr_ref eq(m.mk_const(symbol("certified_q"), m.mk_bool_sort()), m);
    expr_ref er(m.mk_const(symbol("certified_r"), m.mk_bool_sort()), m);
    auto p = bridge.import_expr(ep), q = bridge.import_expr(eq), r = bridge.import_expr(er);
    auto encoded = bv(OP_MKBV, {p, q, r});
    run(encoded);
    run(param(OP_BIT2BOOL, 1, encoded));
    auto encoded_many = bv(OP_MKBV, {p, q, r, p});
    run(encoded_many);
    run(param(OP_BIT2BOOL, 3, encoded_many));
    run(bv(OP_CARRY, {p, q, r}));
    run(bv(OP_XOR3, {p, q, r}));
    expr_ref ex(m.mk_const(symbol("certified_control_x"), b.bv.mk_sort(4)), m);
    expr_ref ey(m.mk_const(symbol("certified_control_y"), b.bv.mk_sort(4)), m);
    auto x = bridge.import_expr(ex), y = bridge.import_expr(ey);
    auto choice = b.mk_basic(OP_ITE, {p, x, y});
    run(extract(2, 0, choice));
    run(param(OP_BIT2BOOL, 1, choice));
    auto conjunction = bv(OP_BAND, {x, y});
    auto nested = bv(OP_BAND, {conjunction, x});
    auto joined = bv(OP_CONCAT, {x, y});
    auto bit = extract(0, 0, y);
    auto mixed = bv(OP_CONCAT, {x, bit});
    auto mixed_many = bv(OP_CONCAT, {mixed, y, bit, x});
    run(mixed_many);
    run(param(OP_BIT2BOOL, 7, mixed_many));
    run(param(OP_BIT2BOOL, 0, bv(OP_BXOR, {x, y, x, y})));
    run(param(OP_REPEAT, 5, x));
    params_ref disabled;
    disabled.set_bool("flat", false);
    disabled.set_bool("elim_sign_ext", false);
    disabled.set_bool("bit2bool", false);
    certified.updt_params(disabled);
    run(nested, false);
    run(extract(2, 0, conjunction), false);
    run(param(OP_SIGN_EXT, 2, x), false);
    run(bv(OP_BNOT, {joined}), false);
    run(b.mk_basic(OP_EQ, {joined, bv(OP_CONCAT, {y, x})}), false, true);
    auto single = extract(0, 0, x), one = b.bv_number(rational(1), 1);
    run(b.mk_basic(OP_EQ, {single, one}), false, true);
    certified.updt_params(params);
    run(nested);
    run(extract(2, 0, conjunction));
    run(param(OP_SIGN_EXT, 2, x));
    run(bv(OP_BNOT, {joined}));
    run(b.mk_basic(OP_EQ, {single, one}), true, true);
    params_ref div0;
    div0.set_bool("hi_div0", false);
    certified.updt_params(div0);
    for (auto op : {OP_BUDIV, OP_BUREM, OP_BSDIV, OP_BSREM, OP_BSMOD}) {
        for (auto rhs : {y, b.bv_number(rational(0), 4)}) {
            auto source = bv(op, {x, rhs});
            auto mark = a.mark();
            arena::node_id result;
            symbol label;
            ENSURE(certified.reduce(source, result, label) != BR_FAILED);
            expr_ref before = bridge.export_expr(source), after = bridge.export_expr(result);
            expr_ref fact(m.mk_eq(before, after), m);
            th_rewriter reference(m, div0);
            reference(fact);
            ENSURE(m.is_true(fact));
            a.rollback(mark);
        }
    }
    std::cout << "certified BV applications checked: " << successful << "\n";
    if (missing) std::cerr << "Missing certified BV applications: " << missing << "\n";
    ENSURE(missing == 0);
}

void tst_arena_rewriter() {
    boolean_rules();
    arithmetic_rules();
    bv_constants();
    bv_symbolic();
    driver_state();
    depth_ordering();
    depth_growing_replacement();
    plugin_registration();
    certified_dispatch();
    verified_pilot();
    deferred_proofs();
    certified_bv_groups();
}

void tst_arena_proofs() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    arith_util arith(m);
    bv_util bv(m);
    expr_ref x(m.mk_const(symbol("x"), arith.mk_int()), m), y(m.mk_const(symbol("y"), arith.mk_int()), m);
    expr_ref r(m.mk_const(symbol("r"), arith.mk_real()), m);
    expr_ref b(m.mk_const(symbol("b"), bv.mk_sort(8)), m), c(m.mk_const(symbol("c"), bv.mk_sort(8)), m);
    expr_ref s(m.mk_const(symbol("s"), bv.mk_sort(3)), m), t(m.mk_const(symbol("t"), bv.mk_sort(3)), m);
    ptr_vector<expr> variables;
    for (expr* variable : {x.get(), y.get(), r.get(), b.get(), c.get(), s.get(), t.get()}) variables.push_back(variable);
    ptr_vector<expr> finite;
    finite.push_back(s);
    finite.push_back(t);
    params_ref printing;
    printing.set_bool("flat_assoc", false);
    printing.set_uint("max_depth", std::numeric_limits<unsigned>::max());
    printing.set_uint("max_num_lines", std::numeric_limits<unsigned>::max());
    std::filesystem::path directory("arena_proofs");
    std::filesystem::create_directories(directory);
    auto open = [&](std::string const& name) {
        std::ofstream stream;
        stream.exceptions(std::ios::failbit | std::ios::badbit);
        stream.open(directory / name);
        return stream;
    };
    auto manifest = open("manifest.tsv");
    manifest << "example\tcategory\tinput\tproof\tequivalence\trewrite_steps\tproof_side_conditions\tvalidation\n";
    auto header = [&](std::ostream& out, char const* name) {
        out << "; Native arena rewriter example: " << name << "\n(set-logic ALL)\n";
        for (auto variable : variables)
            out << mk_ismt2_pp(to_app(variable)->get_decl(), m, printing) << "\n";
    };
    unsigned count = 0;
    auto example = [&](char const* name, char const* category, expr* source,
                       params_ref const& params = params_ref(), ptr_vector<expr> const* domain = nullptr) {
        expr_ref before(source, m);
        rewrite_arena a(m);
        rewrite_arena_bridge bridge(a);
        arena_rewriter rewriter(a, params);
        auto id = bridge.import_expr(before);
        expr_ref after = bridge.export_expr(rewriter.rewrite(id));
        ENSURE(before != after);
        proof_ref proof = a.extract_proof(id);
        expr_ref equality(m.mk_eq(before, after), m);
        ENSURE(m.get_fact(proof) == equality);
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(proof, conditions));
        valid(m, equality, domain);
        for (expr* condition : conditions) valid(m, condition, domain);
        ENSURE(a.check_invariant());
        std::string stem = (count + 1 < 10 ? "0" : "") + std::to_string(count + 1) + "_" + name;
        auto input = open(stem + ".input.smt2");
        header(input, name);
        input << "(assert " << mk_ismt2_pp(before, m, printing) << ")\n(check-sat)\n";
        auto output = open(stem + ".proof");
        output << "; Z3 native proof AST, extracted from this example's arena node.\n"
               << "; Variable declarations are in the corresponding .input.smt2.\n"
               << "; Proof checker: PASS; discharged rewrite side conditions: " << conditions.size() << "\n"
               << mk_ismt2_pp(proof, m, printing) << "\n";
        auto equivalence = open(stem + ".equivalence.smt2");
        header(equivalence, name);
        equivalence << "; Negation of the proof's equality; expected result: unsat.\n"
                    << "(assert (not " << mk_ismt2_pp(equality, m, printing) << "))\n(check-sat)\n";
        manifest << stem << '\t' << category << '\t' << stem << ".input.smt2\t" << stem << ".proof\t"
                 << stem << ".equivalence.smt2\t" << rewriter.num_steps() << '\t' << conditions.size() << '\t'
                 << (domain ? "proof-checker+exhaustive-finite-domain" : "proof-checker+rewriter/SMT") << '\n';
        ++count;
    };

    expr_ref zero(arith.mk_int(0), m), one(arith.mk_int(1), m), two(arith.mk_int(2), m);
    expr_ref three(arith.mk_int(3), m), five(arith.mk_int(5), m), minus_three(arith.mk_int(-3), m);
    expr_ref minus_seven(arith.mk_int(-7), m), minus_two(arith.mk_int(-2), m), minus_four(arith.mk_int(-4), m);
    expr_ref sum(arith.mk_add(x, y), m), negx(arith.mk_uminus(x), m), canceled(arith.mk_add(sum, negx), m);
    example("linear_cancellation", "arithmetic", m.mk_eq(canceled, y));
    expr_ref twice(arith.mk_mul(two, x), m);
    example("integer_bound_rounding", "arithmetic", arith.mk_lt(twice, five));
    expr_ref quotient(arith.mk_idiv(minus_seven, three), m);
    example("negative_integer_division", "arithmetic", m.mk_eq(quotient, minus_three));
    expr_ref remainder(arith.mk_rem(minus_seven, minus_three), m);
    example("negative_divisor_remainder", "arithmetic", m.mk_eq(remainder, minus_two));
    expr_ref fraction(arith.mk_numeral(rational(-7, 2), false), m), floor_value(arith.mk_to_int(fraction), m);
    example("real_to_integer_floor", "arithmetic", m.mk_eq(floor_value, minus_four));
    expr_ref shifted(arith.mk_add(x, one), m), square(arith.mk_mul(shifted, shifted), m);
    expr_ref xx(arith.mk_mul(x, x), m), polynomial_part(arith.mk_add(xx, twice), m);
    expr_ref polynomial(arith.mk_add(polynomial_part, one), m);
    params_ref som;
    som.set_bool("som", true);
    example("polynomial_distribution", "arithmetic", m.mk_eq(square, polynomial), som);
    example("impossible_integer_equality", "arithmetic", m.mk_eq(twice, five));
    expr_ref six_real(arith.mk_numeral(rational(6), false), m), three_real(arith.mk_numeral(rational(3), false), m);
    expr_ref four_real(arith.mk_numeral(rational(4), false), m), six_r(arith.mk_mul(six_real, r), m);
    expr_ref divided(arith.mk_div(six_r, three_real), m);
    example("rational_coefficient_normalization", "arithmetic", arith.mk_gt(divided, four_real));

    expr_ref bv250(bv.mk_numeral(rational(250), 8), m), bv10(bv.mk_numeral(rational(10), 8), m);
    expr_ref bv4(bv.mk_numeral(rational(4), 8), m), wrapped(bv.mk_bv_add(bv250, bv10), m);
    example("modular_wraparound", "bit-vector", m.mk_eq(wrapped, bv4));
    expr_ref bv_minus_seven(bv.mk_numeral(rational(-7), 8), m), bv_three(bv.mk_numeral(rational(3), 8), m);
    expr_ref bv_minus_two(bv.mk_numeral(rational(-2), 8), m), bv_two(bv.mk_numeral(rational(2), 8), m);
    expr_ref signed_division(bv.mk_bv_sdiv(bv_minus_seven, bv_three), m);
    example("signed_bv_division", "bit-vector", m.mk_eq(signed_division, bv_minus_two));
    expr_ref signed_mod(m.mk_app(bv.get_family_id(), OP_BSMOD, bv_minus_seven, bv_three), m);
    example("signed_bv_modulus", "bit-vector", m.mk_eq(signed_mod, bv_two));
    expr_ref not_b(bv.mk_bv_not(b), m), contradiction(bv.mk_bv_and(b, not_b), m), bv_zero(bv.mk_numeral(rational(0), 8), m);
    example("bitwise_complement", "bit-vector", m.mk_eq(contradiction, bv_zero));
    expr_ref high(bv.mk_extract(7, 4, b), m), low(bv.mk_extract(3, 0, b), m), reassembled(bv.mk_concat(high, low), m);
    example("concat_extract_reassembly", "bit-vector", m.mk_eq(reassembled, b));
    expr_ref joined(bv.mk_concat(b, c), m), slice(bv.mk_extract(11, 4, joined), m);
    expr_ref low_b(bv.mk_extract(3, 0, b), m), high_c(bv.mk_extract(7, 4, c), m);
    expr_ref expected_slice(bv.mk_concat(low_b, high_c), m);
    example("extract_across_concat", "bit-vector", m.mk_eq(slice, expected_slice));
    expr_ref extended(bv.mk_sign_extend(3, s), m), sign(bv.mk_extract(2, 2, s), m);
    parameter repeat_count(3);
    expr* repeat_args[] = {sign};
    expr_ref fill(m.mk_app(bv.get_family_id(), OP_REPEAT, 1, &repeat_count, 1, repeat_args), m);
    expr_ref expected_extension(bv.mk_concat(fill, s), m);
    example("sign_extension", "bit-vector", m.mk_eq(extended, expected_extension));
    example("signed_multiplication_overflow", "bit-vector", bv.mk_bvsmul_no_ovfl(s, t));

    expr_ref si(bv.mk_ubv2int(s), m), ti(bv.mk_ubv2int(t), m), integer_sum(arith.mk_add(si, ti), m);
    expr_ref converted_sum(bv.mk_int2bv(3, integer_sum), m), bv_sum(bv.mk_bv_add(s, t), m);
    example("integer_bv_addition", "mixed", m.mk_eq(converted_sum, bv_sum), params_ref(), &finite);
    expr_ref minus_one_bv(bv.mk_numeral(rational(7), 3), m), signed_integer(bv.mk_sbv2int(minus_one_bv), m);
    expr_ref minus_one(arith.mk_int(-1), m);
    example("signed_bv_to_integer", "mixed", m.mk_eq(signed_integer, minus_one));
    expr_ref unsigned_b(bv.mk_ubv2int(b), m), roundtrip(bv.mk_int2bv(8, unsigned_b), m);
    example("integer_bv_roundtrip", "mixed", m.mk_eq(roundtrip, b));
    expr_ref st(bv.mk_concat(s, t), m), st_integer(bv.mk_ubv2int(st), m), eight(arith.mk_int(8), m);
    expr_ref scaled(arith.mk_mul(eight, si), m), expected_integer(arith.mk_add(scaled, ti), m);
    example("concat_to_integer", "mixed", m.mk_eq(st_integer, expected_integer), params_ref(), &finite);
    ENSURE(count == 20);
    std::cout << "Saved and checked " << count << " native arena proofs in " << directory.string() << "\n";
}
