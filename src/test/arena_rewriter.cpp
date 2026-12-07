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
#include "ast/seq_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/ast_smt2_pp.h"
#include "ast/proofs/proof_checker.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/rewriter/var_subst.h"
#include "ast/expr_substitution.h"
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
    expr_free_vars free_vars;
    free_vars(simplified);
    if (!free_vars.empty()) {
        ptr_vector<sort> sorts;
        svector<symbol> names;
        for (unsigned i = free_vars.size(); i-- > 0;) {
            sorts.push_back(free_vars[i] ? free_vars[i] : m.mk_bool_sort());
            names.push_back(symbol(i));
        }
        simplified = m.mk_forall(sorts.size(), sorts.data(), names.data(), simplified);
    }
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
    params_ref cached(params);
    cached.set_bool("cache_all", true);
    arena_rewriter rewriter(a, cached);
    auto id = bridge.import_expr(before);
    auto mark = a.mark();
    auto nodes = a.num_nodes();
    auto records = a.num_undo_records();
    auto proof_records = a.num_proof_records();
    expr_ref after(m), again(m);
    proof_ref proof(m);
    rewriter(before, after, proof);
    if (expected && after != expected) {
        std::cerr << "native arena result: " << mk_pp(before, m) << " -> " << mk_pp(after, m)
                  << ", expected " << mk_pp(expected, m) << "\n";
        ENSURE(after == expected);
    }
    expr_ref equality(m.mk_eq(before, after), m);
    valid(m, equality, finite);
    ENSURE(a.check_invariant());
    ENSURE(a.num_nodes() == nodes && a.num_undo_records() == records);
    ENSURE(a.num_proof_records() == proof_records);
    rewriter(before, again);
    ENSURE(again == after && rewriter.get_num_steps() == 0);
    if (m.proofs_enabled()) {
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
    rewriter.reset();
    rewriter(before, again);
    ENSURE(again == after && rewriter.get_num_steps() > 0);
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
    params_ref params;
    params.set_bool("cache_all", true);
    arena_rewriter rewriter(a, params);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    func_decl_ref f(m.mk_func_decl(symbol("f"), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref deep(p, m);
    for (unsigned i = 0; i < 4096; ++i) deep = m.mk_app(f.get(), deep.get());
    bridge.import_expr(deep);
    auto nodes = a.num_nodes();
    expr_ref result(m);
    proof_ref proof(m);
    rewriter(deep, result, proof);
    ENSURE(result == deep);
    ENSURE(a.num_nodes() == nodes);
    ENSURE(rewriter.get_num_steps() > 0);
    rewriter(deep, result);
    ENSURE(rewriter.get_num_steps() == 0);
    rewriter.updt_params(params_ref());
    rewriter(deep, result);
    ENSURE(result == deep && rewriter.get_num_steps() > 0);
    expr_ref source(m.mk_and(p, m.mk_true()), m);
    auto parent = bridge.import_expr(source);
    auto mark = a.mark();
    auto records = a.num_undo_records();
    auto proof_records = a.num_proof_records();
    params.set_uint("max_steps", 1);
    rewriter.updt_params(params);
    bool rejected = false;
    try { rewriter(source, result, proof); }
    catch (rewriter_exception const&) { rejected = true; }
    ENSURE(rejected);
    ENSURE(result == source && !proof);
    ENSURE(a.num_undo_records() == records);
    ENSURE(a.num_proof_records() == proof_records);
    ENSURE(bridge.export_expr(parent) == source);
    ENSURE(a.check_invariant());
    params.set_uint("max_steps", std::numeric_limits<unsigned>::max());
    rewriter.updt_params(params);
    {
        scoped_rlimit limit(m.limit(), 2);
        rewriter(source, result, proof);
    }
    ENSURE(result == source && !proof);
    ENSURE(a.num_undo_records() == records);
    ENSURE(a.num_proof_records() == proof_records);
    ENSURE(bridge.export_expr(parent) == source);
    rewriter(source, result);
    ENSURE(result == p);
    a.rollback(mark);
    ENSURE(bridge.export_expr(parent) == source);
}

static void nested_replacements() {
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
    check(m, source, expected, params);
}

class test_seq_plugin : public arena::rewriter_plugin {
    arena::rewrite_builder b;
    family_id m_family;
    bool m_enabled = false;
    unsigned& m_destroyed;
public:
    test_seq_plugin(rewrite_arena& a, family_id family, unsigned& destroyed):
        b(a), m_family(family), m_destroyed(destroyed) {}
    ~test_seq_plugin() override { ++m_destroyed; }
    family_id get_family_id() const override { return m_family; }
    void updt_params(params_ref const& params) override { m_enabled = params.get_bool("test_seq_rewriting", false); }
    br_status reduce(arena::node_id n, arena::node_id& result) override {
        if (!m_enabled || !b.is(n, m_family, OP_SEQ_CONCAT) || !b.is(b.a.arg(n, 0), m_family, OP_SEQ_EMPTY))
            return BR_FAILED;
        result = b.a.arg(n, 1);
        return BR_REWRITE_FULL;
    }
    br_status reduce_eq(arena::node_id lhs, arena::node_id rhs, arena::node_id& result) override {
        if (!m_enabled || !b.is(lhs, m_family, OP_SEQ_UNIT) || !b.is(rhs, m_family, OP_SEQ_UNIT)) return BR_FAILED;
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
        return BR_REWRITE_FULL;
    }
};

static void plugin_registration() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    seq_util seq(m);
    array_util arrays(m);
    sort_ref s(seq.str.mk_seq(m.mk_bool_sort()), m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m);
    expr_ref value(seq.str.mk_unit(p), m), empty(seq.str.mk_empty(s), m);
    expr_ref source(seq.str.mk_concat(empty, value), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    unsigned destroyed = 0;
    {
        params_ref params;
        params.set_bool("test_seq_rewriting", true);
        arena_rewriter rewriter(a, params);
        auto id = bridge.import_expr(source);
        auto mark = a.mark();
        expr_ref result(m);
        proof_ref proof(m);
        rewriter(source, result, proof);
        ENSURE(result == source);
        ENSURE(bridge.export_expr(id) == source);
        rewriter.register_plugin(alloc(test_seq_plugin, a, seq.get_family_id(), destroyed));
        rewriter(source, result, proof);
        ENSURE(result == value && rewriter.get_num_steps() > 0);
        auto* application = to_app(source);
        ENSURE(rewriter.mk_app(application->get_decl(), application->get_num_args(), application->get_args()) == value);
        ENSURE(m.get_fact(proof) == m.mk_eq(source, value));
        proof_checker checker(m);
        expr_ref_vector conditions(m);
        ENSURE(checker.check(proof, conditions));
        for (expr* condition : conditions) valid(m, condition);
        a.rollback(mark);
        params.set_bool("test_seq_rewriting", false);
        rewriter.updt_params(params);
        rewriter(source, result);
        ENSURE(result == source);
        params.set_bool("test_seq_rewriting", true);
        rewriter.updt_params(params);
        ENSURE(params.get_bool("test_seq_rewriting", false));
        rewriter(source, result);
        ENSURE(result == value);
        params_ref later;
        later.set_bool("sort_disjunctions", false);
        rewriter.updt_params(later);
        rewriter(source, result);
        ENSURE(result == value);
        rewriter.cleanup();
        rewriter(source, result);
        ENSURE(result == value && destroyed == 0);
        ENSURE(bridge.export_expr(id) == source);

        expr_ref lhs(seq.str.mk_unit(m.mk_true()), m), rhs(value, m);
        expr_ref equality(m.mk_eq(lhs, rhs), m);
        rewriter(equality, result);
        ENSURE(result == p);
        valid(m, m.mk_eq(equality, p));
        bool rejected = false;
        try { rewriter.register_plugin(alloc(test_seq_plugin, a, seq.get_family_id(), destroyed)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && destroyed == 1);
        rejected = false;
        try { rewriter.register_plugin(alloc(test_seq_plugin, a, null_family_id, destroyed)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && destroyed == 2);
        unsigned array_destroyed = 0;
        rejected = false;
        try { rewriter.register_plugin(alloc(test_seq_plugin, a, arrays.get_family_id(), array_destroyed)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && array_destroyed == 1);
        rewriter.updt_params(params);
        rewriter(equality, result);
        ENSURE(result == p);
        ENSURE(a.check_invariant());
    }
    ENSURE(destroyed == 3);
}

class counted_seq_plugin : public test_seq_plugin {
    arena::rewrite_builder b;
    family_id m_family;
    unsigned& m_concats;
    unsigned& m_equalities;
public:
    counted_seq_plugin(rewrite_arena& a, family_id family, unsigned& destroyed,
                       unsigned& concats, unsigned& equalities):
        test_seq_plugin(a, family, destroyed), b(a), m_family(family), m_concats(concats), m_equalities(equalities) {}
    br_status reduce(arena::node_id n, arena::node_id& result) override {
        if (b.is(n, m_family, OP_SEQ_CONCAT)) ++m_concats;
        return test_seq_plugin::reduce(n, result);
    }
    br_status reduce_eq(arena::node_id lhs, arena::node_id rhs, arena::node_id& result) override {
        ++m_equalities;
        return test_seq_plugin::reduce_eq(lhs, rhs, result);
    }
};

// These test doubles exercise dispatch; only the generated built-in modules claim F* certification.
class test_certified_seq_plugin : public arena::certified_rewriter_plugin {
    arena::rewrite_builder b;
    family_id m_family;
    unsigned& m_destroyed;
    unsigned& m_concats;
    unsigned& m_equalities;
    bool m_enabled = false;
public:
    test_certified_seq_plugin(rewrite_arena& a, family_id family, unsigned& destroyed,
                             unsigned& concats, unsigned& equalities):
        b(a), m_family(family), m_destroyed(destroyed), m_concats(concats), m_equalities(equalities) {}
    ~test_certified_seq_plugin() override { ++m_destroyed; }
    family_id get_family_id() const override { return m_family; }
    void updt_params(params_ref const& params) override {
        m_enabled = params.get_bool("test_certified_seq", false);
    }
    br_status reduce(arena::node_id n, arena::node_id& result, symbol& rule) override {
        if (!b.is(n, m_family, OP_SEQ_CONCAT)) return BR_FAILED;
        ++m_concats;
        if (!m_enabled || !b.is(b.a.arg(n, 0), m_family, OP_SEQ_EMPTY)) {
            b.number(rational(123456), b.arith.mk_int());
            rule = symbol("test.discarded");
            return BR_FAILED;
        }
        result = b.a.arg(n, 1);
        rule = symbol("test.seq.concat_empty");
        return BR_REWRITE_FULL;
    }
    br_status reduce_eq(arena::node_id lhs, arena::node_id rhs, arena::node_id& result, symbol& rule) override {
        ++m_equalities;
        if (!m_enabled || !b.is(lhs, m_family, OP_SEQ_UNIT) || !b.is(rhs, m_family, OP_SEQ_UNIT)) return BR_FAILED;
        result = b.mk_basic(OP_EQ, {b.a.arg(lhs, 0), b.a.arg(rhs, 0)});
        rule = symbol("test.seq.unit_eq");
        return BR_REWRITE_FULL;
    }
};

static void certified_dispatch() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    seq_util seq(m);
    sort_ref s(seq.str.mk_seq(m.mk_bool_sort()), m);
    expr_ref p(m.mk_const(symbol("cert_value"), m.mk_bool_sort()), m);
    expr_ref value(seq.str.mk_unit(p), m), empty(seq.str.mk_empty(s), m);
    expr_ref source(seq.str.mk_concat(empty, value), m);
    rewrite_arena a(m);
    rewrite_arena_bridge bridge(a);
    unsigned native_destroyed = 0, certified_destroyed = 0;
    unsigned native_concats = 0, native_equalities = 0, certified_concats = 0, certified_equalities = 0;
    {
        params_ref params;
        params.set_bool("test_certified_seq", true);
        arena_rewriter rewriter(a, params);
        rewriter.register_plugin(alloc(counted_seq_plugin, a, seq.get_family_id(), native_destroyed,
                                      native_concats, native_equalities));
        auto id = bridge.import_expr(source);
        auto mark = a.mark();
        expr_ref result(m);
        proof_ref proof(m);
        rewriter(source, result, proof);
        ENSURE(result == source);
        ENSURE(native_concats == 1);
        rewriter.register_certified_plugin(alloc(test_certified_seq_plugin, a, seq.get_family_id(),
                                                certified_destroyed, certified_concats, certified_equalities));
        rewriter(source, result, proof);
        ENSURE(result == value);
        ENSURE(certified_concats == 1 && native_concats == 1);
        ENSURE(m.get_rewrite_rule(proof) == symbol("test.seq.concat_empty"));
        a.rollback(mark);
        params.set_bool("test_certified_seq", false);
        params.set_bool("test_seq_rewriting", true);
        rewriter.updt_params(params);
        auto nodes = a.num_nodes();
        rewriter(source, result, proof);
        ENSURE(result == value);
        ENSURE(certified_concats == 2 && native_concats == 2);
        ENSURE(a.num_nodes() == nodes);
        ENSURE(m.get_rewrite_rule(proof) == to_app(source)->get_decl()->get_name());
        ENSURE(bridge.export_expr(id) == source);
        a.rollback(mark);
        params.set_bool("test_certified_seq", true);
        rewriter.updt_params(params);
        expr_ref lhs(seq.str.mk_unit(m.mk_true()), m);
        expr_ref rhs(value, m);
        expr_ref equality(m.mk_eq(lhs, rhs), m);
        rewriter(equality, result, proof);
        ENSURE(result == p);
        ENSURE(certified_equalities > 0 && native_equalities == 0);
        valid(m, m.mk_eq(equality, p));
        rewriter.cleanup();
        rewriter(source, result, proof);
        ENSURE(result == value && m.get_rewrite_rule(proof) == symbol("test.seq.concat_empty"));
        bool rejected = false;
        try { rewriter.register_certified_plugin(alloc(test_certified_seq_plugin, a, seq.get_family_id(),
                                                      certified_destroyed, certified_concats, certified_equalities)); }
        catch (std::invalid_argument const&) { rejected = true; }
        ENSURE(rejected && certified_destroyed == 1);
        rejected = false;
        try { rewriter.register_certified_plugin(alloc(test_certified_seq_plugin, a, null_family_id,
                                                      certified_destroyed, certified_concats, certified_equalities)); }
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
        arena_rewriter rewriter(local, params);
        expr_ref before(source, m), after(target, m);
        expr_ref result(m);
        proof_ref proof(m);
        rewriter(before, result, proof);
        ENSURE(result == after && local.num_nodes() == 0);
        ENSURE(m.get_fact(proof) == m.mk_eq(before, after));
        ENSURE(m.get_rewrite_rule(proof) == to_app(before)->get_decl()->get_name());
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

static void labeled_proofs() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m), np(m.mk_not(p), m);
    expr_ref source(m.mk_not(np), m);
    rewrite_arena a(m);
    arena_rewriter rewriter(a);
    expr_ref result(m);
    proof_ref proof(m);
    rewriter(source, result, proof);
    ENSURE(result == p && a.num_nodes() == 0 && a.num_proof_records() == 0);
    ENSURE(m.get_rewrite_rule(proof) == to_app(source)->get_decl()->get_name());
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

static void array_rules() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util arrays(m);
    sort_ref s(arrays.mk_array_sort(arith.mk_int(), arith.mk_int()), m);
    expr_ref base(m.mk_const(symbol("array_base"), s), m);
    expr_ref i(m.mk_const(symbol("array_i"), arith.mk_int()), m), j(m.mk_const(symbol("array_j"), arith.mk_int()), m);
    expr_ref zero(arith.mk_int(0), m), one(arith.mk_int(1), m);
    expr_ref v(arith.mk_int(7), m), w(arith.mk_int(9), m), sum(arith.mk_int(16), m);
    auto store = [&](expr* a, expr* index, expr* value) {
        expr* args[] = {a, index, value};
        return expr_ref(arrays.mk_store(3, args), m);
    };
    expr_ref saved = store(base, zero, v);
    check(m, arrays.mk_select(saved, zero), v);
    expr_ref missed(arrays.mk_select(base, one), m);
    check(m, arrays.mk_select(saved, one), missed);
    expr_ref symbolic = store(base, i, v);
    expr_ref symbolic_read(arrays.mk_select(symbolic, j), m);
    params_ref blast;
    blast.set_bool("blast_select_store", true);
    arena_rewriter rw(m, blast);
    expr_ref expanded(m);
    rw(symbolic_read, expanded);
    ENSURE(expanded != symbolic_read);
    valid(m, m.mk_eq(symbolic_read, expanded));
    check(m, symbolic_read, nullptr, blast);

    expr_ref constant(arrays.mk_const_array(s, v), m), constant2(arrays.mk_const_array(s, w), m);
    check(m, arrays.mk_select(constant, i), v);
    check(m, store(constant, i, v), constant);
    expr_ref original_read(arrays.mk_select(base, i), m);
    check(m, store(base, i, original_read), base);
    expr_ref overwritten = store(saved, zero, w), last = store(base, zero, w);
    check(m, overwritten, last);
    expr_ref equal_store(m.mk_eq(symbolic, base), m);
    check(m, equal_store);
    check(m, m.mk_eq(constant, constant2), m.mk_false());

    expr_ref addition(arith.mk_add(v, w), m);
    parameter function(to_app(addition)->get_decl());
    expr* map_args[] = {constant, constant2};
    expr_ref mapped(m.mk_app(arrays.get_family_id(), OP_ARRAY_MAP, 1, &function, 2, map_args), m);
    expr_ref expected(arrays.mk_const_array(s, sum), m);
    check(m, mapped, expected);
    map_args[0] = base;
    mapped = m.mk_app(arrays.get_family_id(), OP_ARRAY_MAP, 1, &function, 2, map_args);
    check(m, arrays.mk_select(mapped, i));

    ptr_vector<sort> domains(2, arith.mk_int());
    sort_ref multi_sort(arrays.mk_array_sort(2, domains.data(), arith.mk_int()), m);
    expr_ref multi(m.mk_const(symbol("multi_array"), multi_sort), m);
    expr* multi_store_args[] = {multi, i, zero, v};
    expr_ref multi_store(arrays.mk_store(4, multi_store_args), m);
    expr* indices[] = {multi_store, j, one};
    expr_ref multi_read(arrays.mk_select(3, indices), m);
    indices[0] = multi;
    expr_ref multi_expected(arrays.mk_select(3, indices), m);
    check(m, multi_read, multi_expected);

    params_ref order;
    order.set_bool("sort_store", true);
    expr_ref different = store(saved, one, w);
    check(m, different, nullptr, order);
    order.set_bool("expand_store_eq", true);
    expr_ref swapped = store(store(base, one, w), zero, v);
    check(m, m.mk_eq(different, swapped), m.mk_true(), order);
    expr_ref first_chain = store(symbolic, j, w);
    expr_ref alternate = store(base, i, w), second_chain = store(alternate, j, w);
    expr_ref chain_equality(m.mk_eq(first_chain, second_chain), m);
    order.set_bool("blast_select_store", true);
    rw.updt_params(order);
    rw(chain_equality, expanded);
    ENSURE(expanded != chain_equality);
    valid(m, m.mk_eq(chain_equality, expanded));
    check(m, chain_equality, nullptr, order);

    func_decl_ref function_array(m.mk_func_decl(symbol("array_function"), arith.mk_int(), arith.mk_int()), m);
    parameter as_function(function_array.get());
    expr_ref as_array(m.mk_app(arrays.get_family_id(), OP_AS_ARRAY, 1, &as_function, 0, nullptr), m);
    expr_ref application(m.mk_app(function_array, i.get()), m);
    check(m, arrays.mk_select(as_array, i), application);
    expr_ref guard(m.mk_const(symbol("array_guard"), m.mk_bool_sort()), m);
    expr_ref conditional(m.mk_ite(guard, base, constant), m), base_read(arrays.mk_select(base, i), m);
    expr_ref conditional_expected(m.mk_ite(guard, base_read, v), m);
    params_ref expand_ite;
    expand_ite.set_bool("expand_select_ite", true);
    check(m, arrays.mk_select(conditional, i), conditional_expected, expand_ite);

    sort_ref set_sort(arrays.mk_array_sort(arith.mk_int(), m.mk_bool_sort()), m);
    expr_ref empty(arrays.mk_const_array(set_sort, m.mk_false()), m), full(arrays.mk_const_array(set_sort, m.mk_true()), m);
    check(m, arrays.mk_setminus(full, full), empty);
    check(m, m.mk_app(arrays.get_family_id(), OP_SET_SUBSET, empty.get(), full.get()), m.mk_true());
    check(m, m.mk_app(arrays.get_family_id(), OP_SET_UNION, full.get()), full);
    expr* set_args[] = {empty, full, empty};
    check(m, m.mk_app(arrays.get_family_id(), OP_SET_UNION, 0, nullptr, 3, set_args), full);
}

static void native_quantifier_rules() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    sort_ref s(m.mk_uninterpreted_sort(symbol("der_sort")), m);
    expr_ref x(m.mk_var(0, s), m), t(m.mk_const(symbol("der_t"), s), m);
    symbol name("x");
    auto* sort = s.get();
    expr_ref equality(m.mk_eq(x, t), m), disequality(m.mk_not(equality), m);
    quantifier_ref existential(m.mk_exists(1, &sort, &name, equality), m);
    quantifier_ref universal(m.mk_forall(1, &sort, &name, disequality), m);
    check(m, existential, m.mk_true());
    check(m, universal, m.mk_false());
    params_ref disabled;
    disabled.set_bool("enable_der", false);
    check(m, existential, existential, disabled);
    func_decl_ref f(m.mk_func_decl(symbol("der_f"), s, s), m);
    expr_ref dependent(m.mk_app(f, x.get()), m), cyclic(m.mk_eq(x, dependent), m);
    quantifier_ref occurs(m.mk_exists(1, &sort, &name, cyclic), m);
    check(m, occurs, occurs);
    quantifier_ref singleton_sensitive(m.mk_forall(1, &sort, &name, equality), m);
    check(m, singleton_sensitive, singleton_sensitive);
}

static void independent_ast_traversal() {
    for (bool proofs : {false, true}) {
        ast_manager m(proofs ? PGM_ENABLED : PGM_DISABLED);
        reg_decl_plugins(m);
        params_ref params;
        params.set_bool("cache_all", true);
        arena_rewriter rw(m, params);
        auto* s = m.mk_bool_sort();
        expr_ref p(m.mk_const(symbol("walk_p"), s), m), q(m.mk_const(symbol("walk_q"), s), m);
        expr_ref bound(m.mk_var(0, s), m), free(m.mk_var(1, s), m);
        symbol name("b");
        quantifier_ref all(m.mk_forall(1, &s, &name, bound), m);
        expr_ref shared_scope(m.mk_and(bound, all), m);
        expr* bindings[] = {p, q};
        ENSURE(m.is_false(rw(shared_scope, 1, bindings)));
        func_decl_ref pair(m.mk_func_decl(symbol("walk_pair"), s, s, s), m);
        expr_ref pair_body(m.mk_app(pair, bound.get(), free.get()), m);
        expr_ref pair_expected(m.mk_app(pair, q.get(), p.get()), m);
        ENSURE(rw(pair_body, 2, bindings) == pair_expected);

        expr_ref negated(m.mk_not(p), m), twice(m.mk_not(negated), m);
        expr_ref input(m.mk_app(pair, twice.get(), q.get()), m), result(m);
        expr_ref expected(m.mk_app(pair, p.get(), q.get()), m);
        proof_ref pr(m);
        rw(input, result, pr);
        ENSURE(result == expected && rw.get_num_steps() > 0);
        if (proofs) {
            ENSURE(m.get_fact(pr) == m.mk_eq(input, result));
            proof_checker checker(m);
            expr_ref_vector conditions(m);
            ENSURE(checker.check(pr, conditions));
            for (auto* condition : conditions) valid(m, condition);
        }
        rw(input, result, pr);
        ENSURE(result == expected && rw.get_num_steps() == 0 && rw.get_cache_size() > 0);
        rw.reset();
        {
            scoped_rlimit limit(m.limit(), 2);
            rw(input, result, pr);
            ENSURE(result == input && !pr);
        }
        rw(input, result, pr);
        ENSURE(result == expected);

        func_decl_ref predicate(m.mk_func_decl(symbol("walk_predicate"), s, s), m);
        expr_ref atom(m.mk_app(predicate, bound.get()), m), not_atom(m.mk_not(atom), m);
        expr_ref twice_atom(m.mk_not(not_atom), m);
        quantifier_ref quantified(m.mk_forall(1, &s, &name, twice_atom), m);
        quantifier_ref simplified_quantifier(m.mk_forall(1, &s, &name, atom), m);
        rw(quantified, result, pr);
        ENSURE(result == simplified_quantifier);
        if (proofs) {
            ENSURE(m.get_fact(pr) == m.mk_eq(quantified, result));
            proof_checker checker(m);
            expr_ref_vector conditions(m);
            ENSURE(checker.check(pr, conditions));
            for (auto* condition : conditions) {
                expr_ref closed(m.mk_forall(1, &s, &name, condition), m);
                valid(m, closed);
            }
        }

        array_util arrays(m);
        sort_ref array_sort(arrays.mk_array_sort(s, s), m);
        expr_ref array(m.mk_const(symbol("walk_array"), array_sort), m);
        expr_ref read(arrays.mk_select(array, bound), m);
        quantifier_ref eta(m.mk_lambda(1, &s, &name, read), m);
        rw(eta, result, pr);
        ENSURE(result == array);

        func_decl_ref f(m.mk_func_decl(symbol("walk_f"), s, s), m);
        expr_ref deep(p, m);
        for (unsigned i = 0; i < 3000; ++i) deep = m.mk_app(f, deep.get());
        rw(deep, result, pr);
        ENSURE(result == deep);
    }
}

static void compatible_ast_interface() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    arith_util arith(m);
    array_util arrays(m);
    arena_rewriter rw(m);
    th_rewriter reference(m);
    ENSURE(&rw.m() == &m);
    expr_ref x(m.mk_const(symbol("compat_x"), m.mk_bool_sort()), m);
    expr_ref y(m.mk_const(symbol("compat_y"), m.mk_bool_sort()), m);
    expr_ref z(m.mk_const(symbol("compat_z"), m.mk_bool_sort()), m);
    expr_ref truth(m.mk_true(), m), inner(m.mk_and(x, truth), m);
    func_decl_ref f(m.mk_func_decl(symbol("compat_f"), m.mk_bool_sort(), m.mk_bool_sort()), m);
    expr_ref source(m.mk_app(f, inner.get()), m), expected(m.mk_app(f, x.get()), m);
    expr* args[] = {inner};
    // Smart construction must not traverse an uninterpreted application's argument.
    ENSURE(rw.mk_app(f, 1, args) == source);
    ptr_vector<expr> vector_args;
    vector_args.push_back(inner);
    ENSURE(rw.mk_app(f, vector_args) == source);
    expr_ref_vector ref_args(m);
    ref_args.push_back(inner);
    ENSURE(rw.mk_app(f, ref_args) == source);
    expr_ref result(m), oracle(m);
    proof_ref proof(m), oracle_proof(m);
    rw(source, result, proof);
    reference(source, oracle, oracle_proof);
    ENSURE(result == expected && result == oracle);
    ENSURE(m.get_fact(proof) == m.mk_eq(source, result));
    proof_checker checker(m);
    expr_ref_vector conditions(m);
    ENSURE(checker.check(proof, conditions));
    expr_ref in_place(source, m);
    rw(in_place);
    ENSURE(in_place == expected);

    expr_substitution substitution(m, true, true);
    expr_dependency_ref dependency(m.mk_leaf(z), m);
    proof_ref assumed(m.mk_hypothesis(m.mk_eq(x, y)), m);
    substitution.insert(x, y, assumed, dependency);
    rw.set_substitution(&substitution);
    reference.set_substitution(&substitution);
    ENSURE(rw.mk_app(f, 1, args) == source);
    ENSURE(rw.mk_eq(x, truth) == reference.mk_eq(x, truth));
    ENSURE(rw.get_used_dependencies() == nullptr);
    rw(source, result, proof);
    reference(source, oracle, oracle_proof);
    ENSURE(result == oracle && result == m.mk_app(f, y.get()));
    ENSURE(rw.get_used_dependencies() == dependency);
    ENSURE(m.get_fact(proof) == m.get_fact(oracle_proof));
    rw.reset_used_dependencies();
    reference.reset_used_dependencies();
    ENSURE(rw.get_used_dependencies() == nullptr);
    rw(source, result);
    ENSURE(rw.get_used_dependencies() == dependency);
    rw.reset();
    reference.reset();
    ENSURE(rw.get_used_dependencies() == dependency);
    rw(source, result);
    reference(source, oracle);
    ENSURE(result == expected && result == oracle);

    expr_ref index(arith.mk_int(0), m), value(arith.mk_int(7), m);
    sort_ref array_sort(arrays.mk_array_sort(arith.mk_int(), arith.mk_int()), m);
    expr_ref array(m.mk_const(symbol("compat_array"), array_sort), m);
    expr* store_args[] = {array, index, value};
    expr_ref stored(arrays.mk_store(3, store_args), m);
    expr_ref selected(arrays.mk_select(stored, index), m);
    rw(selected, result);
    ENSURE(result == value);
    ENSURE(rw.mk_app(to_app(selected)->get_decl(), to_app(selected)->get_num_args(),
                     to_app(selected)->get_args()) == reference.mk_app(to_app(selected)->get_decl(),
                     to_app(selected)->get_num_args(), to_app(selected)->get_args()));

    rw.set_flat_and_or(false);
    reference.set_flat_and_or(false);
    rw.set_order_eq(true);
    reference.set_order_eq(true);
    expr_ref disjunction(m.mk_or(inner, z), m);
    rw(disjunction, result);
    reference(disjunction, oracle);
    ENSURE(result == oracle && rw.mk_eq(y, x) == reference.mk_eq(y, x));
    params_ref params;
    params.set_bool("elim_and", true);
    rw.updt_params(params);
    reference.updt_params(params);
    params_ref later;
    later.set_bool("sort_disjunctions", false);
    rw.updt_params(later);
    reference.updt_params(later);
    rw(disjunction, result);
    reference(disjunction, oracle);
    ENSURE(result == oracle);

    // Binding substitution must shift free variables when crossing a binder.
    auto* s = m.mk_bool_sort();
    symbol name("bound");
    expr_ref bound(m.mk_var(0, s), m), free(m.mk_var(1, s), m);
    expr_ref body(m.mk_eq(bound, free), m);
    quantifier_ref quantified(m.mk_forall(1, &s, &name, body), m);
    expr* bindings[] = {bound};
    ENSURE(rw(quantified, 1, bindings) == reference(quantified, 1, bindings));
    app_ref pat_term(m.mk_app(f, bound.get()), m), pattern(m.mk_pattern(pat_term.get()), m);
    expr* patterns[] = {pattern};
    quantifier_ref annotated(m.mk_forall(1, &s, &name, body, 3, symbol("compat_q"),
                                         symbol("compat_sk"), 1, patterns), m);
    rw(annotated, result, proof);
    reference(annotated, oracle, oracle_proof);
    var_subst close(m);
    expr* free_values[] = {x};
    expr_ref closed = close(m.mk_eq(result, oracle), 1, free_values);
    valid(m, closed);
    ENSURE(is_quantifier(result));
    auto* result_q = to_quantifier(result);
    ENSURE(result_q->get_qid() == annotated->get_qid() && result_q->get_skid() == annotated->get_skid());
    ENSURE(result_q->get_weight() == 3 && result_q->get_num_patterns() == 1);
    ENSURE(result_q->get_pattern(0) == pattern);
    ENSURE(m.get_fact(proof) == m.mk_eq(annotated, result));
    bool reduced = rw.reduce_quantifier(annotated, body, patterns, nullptr, result, proof);
    ENSURE(reduced == reference.reduce_quantifier(annotated, body, patterns, nullptr, oracle, oracle_proof));
    ENSURE(result == oracle);
    rw.cleanup();
    reference.cleanup();
    ENSURE(rw.get_used_dependencies() == nullptr);
    rw(source, result);
    reference(source, oracle);
    ENSURE(result == oracle);
    ENSURE(rw.get_num_steps() > 0);

    // The AST facade does not mutate an externally owned native arena.
    rewrite_arena native(m);
    arena_rewriter external(native);
    external.updt_params(params);
    external.updt_params(later);
    th_rewriter lazy_reference(m);
    lazy_reference.updt_params(params);
    lazy_reference.updt_params(later);
    external(disjunction, result);
    lazy_reference(disjunction, oracle);
    ENSURE(result == oracle);
    external(source, result);
    ENSURE(result == expected && native.num_nodes() == 0);
}

static void native_ast_reductions() {
    ast_manager m(PGM_ENABLED);
    reg_decl_plugins(m);
    arena_rewriter rw(m);
    auto* s = m.mk_bool_sort();
    expr_ref p(m.mk_const(symbol("native_p"), s), m), q(m.mk_const(symbol("native_q"), s), m);
    expr_ref negated(m.mk_not(p), m), twice(m.mk_not(negated), m);
    expr_ref result(m);
    proof_ref pr(m);
    rw(twice, result, pr);
    ENSURE(result == p && m.get_rewrite_rule(pr) == symbol("not"));
    ENSURE(m.get_fact(pr) == m.mk_eq(twice, p));
    proof_checker checker(m);
    expr_ref_vector conditions(m);
    ENSURE(checker.check(pr, conditions));
    for (auto* condition : conditions) valid(m, condition);

    expr_ref unsimplified(m.mk_and(p, m.mk_true()), m);
    expr_ref implication(m.mk_implies(p, unsimplified), m);
    auto* application = to_app(implication);
    expr_ref local = rw.mk_app(application->get_decl(), application->get_num_args(), application->get_args());
    ENSURE(!m.is_true(local));
    valid(m, m.mk_eq(implication, local));
    rw(implication, result);
    ENSURE(m.is_true(result));

    expr_ref conjunction(m.mk_and(p, q), m);
    auto* junction = to_app(conjunction)->get_decl();
    ENSURE(m.is_true(rw.mk_app(junction, 0, nullptr)));

    // A non-ground binding remains free after crossing a quantifier.
    func_decl_ref g(m.mk_func_decl(symbol("native_g"), s, s, s), m);
    expr_ref zero(m.mk_var(0, s), m), one(m.mk_var(1, s), m);
    expr_ref body(m.mk_app(g, zero.get(), one.get()), m);
    symbol name("b");
    quantifier_ref quantified(m.mk_forall(1, &s, &name, body), m);
    expr* bindings[] = {zero};
    ENSURE(rw(quantified, 1, bindings) == quantified);

    // Annotation substitution is independent of whether patterns are rewritten.
    expr_ref pattern_body(m.mk_app(g, zero.get(), p.get()), m);
    app_ref pattern(m.mk_pattern(to_app(pattern_body)), m);
    expr* patterns[] = {pattern};
    quantifier_ref annotated(m.mk_forall(1, &s, &name, body, 1, symbol("native_qid"),
                                         symbol::null, 1, patterns), m);
    expr_substitution substitution(m, false, false);
    substitution.insert(p, q);
    rw.set_substitution(&substitution);
    rw(annotated, result);
    ENSURE(is_quantifier(result));
    expr_ref expected_pattern_body(m.mk_app(g, zero.get(), q.get()), m);
    app_ref expected_pattern(m.mk_pattern(to_app(expected_pattern_body)), m);
    ENSURE(to_quantifier(result)->get_pattern(0) == expected_pattern);
    rw.reset();

    params_ref limit;
    limit.set_uint("max_steps", 0);
    rw.updt_params(limit);
    bool failed = false;
    try { rw(twice, result, pr); }
    catch (rewriter_exception const&) { failed = true; }
    ENSURE(failed && result == twice && !pr);
    limit.set_uint("max_steps", std::numeric_limits<unsigned>::max());
    rw.updt_params(limit);
    rw(twice, result, pr);
    ENSURE(result == p && m.get_rewrite_rule(pr) == symbol("not"));
}

void tst_arena_rewriter() {
    array_rules();
    native_quantifier_rules();
    independent_ast_traversal();
    native_ast_reductions();
    compatible_ast_interface();
    boolean_rules();
    arithmetic_rules();
    bv_constants();
    bv_symbolic();
    driver_state();
    nested_replacements();
    depth_growing_replacement();
    plugin_registration();
    certified_dispatch();
    verified_pilot();
    labeled_proofs();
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
        arena_rewriter rewriter(a, params);
        expr_ref after(m);
        proof_ref proof(m);
        rewriter(before, after, proof);
        ENSURE(before != after);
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
        output << "; Z3 native proof AST returned by the arena rewriter.\n"
               << "; Variable declarations are in the corresponding .input.smt2.\n"
               << "; Proof checker: PASS; discharged rewrite side conditions: " << conditions.size() << "\n"
               << mk_ismt2_pp(proof, m, printing) << "\n";
        auto equivalence = open(stem + ".equivalence.smt2");
        header(equivalence, name);
        equivalence << "; Negation of the proof's equality; expected result: unsat.\n"
                    << "(assert (not " << mk_ismt2_pp(equality, m, printing) << "))\n(check-sat)\n";
        manifest << stem << '\t' << category << '\t' << stem << ".input.smt2\t" << stem << ".proof\t"
                 << stem << ".equivalence.smt2\t" << rewriter.get_num_steps() << '\t' << conditions.size() << '\t'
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
