/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    bv_canonical_sums.cpp

Abstract:

    Tests of the bv-canonical-sums simplifier: each assertion is replaced by an
    equivalent one; sums have no bvsub, bvneg or (bvmul -1 t); equal linear
    forms up to sign, constant and width share one chain; equalities with a sum
    side are balanced; the result is a fixed point; and the QF_BV tactic with
    the step enabled keeps sat/unsat and gives models of the input.

--*/
#include "api/z3.h"
#include <cstring>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#include "util/debug.h"

namespace {

    char const* const g_decls =
        "(declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))"
        "(declare-const z (_ BitVec 8)) (declare-const w (_ BitVec 8))"
        "(declare-const u (_ BitVec 4)) (declare-const v (_ BitVec 4))"
        "(declare-const b (_ BitVec 1)) (declare-const c (_ BitVec 1))"
        "(declare-const p (_ BitVec 72)) (declare-const q (_ BitVec 72))";

    struct ctx_t {
        Z3_context ctx;
        ctx_t() {
            Z3_config cfg = Z3_mk_config();
            ctx = Z3_mk_context(cfg);
            Z3_del_config(cfg);
        }
        ~ctx_t() { Z3_del_context(ctx); }
    };

    // Tactic t; bv-canonical-sums with the given size guard parameters (by default
    // without the guard, so that the tests see the rewrite itself). The caller
    // owns a reference.
    Z3_tactic mk_tactic(Z3_context ctx, char const* t, bool guard = false, unsigned max_bits = 0) {
        Z3_tactic base = Z3_mk_tactic(ctx, t);
        if (strcmp(t, "bv-canonical-sums") != 0) {
            Z3_tactic_inc_ref(ctx, base);
            return base;
        }
        Z3_tactic_inc_ref(ctx, base);
        Z3_params p = Z3_mk_params(ctx);
        Z3_params_inc_ref(ctx, p);
        Z3_params_set_bool(ctx, p, Z3_mk_string_symbol(ctx, "size_guard"), guard);
        if (max_bits)
            Z3_params_set_uint(ctx, p, Z3_mk_string_symbol(ctx, "size_guard_max_bits"), max_bits);
        Z3_tactic r = Z3_tactic_using_params(ctx, base, p);
        Z3_tactic_inc_ref(ctx, r);
        Z3_params_dec_ref(ctx, p);
        Z3_tactic_dec_ref(ctx, base);
        return r;
    }

    // the assertions of decls + text, and the formulas of the goal after tactic t
    struct run_t {
        Z3_context ctx;
        Z3_ast_vector in;
        std::vector<Z3_ast> out;
        Z3_apply_result result = nullptr;
        run_t(Z3_context ctx, std::string const& text, char const* t, bool guard = false, unsigned max_bits = 0) : ctx(ctx) {
            std::string s = std::string(g_decls) + text;
            in = Z3_parse_smtlib2_string(ctx, s.c_str(), 0, nullptr, nullptr, 0, nullptr, nullptr);
            ENSURE(Z3_get_error_code(ctx) == Z3_OK);
            Z3_ast_vector_inc_ref(ctx, in);
            Z3_goal g = Z3_mk_goal(ctx, true, false, false);
            Z3_goal_inc_ref(ctx, g);
            for (unsigned i = 0; i < Z3_ast_vector_size(ctx, in); ++i)
                Z3_goal_assert(ctx, g, Z3_ast_vector_get(ctx, in, i));
            Z3_tactic tac = mk_tactic(ctx, t, guard, max_bits);
            result = Z3_tactic_apply(ctx, tac, g);
            if (Z3_get_error_code(ctx) != Z3_OK)
                std::cerr << Z3_get_error_msg(ctx, Z3_get_error_code(ctx)) << "\n";
            ENSURE(Z3_get_error_code(ctx) == Z3_OK && result);
            Z3_apply_result_inc_ref(ctx, result);
            ENSURE(Z3_apply_result_get_num_subgoals(ctx, result) == 1);
            Z3_goal o = Z3_apply_result_get_subgoal(ctx, result, 0);
            for (unsigned i = 0; i < Z3_goal_size(ctx, o); ++i)
                out.push_back(Z3_goal_formula(ctx, o, i));
            Z3_tactic_dec_ref(ctx, tac);
            Z3_goal_dec_ref(ctx, g);
        }
        ~run_t() {
            Z3_apply_result_dec_ref(ctx, result);
            Z3_ast_vector_dec_ref(ctx, in);
        }
        Z3_ast in_conj() {
            std::vector<Z3_ast> a;
            for (unsigned i = 0; i < Z3_ast_vector_size(ctx, in); ++i)
                a.push_back(Z3_ast_vector_get(ctx, in, i));
            return a.empty() ? Z3_mk_true(ctx) : Z3_mk_and(ctx, a.size(), a.data());
        }
        Z3_ast out_conj() {
            return out.empty() ? Z3_mk_true(ctx) : Z3_mk_and(ctx, out.size(), out.data());
        }
    };

    Z3_lbool check(Z3_context ctx, Z3_ast f) {
        Z3_solver s = Z3_mk_simple_solver(ctx);
        Z3_solver_inc_ref(ctx, s);
        Z3_solver_assert(ctx, s, f);
        Z3_lbool r = Z3_solver_check(ctx, s);
        Z3_solver_dec_ref(ctx, s);
        return r;
    }

    Z3_decl_kind kind(Z3_context ctx, Z3_ast e) {
        if (Z3_get_ast_kind(ctx, e) != Z3_APP_AST)
            return Z3_OP_UNINTERPRETED;
        return Z3_get_decl_kind(ctx, Z3_get_app_decl(ctx, Z3_to_app(ctx, e)));
    }

    unsigned num_args(Z3_context ctx, Z3_ast e) {
        return Z3_get_app_num_args(ctx, Z3_to_app(ctx, e));
    }

    Z3_ast arg(Z3_context ctx, Z3_ast e, unsigned i) {
        return Z3_get_app_arg(ctx, Z3_to_app(ctx, e), i);
    }

    bool is_all_ones(Z3_context ctx, Z3_ast e) {
        if (!Z3_is_numeral_ast(ctx, e))
            return false;
        unsigned n = Z3_get_bv_sort_size(ctx, Z3_get_sort(ctx, e));
        std::string s = Z3_get_numeral_binary_string(ctx, e);
        return s.size() == n && s.find('0') == std::string::npos;
    }

    // the distinct subterms of e
    void subterms(Z3_context ctx, Z3_ast e, std::vector<Z3_ast>& out) {
        std::set<unsigned> seen;
        std::vector<Z3_ast> todo{ e };
        while (!todo.empty()) {
            Z3_ast t = todo.back();
            todo.pop_back();
            if (!seen.insert(Z3_get_ast_id(ctx, t)).second)
                continue;
            out.push_back(t);
            if (Z3_get_ast_kind(ctx, t) == Z3_APP_AST)
                for (unsigned i = 0; i < num_args(ctx, t); ++i)
                    todo.push_back(arg(ctx, t, i));
        }
    }

    // a bvsub, or a bvneg or (bvmul -1 t) of a sum (on a leaf they stay)
    bool has_negation_op(Z3_context ctx, Z3_ast e) {
        std::vector<Z3_ast> ts;
        subterms(ctx, e, ts);
        for (Z3_ast t : ts) {
            Z3_decl_kind k = kind(ctx, t);
            if (k == Z3_OP_BSUB)
                return true;
            if (k == Z3_OP_BNEG && kind(ctx, arg(ctx, t, 0)) == Z3_OP_BADD)
                return true;
            if (k == Z3_OP_BMUL && num_args(ctx, t) == 2) {
                Z3_ast a0 = arg(ctx, t, 0), a1 = arg(ctx, t, 1);
                if ((is_all_ones(ctx, a0) && kind(ctx, a1) == Z3_OP_BADD) || (is_all_ones(ctx, a1) && kind(ctx, a0) == Z3_OP_BADD))
                    return true;
            }
        }
        return false;
    }

    // the arguments of sums, negations and equalities have the sort of the sum (the
    // bit-blaster does not check it)
    bool well_sorted(Z3_context ctx, Z3_ast e) {
        std::vector<Z3_ast> ts;
        subterms(ctx, e, ts);
        for (Z3_ast t : ts) {
            Z3_decl_kind k = kind(ctx, t);
            if (k != Z3_OP_BADD && k != Z3_OP_BMUL && k != Z3_OP_BNOT && k != Z3_OP_EQ)
                continue;
            Z3_sort s = Z3_get_sort(ctx, k == Z3_OP_EQ ? arg(ctx, t, 0) : t);
            for (unsigned i = 0; i < num_args(ctx, t); ++i)
                if (!Z3_is_eq_sort(ctx, s, Z3_get_sort(ctx, arg(ctx, t, i))))
                    return false;
        }
        return true;
    }

    // t without zero extensions and low extracts
    Z3_ast strip(Z3_context ctx, Z3_ast t) {
        while (true) {
            Z3_decl_kind k = kind(ctx, t);
            if (k == Z3_OP_CONCAT && num_args(ctx, t) == 2 && Z3_is_numeral_ast(ctx, arg(ctx, t, 0)))
                t = arg(ctx, t, 1);
            else if (k == Z3_OP_EXTRACT && Z3_get_decl_int_parameter(ctx, Z3_get_app_decl(ctx, Z3_to_app(ctx, t)), 1) == 0)
                t = arg(ctx, t, 0);
            else
                return t;
        }
    }

    // the bases of the leaves of the binary sums in e, in argument order, as "x u"
    std::vector<std::string> chain_bases(Z3_context ctx, Z3_ast e) {
        std::vector<Z3_ast> ts;
        std::vector<std::string> r;
        subterms(ctx, e, ts);
        for (Z3_ast t : ts) {
            if (kind(ctx, t) != Z3_OP_BADD || num_args(ctx, t) != 2)
                continue;
            // Z3_ast_to_string reuses its buffer: one call per statement
            std::string a = Z3_ast_to_string(ctx, strip(ctx, arg(ctx, t, 0)));
            std::string b = Z3_ast_to_string(ctx, strip(ctx, arg(ctx, t, 1)));
            r.push_back(a + " " + b);
        }
        return r;
    }

    bool has_kind(Z3_context ctx, Z3_ast e, Z3_decl_kind k) {
        std::vector<Z3_ast> ts;
        subterms(ctx, e, ts);
        for (Z3_ast t : ts)
            if (kind(ctx, t) == k)
                return true;
        return false;
    }

    // the id of the bvadd subterm of e whose arguments are the given leaves, in any
    // order, or 0
    unsigned chain_id(Z3_context ctx, Z3_ast e, std::multiset<std::string> const& leaves) {
        std::vector<Z3_ast> ts;
        subterms(ctx, e, ts);
        for (Z3_ast t : ts) {
            if (kind(ctx, t) != Z3_OP_BADD || num_args(ctx, t) != leaves.size())
                continue;
            std::multiset<std::string> as;
            for (unsigned i = 0; i < num_args(ctx, t); ++i)
                as.insert(Z3_ast_to_string(ctx, arg(ctx, t, i)));
            if (as == leaves)
                return Z3_get_ast_id(ctx, t);
        }
        return 0;
    }

    // all formulas contain the same chain of the leaves
    bool share_chain(Z3_context ctx, std::vector<Z3_ast> const& fs, std::multiset<std::string> const& leaves) {
        unsigned id = fs.empty() ? 0 : chain_id(ctx, fs[0], leaves);
        bool ok = id != 0;
        for (Z3_ast f : fs)
            ok &= chain_id(ctx, f, leaves) == id;
        if (!ok)
            for (Z3_ast f : fs)
                std::cerr << Z3_ast_to_string(ctx, f) << "\n";
        return ok;
    }

    // number of leaves of a side of a balanced equality: a chain, a chain plus a constant, a leaf
    unsigned side_leaves(Z3_context ctx, Z3_ast e) {
        if (Z3_is_numeral_ast(ctx, e))
            return 0;
        if (kind(ctx, e) == Z3_OP_BADD) {
            unsigned n = 0;
            for (unsigned i = 0; i < num_args(ctx, e); ++i)
                n += Z3_is_numeral_ast(ctx, arg(ctx, e, i)) ? 0 : side_leaves(ctx, arg(ctx, e, i));
            return n;
        }
        return 1;
    }
}

// Each assertion set is equivalent to its rewrite; the output has no negation operators.
static void tst_equivalent() {
    char const* const cases[] = {
        "(assert (= (bvsub (bvadd x y) z) #x05))",
        "(assert (bvult (bvsub #x10 (bvadd x y)) z))",
        "(assert (bvult (bvneg (bvadd x ((_ zero_extend 4) u))) z))",
        "(assert (= ((_ extract 3 0) (bvadd x ((_ zero_extend 4) u) #x03)) #x7))",
        "(assert (= (bvadd x (bvmul #xff y)) (bvadd z #x01)))",
        "(assert (= (bvadd x (bvmul #x03 y) (bvneg z)) (bvsub w (bvmul #x03 y))))",
        "(assert (bvslt (bvadd (bvnot x) (bvneg y) #x80) (bvsub z (bvmul #x80 w))))",
        "(assert (= (bvadd x x x (bvneg y)) (bvsub z y)))",
        "(assert (= (bvadd x #x01) (bvadd #x01 x)))",
        "(assert (distinct (bvsub x y) (bvsub (bvadd x z) (bvadd y z))))",
        "(assert (= (bvsub p q) (bvadd q #x000000000000000001)))",
        "(assert (bvule (bvadd ((_ extract 3 0) (bvsub x y)) (bvneg u)) (bvadd v #x2)))",
        "(assert (= (concat #x0 (bvsub u v)) (bvadd ((_ zero_extend 4) u) (bvneg ((_ zero_extend 4) v)))))",
        "(assert (= ((_ extract 0 0) (bvadd x y)) ((_ extract 0 0) (bvsub x y))))",
        "(assert (= ((_ extract 7 4) (bvsub x y)) (bvadd ((_ extract 5 2) (bvadd x y)) ((_ extract 3 0) (bvneg z)))))",
        "(assert (bvult (bvadd ((_ zero_extend 4) ((_ extract 3 0) x)) ((_ extract 7 0) (bvsub p q))) (bvneg w)))",
        "(assert (or (= (bvsub x y) z) (bvult (bvadd (bvneg x) y w) #x07)))",
        "(assert (= (bvmul #xff (bvsub x (bvnot y))) (bvadd z ((_ zero_extend 4) (bvsub u #x1)))))",
        "(assert (= (bvadd (bvmul x y) (bvneg (bvmul y x))) (bvsub (bvmul x y) (bvmul x y))))",
        "(assert (= (bvadd (bvmul #x80 x) z) (bvsub w (bvmul #x80 x))))",
        "(assert (= ((_ extract 3 0) ((_ zero_extend 4) (bvadd u v))) (bvsub u v)))",
        "(assert (bvult (bvadd (bvmul #x02 (bvadd x y)) (bvmul #xfe x)) (bvmul #x03 (bvsub z w))))",
    };
    ctx_t c;
    for (char const* s : cases) {
        run_t r(c.ctx, s, "bv-canonical-sums");
        Z3_ast in = r.in_conj(), out = r.out_conj();
        bool ok = check(c.ctx, Z3_mk_not(c.ctx, Z3_mk_eq(c.ctx, in, out))) == Z3_L_FALSE;
        for (Z3_ast f : r.out)
            ok &= !has_negation_op(c.ctx, f) && well_sorted(c.ctx, f);
        if (!ok) {
            std::cerr << "input:  " << Z3_ast_to_string(c.ctx, in) << "\n";
            std::cerr << "output: " << Z3_ast_to_string(c.ctx, out) << "\n";
        }
        ENSURE(ok);
    }
}

// Coefficients of a leaf are combined, also those of multiplications: 128x + 128x = 0.
// An extract of a zero-extended sum is the low bits of the sum.
static void tst_coefficients() {
    ctx_t c;
    {
        run_t r(c.ctx, "(assert (= (bvadd (bvmul #x80 x) z) (bvsub w (bvmul #x80 x))))", "bv-canonical-sums");
        ENSURE(r.out.size() == 1);
        ENSURE(!has_kind(c.ctx, r.out[0], Z3_OP_BMUL));
    }
    {
        run_t r(c.ctx, "(assert (= ((_ extract 3 0) ((_ zero_extend 4) (bvadd u v))) (bvsub u v)))", "bv-canonical-sums");
        ENSURE(r.out.size() == 1);
        // u + v - (u - v) = 2v: the leaves of the sum combine with the other side
        ENSURE(!has_kind(c.ctx, r.out[0], Z3_OP_CONCAT) && !has_kind(c.ctx, r.out[0], Z3_OP_EXTRACT) &&
               !has_kind(c.ctx, r.out[0], Z3_OP_BADD));
    }
    {
        // a multiple of a sum is a leaf: not distributed
        run_t r(c.ctx, "(assert (bvult (bvadd (bvmul #x03 (bvsub x y)) z) w))", "bv-canonical-sums");
        ENSURE(r.out.size() == 1);
        std::vector<Z3_ast> ts;
        subterms(c.ctx, r.out[0], ts);
        bool found = false;
        for (Z3_ast t : ts)
            found |= kind(c.ctx, t) == Z3_OP_BMUL && num_args(c.ctx, t) == 2 &&
                     kind(c.ctx, arg(c.ctx, t, 1)) == Z3_OP_BADD;
        ENSURE(found);
    }
}

// Bitwise terms without a bvadd or bvsub are not sums: a lone bvnot, bvneg or
// (bvmul k t) on a leaf, and equalities of them, are left as they are.
static void tst_bitwise_unchanged() {
    ctx_t c;
    run_t r(c.ctx,
            "(assert (= (bvnot x) y))"
            "(assert (= (bvnot (bvand x z)) (bvor y z)))"
            "(assert (bvule (bvnot x) (bvmul #xff z)))"
            "(assert (= ((_ extract 3 0) x) ((_ extract 3 0) (bvnot z))))"
            "(assert (= (bvneg x) (bvmul #x02 y)))"
            "(assert (bvult (bvmul #x03 x) (bvneg w)))", "bv-canonical-sums");
    ENSURE(r.out.size() == 6);
    for (unsigned i = 0; i < 6; ++i) {
        bool ok = Z3_is_eq_ast(c.ctx, r.out[i], Z3_ast_vector_get(c.ctx, r.in, i));
        if (!ok)
            std::cerr << Z3_ast_to_string(c.ctx, r.out[i]) << "\n";
        ENSURE(ok);
    }
}

// 1-bit terms are not sums: they are left as they are.
static void tst_one_bit() {
    ctx_t c;
    run_t r(c.ctx, "(assert (= (bvadd b c) (bvneg b))) (assert (= (bvsub b c) (bvnot c)))", "bv-canonical-sums");
    ENSURE(r.out.size() == 2);
    for (unsigned i = 0; i < 2; ++i)
        ENSURE(Z3_is_eq_ast(c.ctx, r.out[i], Z3_ast_vector_get(c.ctx, r.in, i)));
}

// Equal linear forms up to order, sign, constant and width share one chain.
static void tst_shared_chain() {
    ctx_t c;
    {
        run_t r(c.ctx,
                "(assert (bvult (bvsub (bvadd x y z) w) #x10))"
                "(assert (bvult (bvadd z x y #x07) w))"
                "(assert (bvule w (bvsub #x10 (bvadd y z x))))", "bv-canonical-sums");
        ENSURE(r.out.size() == 3);
        ENSURE(share_chain(c.ctx, r.out, { "x", "y", "z" }));
    }
    {
        // coefficients other than 1, as simplify with :som writes them: (bvmul k t) is
        // the leaf t with coefficient k, and x + 2y, x + y + y, w - (x + 2y) share a chain
        run_t r(c.ctx,
                "(assert (bvult (bvadd x (bvmul #x02 y)) z))"
                "(assert (bvult (bvadd y x y) w))"
                "(assert (bvult (bvsub w (bvadd x (bvmul #x02 y))) z))"
                "(assert (= (bvadd (bvmul #xfe y) (bvmul #xff x) w) #x03))", "bv-canonical-sums");
        ENSURE(r.out.size() == 4);
        ENSURE(share_chain(c.ctx, r.out, { "x", "(bvmul #x02 y)" }));
    }
    {
        // a coefficient k > 2^(w-1) is the negative coefficient 2^w - k: x + 129y and
        // 127y - x both have the leaf (bvmul 127 y)
        run_t r(c.ctx,
                "(assert (bvult (bvadd x (bvmul #x81 y)) z))"
                "(assert (bvult (bvsub (bvmul #x7f y) x) w))", "bv-canonical-sums");
        ENSURE(r.out.size() == 2);
        for (Z3_ast f : r.out) {
            std::vector<Z3_ast> ts;
            subterms(c.ctx, f, ts);
            bool found = false;
            for (Z3_ast t : ts)
                found |= std::string(Z3_ast_to_string(c.ctx, t)) == "(bvmul #x7f y)";
            if (!found)
                std::cerr << Z3_ast_to_string(c.ctx, f) << "\n";
            ENSURE(found);
        }
    }
    {
        // the 4-bit sum and the low bits of the 8-bit sum of zero extensions
        run_t r(c.ctx,
                "(assert (= ((_ extract 3 0) (bvadd ((_ zero_extend 4) v) ((_ zero_extend 4) u) #x03)) #x7))"
                "(assert (bvult (bvadd u v) #x3))", "bv-canonical-sums");
        ENSURE(r.out.size() == 2);
        ENSURE(share_chain(c.ctx, r.out, { "u", "v" }));
    }
}

// The leaves of x and u are in the same order, by base, at width 4 and 8 and whatever
// their form: x, its low extract, the zero extension of its low extract. The order
// is by the id of the base, so u is chosen with its id between those of x and of
// ((_ extract 3 0) x): ordered by the extract, the 8-bit sum would differ.
static void tst_width_order() {
    ctx_t c;
    Z3_context ctx = c.ctx;
    Z3_sort s8 = Z3_mk_bv_sort(ctx, 8), s4 = Z3_mk_bv_sort(ctx, 4);
    Z3_ast x = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "x"), s8);
    std::vector<Z3_ast> us;
    for (unsigned i = 0; i < 8; ++i)
        us.push_back(Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, ("u" + std::to_string(i)).c_str()), s4));
    Z3_ast ex = Z3_mk_extract(ctx, 3, 0, x);
    unsigned ix = Z3_get_ast_id(ctx, x), ie = Z3_get_ast_id(ctx, ex);
    Z3_ast u = nullptr;
    for (Z3_ast t : us) {
        unsigned iu = Z3_get_ast_id(ctx, t);
        if ((ix < iu && iu < ie) || (ie < iu && iu < ix))
            u = t;
    }
    ENSURE(u);
    Z3_ast w = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "w"), s8);
    Z3_ast v = Z3_mk_const(ctx, Z3_mk_string_symbol(ctx, "v"), s4);
    Z3_ast fs[3] = {
        Z3_mk_bvult(ctx, Z3_mk_bvadd(ctx, Z3_mk_zero_ext(ctx, 4, ex), Z3_mk_zero_ext(ctx, 4, u)), w),
        Z3_mk_eq(ctx, Z3_mk_extract(ctx, 3, 0, Z3_mk_bvadd(ctx, x, Z3_mk_zero_ext(ctx, 4, u))), Z3_mk_int(ctx, 7, s4)),
        Z3_mk_bvult(ctx, Z3_mk_bvadd(ctx, u, ex), v),
    };
    Z3_goal g = Z3_mk_goal(ctx, true, false, false);
    Z3_goal_inc_ref(ctx, g);
    for (Z3_ast f : fs)
        Z3_goal_assert(ctx, g, f);
    Z3_tactic t = mk_tactic(ctx, "bv-canonical-sums");
    Z3_apply_result r = Z3_tactic_apply(ctx, t, g);
    ENSURE(Z3_get_error_code(ctx) == Z3_OK && r);
    Z3_apply_result_inc_ref(ctx, r);
    ENSURE(Z3_apply_result_get_num_subgoals(ctx, r) == 1);
    Z3_goal o = Z3_apply_result_get_subgoal(ctx, r, 0);
    ENSURE(Z3_goal_size(ctx, o) == 3);
    std::string su = Z3_ast_to_string(ctx, u);
    std::string expected = ix < Z3_get_ast_id(ctx, u) ? "x " + su : su + " x";
    for (unsigned i = 0; i < 3; ++i) {
        Z3_ast f = Z3_goal_formula(ctx, o, i);
        std::vector<std::string> bs = chain_bases(ctx, f);
        bool ok = bs.size() == 1 && bs[0] == expected;
        if (!ok)
            std::cerr << "expected " << expected << ": " << Z3_ast_to_string(ctx, f) << "\n";
        ENSURE(ok);
    }
    Z3_apply_result_dec_ref(ctx, r);
    Z3_tactic_dec_ref(ctx, t);
    Z3_goal_dec_ref(ctx, g);
}

// An equality with a sum side becomes (= P -c) or (= (bvadd P c) N): both sides positive,
// P the larger one.
static void tst_balanced() {
    char const* const cases[] = {
        "(assert (= (bvsub (bvadd x y z) w) #x05))",
        "(assert (= (bvadd (bvneg x) (bvneg y) z) w))",
        "(assert (= #x03 (bvsub (bvadd x y) (bvadd z w))))",
        "(assert (= (bvsub x #x07) (bvadd y z)))",
        "(assert (= (bvsub x y) #x00))",
        "(assert (= (bvadd x y #x09) (bvsub #x02 z)))",
    };
    ctx_t c;
    for (char const* s : cases) {
        run_t r(c.ctx, s, "bv-canonical-sums");
        ENSURE(r.out.size() == 1);
        Z3_ast e = r.out[0];
        bool ok = kind(c.ctx, e) == Z3_OP_EQ && !has_kind(c.ctx, e, Z3_OP_BNOT) && !has_negation_op(c.ctx, e);
        if (ok) {
            Z3_ast lhs = arg(c.ctx, e, 0), rhs = arg(c.ctx, e, 1);
            unsigned nl = side_leaves(c.ctx, lhs), nr = side_leaves(c.ctx, rhs);
            ok = nl >= nr && nl > 0;
            // the constant is on the larger side, or alone on the right
            if (ok && nr > 0 && kind(c.ctx, rhs) == Z3_OP_BADD)
                for (unsigned i = 0; i < num_args(c.ctx, rhs); ++i)
                    ok &= !Z3_is_numeral_ast(c.ctx, arg(c.ctx, rhs, i));
        }
        if (!ok)
            std::cerr << "input: " << s << "\noutput: " << Z3_ast_to_string(c.ctx, e) << "\n";
        ENSURE(ok);
    }
}

// The output is a fixed point: a second run gives the same formulas.
static void tst_fixed_point() {
    ctx_t c;
    std::string text =
        "(assert (= (bvsub (bvadd x y) z) #x05))"
        "(assert (bvult (bvsub #x10 (bvadd x y)) z))"
        "(assert (bvult (bvneg (bvadd x ((_ zero_extend 4) u))) z))"
        "(assert (= (bvadd x (bvmul #xff y)) (bvadd z #x01)))"
        "(assert (bvslt (bvadd (bvnot x) (bvmul #x03 y)) w))"
        "(assert (bvult (bvadd x x y) z))"
        "(assert (bvult (bvsub z (bvadd x x x)) y))"
        "(assert (bvult (bvsub w (bvadd x (bvmul #x02 y))) z))"
        "(assert (= (bvadd (bvmul #x80 x) z) (bvsub w (bvmul #x80 x))))";
    run_t r1(c.ctx, text, "bv-canonical-sums");
    std::string again;
    for (Z3_ast f : r1.out)
        again += std::string("(assert ") + Z3_ast_to_string(c.ctx, f) + ")";
    run_t r2(c.ctx, again, "bv-canonical-sums");
    ENSURE(r1.out.size() == r2.out.size());
    for (unsigned i = 0; i < r1.out.size(); ++i)
        ENSURE(Z3_is_eq_ast(c.ctx, r1.out[i], r2.out[i]));
}

// The QF_BV tactic with the step enabled: same result, and models of the input.
static void tst_qfbv() {
    // each case keeps a sum or a linear equality for the step: its variables occur
    // too often for solve-eqs
    struct { char const* text; Z3_lbool expected; } const cases[] = {
        { "(assert (= (bvsub (bvadd x y) z) #x05)) (assert (bvult (bvsub #x10 (bvadd x y)) z)) (assert (bvugt x #x20))"
          "(assert (bvult y z)) (assert (bvult z (bvmul x y)))", Z3_L_TRUE },
        { "(assert (= (bvsub (bvadd x y) z) #x05)) (assert (= ((_ extract 7 7) (bvsub #x10 (bvadd y x))) #b1))"
          "(assert (bvult x (bvmul y z))) (assert (bvult y (bvmul x z))) (assert (bvult z (bvmul x y)))", Z3_L_TRUE },
        { "(assert (= (bvadd ((_ zero_extend 4) u) ((_ zero_extend 4) v)) (bvadd x #x01))) (assert (bvult (bvadd u v) #x3))"
          "(assert (bvugt x #x0f)) (assert (bvult u (bvmul v v))) (assert (bvult v (bvmul u u))) (assert (bvult x (bvmul x x)))", Z3_L_FALSE },
        { "(assert (= (bvadd ((_ zero_extend 4) u) ((_ zero_extend 4) v)) (bvadd x #x13))) (assert (bvult (bvadd u v) #x3))"
          "(assert (bvult x #x10)) (assert (bvult u (bvmul v v))) (assert (bvult v (bvmul u u)))", Z3_L_FALSE },
        { "(assert (= (bvsub p q) (bvadd q #x000000000000000001))) (assert (bvugt q #x0000000000ffffffff))"
          "(assert (bvult p (bvmul q q))) (assert (bvult (bvmul p p) q))", Z3_L_TRUE },
    };
    ctx_t c;
    for (auto const& cs : cases) {
        std::string s = std::string(g_decls) + cs.text;
        Z3_ast_vector in = Z3_parse_smtlib2_string(c.ctx, s.c_str(), 0, nullptr, nullptr, 0, nullptr, nullptr);
        Z3_ast_vector_inc_ref(c.ctx, in);
        Z3_params p = Z3_mk_params(c.ctx);
        Z3_params_inc_ref(c.ctx, p);
        Z3_params_set_bool(c.ctx, p, Z3_mk_string_symbol(c.ctx, "qfbv.preamble.canonical_sums.enabled"), true);
        Z3_tactic base = Z3_mk_tactic(c.ctx, "qfbv");
        Z3_tactic_inc_ref(c.ctx, base);
        Z3_tactic t = Z3_tactic_using_params(c.ctx, base, p);
        Z3_tactic_inc_ref(c.ctx, t);
        Z3_solver sv = Z3_mk_solver_from_tactic(c.ctx, t);
        Z3_solver_inc_ref(c.ctx, sv);
        for (unsigned i = 0; i < Z3_ast_vector_size(c.ctx, in); ++i)
            Z3_solver_assert(c.ctx, sv, Z3_ast_vector_get(c.ctx, in, i));
        Z3_lbool r = Z3_solver_check(c.ctx, sv);
        ENSURE(r == cs.expected);
        if (r == Z3_L_TRUE) {
            Z3_model mdl = Z3_solver_get_model(c.ctx, sv);
            Z3_model_inc_ref(c.ctx, mdl);
            for (unsigned i = 0; i < Z3_ast_vector_size(c.ctx, in); ++i) {
                Z3_ast v = nullptr;
                ENSURE(Z3_model_eval(c.ctx, mdl, Z3_ast_vector_get(c.ctx, in, i), true, &v));
                ENSURE(Z3_get_bool_value(c.ctx, v) == Z3_L_TRUE);
            }
            Z3_model_dec_ref(c.ctx, mdl);
        }
        // the step ran
        Z3_stats st = Z3_solver_get_statistics(c.ctx, sv);
        Z3_stats_inc_ref(c.ctx, st);
        bool ran = false;
        for (unsigned i = 0; i < Z3_stats_size(c.ctx, st); ++i)
            ran |= strncmp(Z3_stats_get_key(c.ctx, st, i), "bv-canonical-", 13) == 0;
        if (!ran)
            std::cerr << Z3_stats_to_string(c.ctx, st) << "\n";
        Z3_stats_dec_ref(c.ctx, st);
        ENSURE(ran);
        Z3_solver_dec_ref(c.ctx, sv);
        Z3_tactic_dec_ref(c.ctx, t);
        Z3_tactic_dec_ref(c.ctx, base);
        Z3_params_dec_ref(c.ctx, p);
        Z3_ast_vector_dec_ref(c.ctx, in);
    }
}

// The size guard keeps the rewrite only if the bit-blasted linear part and its
// context have fewer gates, for the whole goal.
static void tst_size_guard() {
    ctx_t c;
    auto same = [&](run_t& r) {
        if (r.out.size() != Z3_ast_vector_size(c.ctx, r.in))
            return false;
        for (unsigned i = 0; i < r.out.size(); ++i)
            if (!Z3_is_eq_ast(c.ctx, r.out[i], Z3_ast_vector_get(c.ctx, r.in, i)))
                return false;
        return true;
    };
    auto same_out = [&](run_t& a, run_t& b) {
        if (a.out.size() != b.out.size())
            return false;
        for (unsigned i = 0; i < a.out.size(); ++i)
            if (!Z3_is_eq_ast(c.ctx, a.out[i], b.out[i]))
                return false;
        return true;
    };
    // accepted: the 4-bit sum and the low bits of the 8-bit sum of zero extensions
    // share one adder (40 gates before, 30 after)
    char const* accept =
        "(assert (= ((_ extract 3 0) (bvadd ((_ zero_extend 4) v) ((_ zero_extend 4) u) #x03)) #x7))"
        "(assert (bvult (bvadd u v) #x3))";
    {
        run_t on(c.ctx, accept, "bv-canonical-sums", true);
        run_t off(c.ctx, accept, "bv-canonical-sums", false);
        ENSURE(!same(on));
        ENSURE(same_out(on, off));
        ENSURE(share_chain(c.ctx, on.out, { "u", "v" }));
    }
    // rejected: (bvsub t z) negates z once, shared by the three differences; the
    // canonical form t + ~z + 1 adds the 1 in each of them (220 gates before, 246 after)
    char const* reject =
        "(assert (bvult (bvsub x z) w)) (assert (bvult (bvsub y z) w)) (assert (bvult (bvsub w z) x))";
    {
        run_t on(c.ctx, reject, "bv-canonical-sums", true);
        run_t off(c.ctx, reject, "bv-canonical-sums", false);
        ENSURE(same(on));
        ENSURE(!same(off));
    }
    // over the bound on the blasted bits: unchanged
    {
        run_t on(c.ctx, accept, "bv-canonical-sums", true, 10);
        ENSURE(same(on));
    }
}

// The guard leaves no trace in the manager: after a rejected rewrite, new terms
// get the ids they get without the step; after an accepted one, the ids they get
// without the guard. Ten new terms, so that a match of the first id by the reuse
// of freed ids does not hide a trace.
static void tst_size_guard_no_trace() {
    // the ids of new terms after applying t (the step with or without the guard,
    // or skip) to text, in a new context
    auto next_ids = [](char const* text, char const* t, bool guard) {
        ctx_t c;
        std::vector<unsigned> ids;
        {
            run_t r(c.ctx, text, t, guard);
            Z3_sort s = Z3_mk_bv_sort(c.ctx, 13);
            Z3_ast x = Z3_mk_const(c.ctx, Z3_mk_string_symbol(c.ctx, "fresh13"), s);
            ids.push_back(Z3_get_ast_id(c.ctx, x));
            for (int i = 0; i < 9; ++i) {
                x = Z3_mk_bvadd(c.ctx, x, Z3_mk_int(c.ctx, 100 + i, s));
                ids.push_back(Z3_get_ast_id(c.ctx, x));
            }
        }
        return ids;
    };
    auto same = [](char const* what, std::vector<unsigned> const& a, std::vector<unsigned> const& b) {
        if (a != b) {
            std::cerr << what << ": ids";
            for (unsigned i : a)
                std::cerr << " " << i;
            std::cerr << " after the guard,";
            for (unsigned i : b)
                std::cerr << " " << i;
            std::cerr << " without\n";
        }
        return a == b;
    };
    char const* reject =
        "(assert (bvult (bvsub x z) w)) (assert (bvult (bvsub y z) w)) (assert (bvult (bvsub w z) x))";
    char const* accept =
        "(assert (= ((_ extract 3 0) (bvadd ((_ zero_extend 4) v) ((_ zero_extend 4) u) #x03)) #x7))"
        "(assert (bvult (bvadd u v) #x3))";
    ENSURE(same("reject", next_ids(reject, "bv-canonical-sums", true), next_ids(reject, "skip", false)));
    ENSURE(same("accept", next_ids(accept, "bv-canonical-sums", true), next_ids(accept, "bv-canonical-sums", false)));
}

// With a resource limit too small for the guard, the step leaves the goal
// unchanged and does not fail; with a large one it rewrites. (Tactics applied
// through the API have no resource limit: the limit is set in an SMT-LIB script.)
static void tst_size_guard_rlimit() {
    auto run = [](unsigned rl, char const* tac) {
        ctx_t c;
        std::string s = "(set-option :rlimit " + std::to_string(rl) + ")"
            "(declare-const u (_ BitVec 4)) (declare-const v (_ BitVec 4))"
            "(assert (= ((_ extract 3 0) (bvadd ((_ zero_extend 4) v) ((_ zero_extend 4) u) #x03)) #x7))"
            "(assert (bvult (bvadd u v) #x3))"
            "(apply (then " + std::string(tac) + " (echo \"size \" num-exprs)) :print false)";
        return std::string(Z3_eval_smtlib2_string(c.ctx, s.c_str()));
    };
    std::string input = run(0, "skip"), rewritten = run(0, "bv-canonical-sums");
    ENSURE(input.find("size") != std::string::npos && input != rewritten);
    for (unsigned rl : { 1u, 20u, 50u, 200u }) {
        std::string out = run(rl, "bv-canonical-sums");
        if (out != input)
            std::cerr << "rlimit " << rl << ": " << out << "\n";
        ENSURE(out == input);
    }
}

void tst_bv_canonical_sums() {
    tst_equivalent();
    tst_one_bit();
    tst_coefficients();
    tst_bitwise_unchanged();
    tst_shared_chain();
    tst_width_order();
    tst_balanced();
    tst_fixed_point();
    tst_qfbv();
    tst_size_guard();
    tst_size_guard_no_trace();
    tst_size_guard_rlimit();
}
