
#include "ast/sls/sls_bv_eval.h"
#include "ast/sls/sls_bv_terms.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/reg_decl_plugins.h"
#include "ast/ast_pp.h"
#include "ast/for_each_expr.h"
#include "sat/smt/sls_solver.h"
#include "sat/smt/euf_solver.h"
#include "api/z3.h"
#include <string>

namespace bv {

    class my_sat_solver_context : public sls::sat_solver_context {
        vector<sat::clause_info> m_clauses;
        indexed_uint_set s;
        reslimit m_limit;
    public:
        my_sat_solver_context() {}

        vector<sat::clause_info> const& clauses() const override { return m_clauses; }
        sat::clause_info const& get_clause(unsigned idx) const override { return m_clauses[idx]; }
        ptr_iterator<unsigned> get_use_list(sat::literal lit) override { return ptr_iterator<unsigned>(nullptr, nullptr); }
        void flip(sat::bool_var v) override {  }
        sat::bool_var external_flip() override { return sat::null_bool_var; }
        double reward(sat::bool_var v) override { return 0; }
        double get_weigth(unsigned clause_idx) override { return 0; }
        bool is_true(sat::literal lit) override { return true; }
        bool try_rotate(sat::bool_var v, sat::bool_var_set& rotated, unsigned& bound) override { return false; }
        unsigned num_vars() const override { return 0; }
        indexed_uint_set const& unsat() const override { return s; }
        indexed_uint_set const& unsat_vars() const override { return s; }
        void shift_weights() override {}
        void on_model(model_ref& mdl) override {}
        unsigned num_external_in_unsat_vars() const override { return 0; }
        sat::bool_var add_var() override { return sat::null_bool_var;}
        void add_clause(unsigned n, sat::literal const* lits) override {}
        //        void collect_statistics(statistics& st) const override {}
        // void reset_statistics() override {}
        void force_restart() override {}
        std::ostream& display(std::ostream& out)  override { return out; }
        reslimit& rlimit() override { return m_limit; }
        uint64_t timestamp(sat::bool_var v) override { return 0; }
    };

    class sls_test {
        ast_manager& m;
        bv_util bv;

    public:
        sls_test(ast_manager& m):
            m(m),
            bv(m)
        {}

        void check_eval(expr* a, expr* b, unsigned j) {
            auto es = create_exprs(a, b, j);
            for (expr* e : es)
                check_eval(e);
        }

        void check_eval(expr* e) {
            std::function<bool(expr*, unsigned)> value = [](expr*, unsigned) {
                return false;
            };
            expr_ref_vector es(m);
            bv_util bv(m);
            es.push_back(e);

            my_sat_solver_context solver;
            sls::context ctx(m, solver);
            sls::bv_terms terms(ctx);
            sls::bv_eval ev(terms, ctx);
            for (auto e : subterms_postorder::all(es)) 
                ev.register_term(e);            
            ev.init();
            th_rewriter rw(m);
            expr_ref r(e, m);
            rw(r);

            if (bv.is_bv(e)) {
                auto const& val = ev.wval(e);
                rational n1, n2;

                n1 = val.get_value();

                VERIFY(bv.is_numeral(r, n2));
                if (n1 != n2) {
                    verbose_stream() << mk_pp(e, m) << " computed value " << val << "\n";
                    verbose_stream() << "should be " << n2 << "\n";
                }
                ENSURE(n1 == n2);
                VERIFY(n1 == n2);
            }
            else if (m.is_bool(e)) {
                auto val1 = ev.bval1(to_app(e));
                auto val2 = m.is_true(r);
                if (val1 != val2) {
                    verbose_stream() << mk_pp(e, m) << " computed value " << val1 
                        << " at odds with definition " << val2 << "\n";
                }
                ENSURE(val1 == val2);
                VERIFY(val1 == val2);
            }
        }

        expr_ref_vector create_exprs(expr* a, expr* b, unsigned j) {
            expr_ref_vector result(m);
            result.push_back(bv.mk_bv_add(a, b))
                .push_back(bv.mk_bv_mul(a, b))
                .push_back(bv.mk_bv_sub(a, b))
                .push_back(bv.mk_bv_udiv(a, b))
                .push_back(bv.mk_bv_sdiv(a, b))
                .push_back(bv.mk_bv_srem(a, b))
                .push_back(bv.mk_bv_urem(a, b))
                .push_back(bv.mk_bv_smod(a, b))
                .push_back(bv.mk_bv_shl(a, b))
                .push_back(bv.mk_bv_ashr(a, b))
                .push_back(bv.mk_bv_lshr(a, b))
                .push_back(bv.mk_bv_and(a, b))
                .push_back(bv.mk_bv_or(a, b))
                .push_back(bv.mk_bv_xor(a, b))
                .push_back(bv.mk_bv_neg(a))
                .push_back(bv.mk_bv_not(a))
                .push_back(bv.mk_bvumul_ovfl(a, b))
                .push_back(bv.mk_bvumul_no_ovfl(a, b))
                .push_back(bv.mk_zero_extend(3, a))
                .push_back(bv.mk_sign_extend(3, a))
                .push_back(bv.mk_ule(a, b))
                .push_back(bv.mk_sle(a, b))
                .push_back(bv.mk_concat(a, b))
                .push_back(bv.mk_extract(4, 2, a))
                .push_back(bv.mk_bvuadd_ovfl(a, b))
                .push_back(bv.mk_bv_rotate_left(a, j))
                .push_back(bv.mk_bv_rotate_right(a, j))
                .push_back(bv.mk_bv_rotate_left(a, b))
                .push_back(bv.mk_bv_rotate_right(a, b))
    //            .push_back(bv.mk_bvsadd_ovfl(a, b))
    //            .push_back(bv.mk_bvneg_ovfl(a))
    //            .push_back(bv.mk_bvsmul_no_ovfl(a, b))
    //            .push_back(bv.mk_bvsmul_no_udfl(a, b))
    //            .push_back(bv.mk_bvsmul_ovfl(a, b))
    //            .push_back(bv.mk_bvsdiv_ovfl(a, b))
                ;
            return result;
        }


        // e = op(a, b), 
        // update value of a to "random"
        // repair a based on computed values.
        void check_repair(expr* a, expr* b, unsigned j) {
            expr_ref x(m.mk_const("x", bv.mk_sort(bv.get_bv_size(a))), m);
            expr_ref y(m.mk_const("y", bv.mk_sort(bv.get_bv_size(b))), m);
            auto es1 = create_exprs(a, b, j);
            auto es2 = create_exprs(x, b, j);
            auto es3 = create_exprs(a, y, j);
            for (unsigned i = 0; i < es1.size(); ++i) {                
                auto e1 = es1.get(i);
                auto e2 = es2.get(i);
                auto e3 = es3.get(i);
                if (bv.is_bv_sdiv(e1))
                    continue;
                if (bv.is_bv_srem(e1))
                    continue;
                if (bv.is_bv_smod(e1))
                    continue;
                if (is_app_of(e1, bv.get_fid(), OP_BUADD_OVFL))
                    continue;
                check_repair_idx(e1, e2, 0, x);
                if (is_app(e1) && to_app(e1)->get_num_args() == 2)
                    check_repair_idx(e1, e3, 1, y);
            }
        }

        random_gen rand;

        void check_repair_idx(expr* e1, expr* e2, unsigned idx, expr* x) {            
            std::function<bool(expr*, unsigned)> value = [&](expr*, unsigned) {
                return rand() % 2 == 0;
                };
            expr_ref_vector es(m);
            bv_util bv(m);
            th_rewriter rw(m);
            expr_ref r(e1, m);
            rw(r);
            es.push_back(m.is_false(r) ? m.mk_not(e1) : e1);
            es.push_back(m.is_false(r) ? m.mk_not(e2) : e2);

            my_sat_solver_context solver;
            sls::context ctx(m, solver);
            sls::bv_terms terms(ctx);
            sls::bv_eval ev(terms, ctx);
            for (auto e : subterms_postorder::all(es))
                ev.register_term(e);
            ev.init();

            if (m.is_bool(e1)) {
                ENSURE(m.is_true(r) || m.is_false(r));
                auto val = m.is_true(r);
                auto val2 = ev.bval1(to_app(e2));
                if (val != val2) {
                    ev.set(e2, val);
                    auto rep1 = ev.repair_down(to_app(e2), idx);
                    if (!rep1) {
                        verbose_stream() << "Not repaired " << mk_pp(e1, m) << " " << mk_pp(e2, m) << " r: " << r << "\n";
                    }
                    auto val3 = ev.bval0(e2);
                    if (val3 != val) {
                        verbose_stream() << "Repaired but not corrected " << mk_pp(e2, m) << "\n";
                        ev.display(std::cout);
                        exit(0);
                    }
                    //ENSURE(rep1);
                }
            }
            if (bv.is_bv(e1)) {
                auto& val1 = ev.wval(e1);
                auto& val2 = ev.wval(e2);
                if (!val1.eq(val2)) {
                    val2.set(val1.bits());
                    auto rep2 = ev.repair_down(to_app(e2), idx);
                    if (!rep2) {
                        verbose_stream() << "Not repaired " << mk_pp(e2, m) << "\n";
                    }                    
                    auto val3 = ev.wval(e2);
                    verbose_stream() << val3 << "\n";
                    VERIFY(val3.commit_eval_check_tabu());
                    if (!val3.eq(val1)) {
                        verbose_stream() << "Repaired but not corrected " << mk_pp(e2, m) << "\n";
                    }
                    //ENSURE(rep2);
                }
            }
        }

        // todo: 
        void test_fixed() {

        }
    };
}

#ifndef SINGLE_THREAD
class test_sat_internalizer : public sat::sat_internalizer {
public:
    bool is_bool_op(expr* e) const override { return false; }
    sat::literal internalize(expr* e) override { return sat::null_literal; }
    sat::bool_var to_bool_var(expr* e) override { return sat::null_bool_var; }
    sat::bool_var add_bool_var(expr* e) override { return sat::null_bool_var; }
    sat::literal get_cached(app* t) const override { return sat::null_literal; }
    bool is_cached(app* t, sat::literal l) const override { return false; }
    void cache(app* t, sat::literal l) override {}
    void uncache(sat::literal l) override {}
    void push() override {}
    void pop(unsigned n) override {}
    void set_expr2var_replay(obj_map<expr, sat::bool_var>* r) override {}
};

static void test_best_phase() {
    ast_manager m;
    reg_decl_plugins(m);
    test_sat_internalizer si;
    params_ref p;
    reslimit r;
    sat::solver sat(p, r);
    auto* ctx = alloc(euf::solver, m, si);
    sat.set_extension(ctx);
    sls::solver sls(*ctx);
    sat::bool_var v = sat.mk_var();

    VERIFY(!sls.get_best_phase(v));
    sat.set_best_phase(v, true);
    VERIFY(sls.get_best_phase(v));
    sat.set_best_phase(v, false);
    VERIFY(!sls.get_best_phase(v));

    sat.set_has_new_best_phase(true);
    sls.set_has_new_best_phase(false);
    VERIFY(!sat.has_new_best_phase());
}
#endif


[[maybe_unused]] static void test_eval1() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);

    expr_ref e(m);

    bv::sls_test validator(m);

    unsigned k = 0;
    unsigned bw = 6;
    for (unsigned i = 0; i < 1ul << bw; ++i) {
        expr_ref a(bv.mk_numeral(rational(i), bw), m);
        for (unsigned j = 0; j < 1ul << bw; ++j) {
            expr_ref b(bv.mk_numeral(rational(j), bw), m);
            ++k;
            if (k % 1000 == 0)
                verbose_stream() << "tests " << k << "\n";
            validator.check_eval(a, b, j);
        }
    }
}

[[maybe_unused]] static void test_repair1() {
    ast_manager m;
    reg_decl_plugins(m);
    bv_util bv(m);
    expr_ref e(m);
    bv::sls_test validator(m);

    unsigned k = 0;
    unsigned bw = 6;
    for (unsigned i = 0; i < 1ul << bw; ++i) {
        expr_ref a(bv.mk_numeral(rational(i), bw), m);
        for (unsigned j = 0; j < 1ul << bw; ++j) {
            expr_ref b(bv.mk_numeral(rational(j), bw), m);
            ++k;
            if (k % 1000 == 0)
                verbose_stream() << "tests " << k << "\n";
            validator.check_repair(a, b, j);
        }
    }
}

// sls.restart_base=0 used to crash with SIGFPE (modulo by the restart interval)
static void test_restart_base_zero() {
    char const* bv =
        "(set-option :sls.restart_base 0)\n"
        "(set-option :timeout 10000)\n"
        "(declare-const a (_ BitVec 8))\n"
        "(declare-const b (_ BitVec 8))\n"
        "(assert (= (bvmul a b) #x0f))\n"
        "(assert (bvugt a #x01))\n";
    char const* nia =
        "(set-option :sls.restart_base 0)\n"
        "(set-option :timeout 10000)\n"
        "(declare-const x Int)\n"
        "(declare-const y Int)\n"
        "(assert (= (* x y) 391))\n"
        "(assert (> x 1))\n"
        "(assert (> y 1))\n";
    std::pair<char const*, char const*> cases[] = {
        { bv, "(check-sat-using qfbv-sls)\n" },
        { bv, "(check-sat-using sls-smt)\n" },
        { nia, "(check-sat-using sls-smt)\n" },
    };
    for (auto const& [decls, check] : cases) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string spec = std::string(decls) + check;
        std::string response = Z3_eval_smtlib2_string(ctx, spec.c_str());
        // qfbv-sls prints its statistics before the result
        bool ok = response.find("error") == std::string::npos &&
                  (response.find("sat\n") != std::string::npos || response.find("unknown\n") != std::string::npos);
        if (!ok)
            std::cout << check << response << "\n";
        ENSURE(ok);
        Z3_del_context(ctx);
    }
}

static void test_smt_sls_assumptions() {
    struct test_case {
        char const* assumption;
        char const* check;
    };
    for (auto const& test : {
             test_case{"p", "(check-sat-assuming (p))"},
             test_case{"(not p)", "(check-sat-assuming ((not p)))"},
             test_case{"(or p q)", "(check-sat-assuming ((or p q)))"},
             test_case{nullptr, "(check-sat)"}
         }) {
        for (bool satisfiable : {false, true}) {
            Z3_context ctx = Z3_mk_context(nullptr);
            std::string spec =
                "(set-option :smt.sls.enable true)"
                "(set-option :timeout 2000)"
                "(set-option :produce-unsat-cores true)"
                "(declare-const p Bool)(declare-const q Bool)"
                "(declare-const x Int)(declare-const y Int)";
            std::string equation = satisfiable ?
                "(= (* x x) (+ 1 (* 5 y)))" :
                "(= (* x x) (+ 2 (* 5 y)))";
            if (test.assumption)
                spec += "(assert (=> " + std::string(test.assumption) + " " + equation + "))";
            else
                spec += "(assert (! " + equation + " :named a))";
            spec += test.check;
            if (satisfiable) {
                spec += "(get-value (";
                if (test.assumption)
                    spec += std::string(test.assumption) + " ";
                spec += equation + "))";
            }
            std::string response = Z3_eval_smtlib2_string(ctx, spec.c_str());
            Z3_del_context(ctx);
            // Squares are never 2 modulo 5; an incomplete solver may return unknown.
            bool ok = satisfiable ?
                response.starts_with("sat\n") &&
                    response.find("false") == std::string::npos &&
                    response.find("error") == std::string::npos :
                response == "unsat\n" || response == "unknown\n";
            if (!ok)
                std::cout << spec << "\n" << response << "\n";
            ENSURE(ok);
        }
    }
}

static void test_sls_overflow_and_strings() {
    char const* bv_decls =
        "(declare-const x (_ BitVec 4))"
        "(declare-const y (_ BitVec 4))";
    char const* str_int =
        "(declare-const s String)"
        "(declare-const i Int)"
        "(assert (str.contains s \"1\"))";
    struct test_case {
        char const* declarations;
        char const* assertion;
        char const* tactic;
    };
    for (auto const& test : {
             test_case{bv_decls, "(assert (bvsmulo x y))", "sls-smt"},
             test_case{bv_decls, "(assert (bvsmulo x y))", "qfbv-sls"},
             test_case{bv_decls, "(assert (bvumulo x y))", "qfbv-sls"},
             test_case{str_int, "(assert (= s (str.from_int i)))", "sls-smt"},
             test_case{str_int, "(assert (= s (str.from_code i)))", "sls-smt"},
             test_case{"(declare-const s1 String)(declare-const s2 String)",
                       "(assert (str.< s1 s2))(assert (str.contains s1 \"a\"))", "sls-smt"},
             test_case{"(declare-const s1 String)(declare-const s2 String)"
                       "(assert (= (str.len s1) 1))(assert (= (str.len s2) 1))",
                       "(assert (str.< s1 s2))(assert (str.contains s1 \"a\"))", "sls-smt"},
         }) {
        Z3_context ctx = Z3_mk_context(nullptr);
        std::string spec = "(set-option :rlimit 50000)(set-option :model_validate true)";
        spec += test.declarations;
        spec += test.assertion;
        spec += "(check-sat-using ";
        spec += test.tactic;
        spec += ")";
        std::string response = Z3_eval_smtlib2_string(ctx, spec.c_str());
        Z3_del_context(ctx);
        bool ok = response.find("error") == std::string::npos &&
                  (response == "sat\n" || response.ends_with("\nsat\n"));
        if (!ok)
            std::cout << spec << "\n" << response << "\n";
        ENSURE(ok);
    }

    ast_manager m;
    reg_decl_plugins(m);
    bv_util util(m);
    bv::sls_test validator(m);
    for (unsigned width : { 1u, 4u, 65u }) {
        rational half = rational::power_of_two(width - 1);
        expr_ref min(util.mk_numeral(half, width), m);
        expr_ref max(util.mk_numeral(half - 1, width), m);
        expr_ref neg1(util.mk_numeral(2 * half - 1, width), m);
        validator.check_eval(util.mk_bvsmul_no_ovfl(min, neg1));
        validator.check_eval(util.mk_bvsmul_no_udfl(min, max));
        validator.check_eval(util.mk_bvsmul_ovfl(min, neg1));
        validator.check_eval(util.mk_bvsmul_ovfl(max, max));
    }
}

void tst_sls_test() {
#ifndef SINGLE_THREAD
    test_best_phase();
#endif
    test_restart_base_zero();
    test_smt_sls_assumptions();
    test_sls_overflow_and_strings();
    //test_eval1();
    //test_repair1();

}
