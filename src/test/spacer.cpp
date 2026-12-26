#include "api/z3.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "muz/spacer/spacer_cluster.h"
#include "muz/spacer/spacer_global_generalizer.h"

static void tst_subsume_canceled() {
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util a(m);
    fp_params params;
    spacer::context ctx(params, m);
    func_decl_ref pred(m.mk_func_decl(symbol("p"), 0u, nullptr, m.mk_bool_sort()), m);
    spacer::pred_transformer pt(ctx, ctx.get_manager(), pred);
    spacer::lemma_global_generalizer generalizer(ctx);

    expr_ref x(m.mk_const("x", a.mk_int()), m);
    expr_ref y(m.mk_const("y", a.mk_int()), m);
    expr_ref v(m.mk_var(0, a.mk_int()), m);
    expr_ref lo(a.mk_le(x, v), m);
    expr_ref hi(a.mk_ge(y, v), m);
    expr_ref pattern(m.mk_and(lo, hi), m);
    spacer::normalize_order(pattern, pattern);
    spacer::lemma_cluster *cluster = pt.mk_cluster(pattern);
    spacer::pob_ref root = pt.mk_pob(nullptr, 2, 0, m.mk_true());
    spacer::lemma_ref last;
    for (unsigned i = 1; i <= 2; ++i) {
        expr_ref value(a.mk_int(i), m);
        expr_ref_vector cube(m);
        cube.push_back(a.mk_le(x, value));
        cube.push_back(a.mk_ge(y, value));
        expr_ref post(mk_and(cube), m);
        spacer::pob_ref n = pt.mk_pob(root.get(), 1, 1, post);
        last = alloc(spacer::lemma, n, cube, 1);
        ENSURE(cluster->add_lemma(last));
    }

    // Let preprocessing finish so the model search handles cancellation.
    bool canceled = false;
    for (unsigned budget = 1; budget <= 1000 && !canceled; ++budget) {
        scoped_rlimit limit(m.limit(), budget);
        try {
            generalizer(last);
            canceled = m.limit().is_canceled();
        }
        catch (z3_exception &) {
            ENSURE(m.limit().is_canceled());
        }
        ENSURE(!last->get_pob()->has_data());
        ENSURE(last->get_pob()->is_local_gen_enabled());
    }
    ENSURE(canceled);

    generalizer(last);
    ENSURE(last->get_pob()->has_data());
    ENSURE(last->get_pob()->get_data()->is_subsume());
}

// x = 1; while (x != 10) x++; assert(x < bound). The lemmas for this loop include a conjunction, which the
// simplification of the lemmas of a level splits.
static void tst_simplify_conjunction_lemma() {
    for (bool safe : { true, false }) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string input =
            "(set-logic HORN)\n"
            "(declare-fun inv ((_ BitVec 32)) Bool)\n"
            "(assert (forall ((x (_ BitVec 32))) (=> (= x #x00000001) (inv x))))\n"
            "(assert (forall ((x (_ BitVec 32)))"
            " (=> (and (inv x) (distinct x #x0000000a)) (inv (bvadd x #x00000001)))))\n";
        input += std::string("(assert (forall ((x (_ BitVec 32))) (=> (inv x) (bvult x ") +
            (safe ? "#x00000010" : "#x00000008") + "))))\n(check-sat)\n";
        std::string response = Z3_eval_smtlib2_string(ctx, input.c_str());
        ENSURE(response == (safe ? "sat\n" : "unsat\n"));
        Z3_del_context(ctx);
    }
}

void tst_spacer() {
    tst_subsume_canceled();
    tst_simplify_conjunction_lemma();
    ast_manager m(ast_config{PGM_ENABLED});
    reg_decl_plugins(m);
    arith_util a(m);
    fp_params params;
    spacer::context ctx(params, m);
    func_decl_ref pred(m.mk_func_decl(symbol("p"), 0u, nullptr, m.mk_bool_sort()), m);
    spacer::pred_transformer pt(ctx, ctx.get_manager(), pred);
    spacer::lemma_global_generalizer generalizer(ctx);

    expr_ref x(m.mk_const("x", a.mk_int()), m);
    expr_ref y(m.mk_const("y", a.mk_int()), m);
    expr_ref one(a.mk_int(1), m);
    expr_ref two(a.mk_int(2), m);
    expr_ref five(a.mk_int(5), m);
    expr_ref sum(a.mk_add(x, y), m);
    expr_ref post(a.mk_le(sum, five), m);
    expr_ref coefficient(m.mk_var(0, a.mk_int()), m);
    expr_ref pattern(a.mk_mul(coefficient, x), m);
    spacer::pob_ref n = pt.mk_pob(nullptr, 1, 0, post);
    n->set_concretize_pattern(pattern);
    n->set_concretize();
    n->set_gas(2);

    model_ref mdl;
    ENSURE(!generalizer.mk_concretize_pob(*n, mdl));
    ENSURE(n->post() == post);
    ENSURE(n->is_concretize_enabled());
    ENSURE(n->get_gas() == 2);

    mdl = alloc(model, m);
    mdl->register_decl(to_app(x)->get_decl(), one);
    mdl->register_decl(to_app(y)->get_decl(), two);
    spacer::pob_ref concrete = generalizer.mk_concretize_pob(*n, mdl);
    ENSURE(concrete);
    expr_ref_vector cube(m);
    flatten_and(concrete->post(), cube);
    expr_ref x_bound(a.mk_le(x, one), m);
    expr_ref y_bound(a.mk_le(y, two), m);
    ENSURE(cube.size() == 2);
    ENSURE(cube.contains(x_bound));
    ENSURE(cube.contains(y_bound));
    ENSURE(concrete->level() == n->level());
    ENSURE(concrete->depth() == n->depth());
    ENSURE(concrete->parent() == n->parent());

    mdl = nullptr;
    ENSURE(!generalizer.mk_concretize_pob(*n, mdl));

    datatype_util dt(m);
    func_decl_ref fst(m), snd(m), pair(m);
    sort_ref pair_sort = dt.mk_pair_datatype(a.mk_int(), a.mk_int(), fst, snd, pair);
    expr_ref lhs(m.mk_app(pair.get(), x, y), m);
    expr_ref rhs(m.mk_app(pair.get(), one, two), m);
    expr_ref_vector lemma_cube(m);
    lemma_cube.push_back(m.mk_not(m.mk_eq(lhs, rhs)));
    spacer::pob_ref blocked = pt.mk_pob(nullptr, 1, 0, lemma_cube.get(0));
    spacer::lemma_ref lem = alloc(spacer::lemma, blocked, lemma_cube, 1);
    ENSURE(m.is_and(lem->get_expr()));
    ENSURE(pt.add_lemma(lem.get()));
    ENSURE(pt.get_formulas(1) == lem->get_expr());
}
