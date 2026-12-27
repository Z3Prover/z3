#include "ast/arena/arena_rewriter.h"
#include "ast/bv_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "util/memory_manager.h"

int main() {
    memory::initialize(0);
    {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        expr_ref p(m.mk_const(symbol("p"), m.mk_bool_sort()), m), truth(m.mk_true(), m);
        expr_ref source(m.mk_and(p, truth), m), result(m);
        proof_ref pr(m);
        arena::app_rewriter rw(m, [](app*, expr_ref&, proof_ref&) { return false; });
        rw(source, result, pr);
        ENSURE(result == source && pr && m.get_fact(pr) == m.mk_eq(source, source));
    }
    {
        ast_manager m(ast_config{PGM_ENABLED});
        reg_decl_plugins(m);
        bv_util bv(m);
        expr_ref x(m.mk_const(symbol("x"), bv.mk_sort(8)), m);
        expr_ref zero(bv.mk_numeral(rational(0), 8), m);
        expr_ref source(bv.mk_bv_add(x, zero), m), result(m);
        proof_ref pr(m);
        arena::arena_rewriter rw(m);
        rw(source, result, pr);
        ENSURE(result == x && pr && m.get_fact(pr) == m.mk_eq(source, result));
        ENSURE(rw.get_num_steps() > 0);
    }
    memory::finalize();
    return 0;
}
