#include "ast/arena/arena_rewriter.h"
#include "ast/bv_decl_plugin.h"
#include "ast/reg_decl_plugins.h"
#include "util/memory_manager.h"

int main() {
    memory::initialize(0);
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
