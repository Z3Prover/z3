/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    sat_euf_stale_bool_var.cpp

Abstract:

    An expression can have two SAT variables. goal2sat makes a second Tseitin
    variable for a connective that it clausifies again, and with clause logging
    the replay after a pop attaches it. The floating-point solver attaches a new
    variable of an atom after a user pop. The e-node of the expression keeps its
    first variable: the second one can belong to a deeper scope, and the pop of
    that scope clears its expression and can delete it or reuse its number.
    Issue #12121.

--*/
#include "ast/reg_decl_plugins.h"
#include "ast/ast_util.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include "solver/solver.h"
#include "tactic/user_propagator_base.h"
#include "util/debug.h"
#include <iostream>
#include <sstream>

namespace {

    // A sat.euf solver, or a sat.smt solver, that takes SMT-LIB declarations and
    // assertions. With hints every clause is reported together with its proof hint,
    // which is what a proof log does, without writing a file.
    struct session {
        ast_manager        m;
        cmd_context        ctx;
        scoped_ptr<solver> s;
        unsigned           m_num_asserted = 0;
        unsigned           m_num_clauses = 0;
        user_propagator::on_clause_eh_t m_on_clause;

        static ast_manager& init(ast_manager& m) { reg_decl_plugins(m); return m; }

        session(bool hints, bool smt = false) : ctx(false, &init(m)) {
            params_ref p;
            p.set_bool(smt ? "smt" : "euf", true);
            s = mk_smt2_solver(m, p);
            m_on_clause = [this](void*, expr* hint, unsigned, unsigned const*, unsigned n, expr* const* literals) {
                ++m_num_clauses;
                // Building the hint dereferences null when a literal has no expression.
                for (unsigned i = 0; i < n; ++i)
                    ENSURE(literals[i] && m.is_bool(literals[i]));
                if (!hint || to_app(hint)->get_decl()->get_name() != "fpa")
                    return;
                // A floating-point axiom relates floating-point atoms and their bit-vector
                // encoding. It does not mention the Boolean constants of the input.
                for (unsigned i = 0; i < n; ++i) {
                    expr* atom = literals[i];
                    m.is_not(atom, atom);
                    ENSURE(!is_uninterp_const(atom) || to_app(atom)->get_decl()->get_name().str()[0] != 'q');
                }
            };
            if (hints)
                s->register_on_clause(nullptr, m_on_clause);
        }

        void add(char const* cmds) {
            std::istringstream is(cmds);
            ENSURE(parse_smt2_commands(ctx, is));
            auto const& fmls = ctx.assertions();
            for (; m_num_asserted < fmls.size(); ++m_num_asserted)
                s->assert_expr(fmls[m_num_asserted]);
        }
        void push() { s->push(); }
        void pop() { s->pop(1); }
        lbool check() { return s->check_sat(); }
    };

    // attach_lit reports a variable that is attached to an expression whose e-node
    // has another one. It is silent when that one is still registered for the expression.
    struct no_found_var {
        std::ostream&      m_old;
        std::ostringstream m_out;
        no_found_var() : m_old(verbose_stream()) { set_verbose_stream(m_out); }
        ~no_found_var() {
            set_verbose_stream(m_old);
            if (m_out.str().find("found var") != std::string::npos)
                std::cerr << m_out.str();
            ENSURE(m_out.str().find("found var") == std::string::npos);
        }
    };

    char const* fp_nan =
        "(declare-fun u () (_ BitVec 32))"
        "(assert (or (fp.isNaN ((_ to_fp 8 24) u))"
        "            (fp.isNaN (fp.add roundNearestTiesToEven (_ -zero 8 24) ((_ to_fp 8 24) u)))))";

    // The first pop propagates the fp.isNaN atoms, so the e-nodes of their bit-vector
    // encoding belong to the outermost scope. The scope of the quantifier clausifies
    // a conjunction of that encoding again and backtracks, which replays its variable.
    void fp_scope(session& s) {
        s.add(fp_nan);
        s.push();
        s.pop();
        s.push();
        s.add("(assert (exists ((x Bool)) x))");
        ENSURE(s.check() == l_true);
        s.pop();
    }

    void tst_pop(bool hints) {
        session s(hints);
        fp_scope(s);
        // The variable of the popped scope is deleted.
        ENSURE(s.check() == l_true);
        s.push();
        ENSURE(s.check() == l_true);
        s.pop();
        ENSURE(s.check() == l_true);
        ENSURE(!hints || s.m_num_clauses > 0);
    }

    void tst_reuse(bool hints, bool sign) {
        session s(hints);
        std::ostringstream decls, units;
        for (unsigned i = 0; i < 20; ++i) {
            decls << "(declare-fun q" << i << " () Bool)";
            units << "(assert " << (sign ? "(not q" : "(or q") << i << "))";
        }
        s.add(decls.str().c_str());
        fp_scope(s);
        // The numbers of the variables of the popped scope are used for q0, q1, ...
        s.push();
        s.add(units.str().c_str());
        ENSURE(s.check() == l_true);
        s.pop();
        ENSURE(s.check() == l_true);
    }

    // No push or pop: a backtrack clears the expression of the second variable, the SAT
    // solver keeps the variable, and the replay internalizes other expressions before
    // it registers that variable again. The case relies on the search backtracking
    // over the level of the second variable; it passes without testing this if the
    // search takes another path.
    void tst_search(bool hints) {
        session s(hints);
        s.add("(declare-fun s () (_ BitVec 4))"
              "(declare-fun t () (_ BitVec 4))"
              "(assert (or (and (not (exists ((x (_ BitVec 4))) (= (bvmul x s) t))) (= (bvand (bvor (bvneg s) s) t) t))"
              "            (and (not (exists ((x (_ BitVec 4))) (= (bvshl x s) t))) (= (bvshl (bvlshr t s) s) #x0))))");
        ENSURE(s.check() == l_true);
    }

    // The second variable of a conjunction is still registered when it is attached
    // again: this is the early return of attach_lit, with its diagnostic and assertion.
    void tst_registered(bool hints) {
        session s(hints);
        no_found_var _check;
        s.add("(declare-fun p ((_ BitVec 4)) Bool)"
              "(declare-fun h (Bool) (_ BitVec 4))"
              "(declare-const a (_ BitVec 4))"
              "(declare-const b (_ BitVec 4))"
              "(declare-const u Bool)"
              "(assert (forall ((x (_ BitVec 4))) (ite u (= (ite (p (h (bvsle b x))) b #x0) b) (= x b))))"
              "(assert (bvult (h (= (bvlshr a b) b)) b))");
        ENSURE(s.check() == l_true);
    }

    // No clause logging is needed for a second variable: the floating-point solver
    // attaches a new variable of fp.lt after the pop. Without the change this fails
    // only the assertion of attach_lit, in a debug build.
    void tst_fpa(bool hints) {
        session s(hints);
        s.add("(declare-fun p0 () Bool)"
              "(declare-fun p1 () Bool)"
              "(declare-fun a0 () (_ BitVec 4))"
              "(declare-fun a1 () (_ BitVec 4))"
              "(declare-fun a2 () (_ BitVec 4))"
              "(declare-fun g (Bool) (_ BitVec 4))"
              "(declare-fun h ((_ BitVec 4) Bool) Bool)"
              "(declare-fun k (Bool Bool) Bool)"
              "(declare-fun u () (_ BitVec 8))");
        ENSURE(s.check() == l_true);
        s.add("(assert (or (and (not (forall ((x (_ BitVec 4))) (=> (k ((_ bit2bool 3) a0) (bvslt a1 a2)) (bvslt a0 (g (= x a1))))))"
              "                 (and (= a1 (_ bv10 4)) (bvult a1 a0)))"
              "            (and (not (exists ((x (_ BitVec 4))) (or (bvule (g (h x (bvult x x))) (g (h x (h x p1))))"
              "                                                     (fp.lt ((_ to_fp 3 5) u) ((_ to_fp 3 5) u)))))"
              "                 (= p1 p0))))");
        ENSURE(s.check() == l_true);
        s.push();
        s.pop();
        ENSURE(s.check() == l_true);
    }

    // The sat.smt solver shares the defect: the variable of the popped scope is deleted.
    void tst_smt(bool hints) {
        session s(hints, true);
        s.add("(declare-fun p1 () Bool)"
              "(declare-fun p3 () Bool)"
              "(declare-fun a0 () (_ BitVec 3))"
              "(declare-fun a1 () (_ BitVec 3))"
              "(declare-fun u () (_ BitVec 8))");
        s.push();
        s.add("(assert (= (and p1 (and (fp.isNegative ((_ to_fp 3 5) u)) p3)) p3))");
        ENSURE(s.check() == l_true);
        s.push();
        s.add("(assert (= (or (bvslt a1 a0) (= a0 a1))"
              "           (and ((_ bit2bool 0) a1) (fp.isNegative (fp.add roundNearestTiesToEven ((_ to_fp 3 5) u) ((_ to_fp 3 5) u))))))");
        ENSURE(s.check() == l_true);
        s.pop();
        ENSURE(s.check() == l_true);
    }
}

void tst_sat_euf_stale_bool_var() {
    for (bool hints : { true, false }) {
        tst_pop(hints);
        tst_reuse(hints, true);
        tst_reuse(hints, false);
        tst_search(hints);
        tst_registered(hints);
        tst_fpa(hints);
        tst_smt(hints);
    }
}
