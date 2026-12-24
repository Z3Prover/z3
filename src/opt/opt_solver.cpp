/*++
Copyright (c) 2013 Microsoft Corporation

Module Name:

    opt_solver.cpp

Abstract:

    Wraps smt::kernel as a solver for optimization

Author:

    Anh-Dung Phan (t-anphan) 2013-10-16

Notes:

    Based directly on smt_solver.
   
--*/
#include <typeinfo>
#include <cstring>
#include "ast/reg_decl_plugins.h"
#include "opt/opt_solver.h"
#include "smt/smt_context.h"
#include "smt/theory_arith.h"
#include "smt/theory_diff_logic.h"
#include "smt/theory_dense_diff_logic.h"
#include "smt/theory_pb.h"
#include "smt/theory_lra.h"
#include "ast/ast_pp.h"
#include "ast/ast_smt_pp.h"
#include "ast/pp_params.hpp"
#include "opt/opt_params.hpp"
#include "model/model_smt2_pp.h"
#include "util/stopwatch.h"
#include "util/util.h"

namespace opt {

    opt_solver::opt_solver(ast_manager & mgr, params_ref const & p, 
                           generic_model_converter& fm):
        solver_na2as(mgr),
        m_params(p),
        m_context(mgr, m_params),
        m(mgr),
        m_fm(fm),
        m_objective_terms(m),
        m_dump_benchmarks(false),
        m_first(true),
        m_was_unknown(false),
        m_dual_bound_rlimit(opt_params(p).optsmt_dual_bound_rlimit()) {
        solver::updt_params(p);
        m_params.updt_params(p);
        if (m_params.m_case_split_strategy == CS_ACTIVITY_DELAY_NEW) {            
            m_params.m_relevancy_lvl = 0;
        }
        m_params.m_arith_auto_config_simplex = true;
        m_params.m_threads = 1; // need to interact with the solver that created model so can't have threads
        // m_params.m_auto_config = false;
    }

    unsigned opt_solver::m_dump_count = 0;

    void opt_solver::updt_params(params_ref const & _p) {
        opt_params p(_p);
        m_dump_benchmarks = p.dump_benchmarks();
        m_dual_bound_rlimit = p.optsmt_dual_bound_rlimit();
        m_params.updt_params(_p);
        m_context.updt_params(_p);
        m_params.m_arith_auto_config_simplex = true;
    }

    solver* opt_solver::translate(ast_manager& m, params_ref const& p) {
        UNREACHABLE();
        return nullptr;
    }

    void opt_solver::collect_param_descrs(param_descrs & r) {
        m_context.collect_param_descrs(r);
    }
    
    void opt_solver::collect_statistics_core(statistics & st) const {        
        m_context.collect_statistics(st);
        st.update("opt-dual-bound-checks", m_dual_bound_checks);
        st.update("opt-dual-bound-refutations", m_dual_bound_refutations);
    }
    
    void opt_solver::assert_expr_core(expr * t) {
        m_model = nullptr;
        if (has_quantifiers(t)) {
            m_params.m_relevancy_lvl = 2;
        }
        m_context.assert_expr(t);
    }
    
    void opt_solver::push_core() {
        m_context.push();
    }
    
    void opt_solver::pop_core(unsigned n) {
        m_context.pop(n);
    }

    void opt_solver::set_logic(symbol const& logic) {
        m_logic = logic;
        m_context.set_logic(logic);
    }

    void opt_solver::ensure_pb() {
        smt::theory_id th_id = m.get_family_id("pb");
        smt::theory* th = get_context().get_theory(th_id);               
        if (!th) {
            get_context().register_plugin(alloc(smt::theory_pb, get_context()));
        }
    }

    smt::theory_opt& opt_solver::get_optimizer() {
        smt::context& ctx = m_context.get_context();                        
        smt::theory_id arith_id = m_context.m().get_family_id("arith");     
        smt::theory* arith_theory = ctx.get_theory(arith_id);
        
        if (!arith_theory) {
            ctx.register_plugin(alloc(smt::theory_mi_arith, ctx));
            arith_theory = ctx.get_theory(arith_id);
            SASSERT(arith_theory);
        }
        if (typeid(smt::theory_mi_arith) == typeid(*arith_theory)) {        
            return dynamic_cast<smt::theory_mi_arith&>(*arith_theory); 
        }                                                                   
        else if (typeid(smt::theory_i_arith) == typeid(*arith_theory)) {   
            return dynamic_cast<smt::theory_i_arith&>(*arith_theory); 
        }
        else if (typeid(smt::theory_inf_arith) == typeid(*arith_theory)) {   
            return dynamic_cast<smt::theory_inf_arith&>(*arith_theory); 
        }
        else if (typeid(smt::theory_rdl&) == typeid(*arith_theory)) {   
            return dynamic_cast<smt::theory_rdl&>(*arith_theory); 
        }
        else if (typeid(smt::theory_idl&) == typeid(*arith_theory)) {   
            return dynamic_cast<smt::theory_idl&>(*arith_theory); 
        }
        else if (typeid(smt::theory_dense_mi&) == typeid(*arith_theory)) {   
            return dynamic_cast<smt::theory_dense_mi&>(*arith_theory); 
        }
        else if (typeid(smt::theory_dense_i&) == typeid(*arith_theory)) {   
            return dynamic_cast<smt::theory_dense_i&>(*arith_theory); 
        }
        else if (typeid(smt::theory_dense_smi&) == typeid(*arith_theory)) {   
            return dynamic_cast<smt::theory_dense_smi&>(*arith_theory); 
        }
        else if (typeid(smt::theory_dense_si&) == typeid(*arith_theory)) {   
            return dynamic_cast<smt::theory_dense_si&>(*arith_theory); 
        }
        else if (typeid(smt::theory_lra&) == typeid(*arith_theory)) {
            return dynamic_cast<smt::theory_lra&>(*arith_theory); 
        }
        else {
            UNREACHABLE();
            return dynamic_cast<smt::theory_mi_arith&>(*arith_theory); 
        }
    }

    bool opt_solver::dump_benchmarks() {
        return m_dump_benchmarks;
    }

    lbool opt_solver::check_sat_core2(unsigned num_assumptions, expr * const * assumptions) {
        TRACE(opt_verbose, {
            tout << "context size: " << m_context.size() << "\n";            
            for (unsigned i = 0; i < m_context.size(); ++i) {
                tout << mk_pp(m_context.get_formula(i), m_context.m()) << "\n";
            }
        });
        stopwatch w;
        if (dump_benchmarks()) {
            w.start();
            std::stringstream file_name;
            file_name << "opt_solver" << ++m_dump_count << ".smt2";
            std::ofstream buffer(file_name.str());
            to_smt2_benchmark(buffer, num_assumptions, assumptions, "opt_solver");
            buffer.close();
            IF_VERBOSE(1, verbose_stream() << "(created benchmark: " << file_name.str() << "...";
                       verbose_stream().flush(););
        }
        lbool r;
        m_model = nullptr;
        if (m_first && num_assumptions == 0 && m_context.get_scope_level() == 0) {
            r = m_context.setup_and_check();
        }
        else {
            r = m_context.check(num_assumptions, assumptions);
        }
        r = adjust_result(r);
        if (r == l_true) {
            m_context.get_model(m_model);
            if (m_objective_models.size() == 1)
                m_objective_models.set(0, m_model.get());
        }
        m_first = false;
        if (dump_benchmarks()) {
            w.stop();
            IF_VERBOSE(1, verbose_stream() << ".. " << r << " " << std::fixed << w.get_seconds() << ")\n";);
        }
        return r;
    }

    bool opt_solver::maximize_objectives1(expr_ref_vector& blockers, unsigned num_assumptions, expr* const* assumptions) {
        // Save the baseline model before any push/pop corrupts LP state.
        // Push/pop isolates SMT assertions but does not restore LP column
        // values, so maximize may return stale values for non-linear
        // objectives like mod.  The baseline model serves as a floor.
        model_ref baseline_model;
        m_context.get_model(baseline_model);

        for (unsigned i = 0; i < m_objective_vars.size(); ++i) {
            expr_ref blocker(m);
            if (!maximize_objective_isolated(i, baseline_model, blocker, num_assumptions, assumptions))
                return false;
            blockers.push_back(blocker);
        }
        return true;
    }

    // Maximize objective[i] inside a push/pop scope so that bounds from
    // one objective do not leak into subsequent ones, fixes #7677.
    // baseline_model is the satisfying model obtained before optimization
    // and guards against LP state corruption for non-linear objectives
    // like mod, fixes #9012.
    bool opt_solver::maximize_objective_isolated(unsigned i, model_ref& baseline_model, expr_ref& blocker,
                                                  unsigned num_assumptions, expr* const* assumptions) {
        inf_eps val;
        model_ref mdl;
        {
            m_context.push();
            // Keep internal scopes separate from the public assumption stack.
            on_scope_exit pop([&] { m_context.pop(1); });

            // push() backtracks the satisfying assignment. Recheck with the
            // assumptions asserted in this scope so nested validation sees them too.
            for (expr* assumption : m_assumptions)
                m_context.assert_expr(assumption);
            for (unsigned j = 0; j < num_assumptions; ++j)
                m_context.assert_expr(assumptions[j]);
            if (adjust_result(m_context.check(0, nullptr)) != l_true)
                return false;

            if (!maximize_objective(i, blocker).bound_valid)
                return false;

            // Save results before popping
            val = m_objective_values[i];
            if (m_objective_models[i])
                mdl = m_objective_models[i];
        }

        // Restore the computed values after pop
        m_objective_values[i] = val;
        if (mdl)
            m_objective_models.set(i, mdl.get());

        // The baseline model may witness a greater value than the LP
        // optimizer returned, e.g. for non-linear objectives like mod
        // where the LP relaxation overshoots and restore_x falls back
        // to a stale assignment: use the model value as the floor value.
        if (baseline_model)
            update_from_baseline_model(i, baseline_model, blocker);

        return true;
    }

    // The finite part of inf_eps is a rational number, so it cannot store
    // all algebraic numbers exactly. Use a rational lower or upper bound
    // on the model value instead. Without this bound, geometric_search can
    // report -oo for a satisfiable objective. Replace a
    // lower endpoint n by floor(10^12*n)/10^12 and an upper endpoint n by
    // ceil(10^12*n)/10^12. Each reduced denominator divides 10^12, so its
    // dyadic valuation is at most 12. nra_solver omits generated bounds with
    // valuation at least 24 to avoid large coefficients after clearing denominators.
    bool model_value_bound(arith_util& a, expr* val, bool lower, rational& n) {
        if (a.is_numeral(val, n))
            return true;
        if (a.is_irrational_algebraic_numeral(val)) {
            rational const den = rational(10).expt(12);
            if (lower) {
                a.am().get_lower(a.to_irrational_algebraic_numeral(val), n, 40);
                n = floor(n * den) / den;
            }
            else {
                a.am().get_upper(a.to_irrational_algebraic_numeral(val), n, 40);
                n = ceil(n * den) / den;
            }
            IF_VERBOSE(10, verbose_stream() << "(opt.model-value-bound :value "
                       << mk_pp(val, a.get_manager())
                       << " :side " << (lower ? "lower" : "upper")
                       << " :bound " << n << ")\n");
            return true;
        }
        return false;
    }

    // If baseline_model evaluates objective i to a value better than the
    // current optimum, adopt that value and update the blocker.
    void opt_solver::update_from_baseline_model(unsigned i, model_ref& baseline_model, expr_ref& blocker) {
        arith_util a(m);
        rational r;
        expr_ref obj_val = (*baseline_model)(m_objective_terms.get(i));
        if (model_value_bound(a, obj_val, true, r) && inf_eps(r) > m_objective_values[i]) {
            m_objective_values[i] = inf_eps(r);
            m_objective_models.set(i, baseline_model.get());
            expr* obj = m_objective_terms.get(i);
            if (a.is_int(obj))
                blocker = a.mk_ge(obj, a.mk_numeral(r + 1, true));
            else
                blocker = a.mk_ge(obj, a.mk_numeral(r, false));
        }
    }

    lbool opt_solver::find_mutexes(expr_ref_vector const& vars, vector<expr_ref_vector>& mutexes) {
        return m_context.find_mutexes(vars, mutexes);
    }

    lbool opt_solver::preferred_sat(expr_ref_vector const& asms, vector<expr_ref_vector>& cores) {
        return m_context.preferred_sat(asms, cores);
    }

    void opt_solver::get_levels(ptr_vector<expr> const& vars, unsigned_vector& depth) {
        return m_context.get_levels(vars, depth);
    }


    /**
       \brief maximize the value of objective i in the current state.
       Return the hint, its acceptance/validation status, and an optional
       independently justified relaxation upper bound; write the
       predicate blocking the current maximal value to blocker.
       
       The result of 'maximize' is post-processed. 
       The model produced by local optimization does not necessarily satisfy
       combination constraints, so it is post-processed by update_model.

       Precondition: the state of the solver is satisfiable and such that a current model can be extracted.
       
    */
    maximize_result opt_solver::maximize_objective(unsigned i, expr_ref& blocker, bool dual_bounds, bool probe_bound) {
        smt::theory_var v = m_objective_vars[i];
        m_model = nullptr;
        blocker = nullptr;
        //
        // compute an optimization hint.
        // The hint is valid if there are no shared symbols (a pure LP).
        // Generally, the hint is not necessarily valid and has to be checked
        // relative to other theories.
        // 
        std::optional<smt::theory_opt::upper_bound> upper;
        inf_eps val = dual_bounds ? get_optimizer().maximize_with_bound(v, blocker, upper) : get_optimizer().maximize(v, blocker);
        maximize_result result{false, val, l_undef, {}};
        if (upper && upper->is_global)
            result.upper_bound = upper->value;
        m_context.get_model(m_model);
        inf_eps val2;
        TRACE(opt, tout << val << " " << blocker << "\n";
              if (m_model) tout << *m_model << "\n";);
        if (!m_objective_models[i]) 
            m_objective_models.set(i, m_model.get());

        TRACE(opt, tout << "maximize " << i << " " << val << " " << m_objective_values[i] << " " << blocker << "\n";);
        //
        // Do NOT commit 'val' to m_objective_values yet: 'val' is only an
        // optimization hint from the arithmetic relaxation.  When the
        // objective shares symbols with other theories (e.g. it occurs inside
        // an uninterpreted function such as the auxiliary function used to
        // encode large 'distinct' constraints) the hint can over-estimate the
        // true optimum and may not be achievable by any model.  Committing it
        // prematurely and then failing validation (check_bound below) would
        // leave m_objective_values holding an unachievable bound that callers
        // such as optsmt::geometric_search report as the optimum, together with a
        // model that does not attain it (issue #10028).  The value is only
        // committed after it has been validated, or replaced by the value of
        // an actual model in update_objective().
        //

        if (!m_model) {
            // Without a model there is nothing to validate 'val' against; keep
            // the previous behavior of adopting the (possibly infinite) hint.
            if (val > m_objective_values[i])
                m_objective_values[i] = val;
            result.bound_valid = true;
            return result;
        }

        //
        // retrieve value of objective from current model and update 
        // current optimal.
        // 
        auto update_objective = [&]() {
            arith_util a(m);
            rational r;
            expr_ref value = (*m_model)(m_objective_terms.get(i));
            if (model_value_bound(a, value, true, r) && inf_eps(r) > m_objective_values[i]) {
                m_objective_values[i] = inf_eps(r);
                m_objective_models.set(i, m_model.get());
            }
        };

        if (m.limit().is_canceled()) {
            set_reason_unknown(m.limit().get_cancel_msg());
            return result;
        }
        try {
            update_objective();
        }
        catch (z3_exception const& ex) {
            // A later arithmetic maximization may consume the remaining
            // budget; retain the previous witness instead of evaluating it.
            if (!m.limit().is_canceled() ||
                (std::strcmp(ex.what(), Z3_CANCELED_MSG) != 0 && std::strcmp(ex.what(), Z3_MAX_RESOURCE_MSG) != 0))
                throw;
            set_reason_unknown(m.limit().get_cancel_msg());
            return result;
        }
        if (m.limit().is_canceled()) {
            set_reason_unknown(m.limit().get_cancel_msg());
            return result;
        }
                        

        // 
        // check that "val" obtained from optimization hint is a valid bound.
        // 
        auto check_bound = [&]() {
            if (m.limit().is_canceled())
                return false;
            lbool r = bound_value(i, val);
            if (r == l_true) 
                r = m_context.check(0, nullptr);
            result.hint_status = r;
            return r == l_true;
        };

        if (probe_bound && val.is_finite() && upper && !upper->is_global && m_dual_bound_rlimit) {
            // A strict query can close all other branches without solving the
            // harder attainability query at the relaxation endpoint itself.
            if (check_upper_bound(i, upper->value) == l_false)
                result.upper_bound = upper->value;
            if (!m.inc() || !check_bound())
                return result;
        }
        else if (!val.is_finite()) {
            // skip model updates
        }
        else if (m_context.get_context().update_model(true)) {
            TRACE(opt, tout << "updated\n";);
            m_model = nullptr;
            m_context.get_model(m_model);
            if (m_model && val == current_objective_value(i))
                m_objective_models.set(i, m_model.get());
            else if (!m_model || !check_bound()) {
                // The saved value belongs to the saved model, not to the updated one.
                m_model = m_objective_models[i];
                return result;
            }
        }
        else if (!check_bound())
            return result;
        m_objective_values[i] = val;
        result.hint_status = l_true;
        TRACE(opt, { 
                tout << "objective:     " << mk_pp(m_objective_terms.get(i), m) << "\n";
                tout << "maximal value: " << val << "\n"; 
                tout << "new condition: " << blocker << "\n";
                if (m_objective_models[i]) model_smt2_pp(tout << "update model:\n", m, *m_objective_models[i], 0); 
                if (m_model) model_smt2_pp(tout << "current model:\n", m, *m_model, 0);
            });
        result.bound_valid = true;
        return result;
    }

    lbool opt_solver::check_upper_bound(unsigned i, rational const& value) {
        if (!m.inc())
            return l_undef;
        model_ref baseline = m_model;
        bool external_cancel = false;
        on_scope_exit restore([&] {
            m_model = baseline;
            if (external_cancel)
                m.limit().cancel();
        });
        try {
            push_core();
        }
        catch (default_exception const& ex) {
            // push() can exhaust the enclosing budget before creating a scope.
            if (!m.limit().is_canceled() || std::strcmp(ex.what(), "push canceled") != 0)
                throw;
            set_reason_unknown(m.limit().get_cancel_msg());
            return l_undef;
        }
        on_scope_exit pop([&] { pop_core(1); });
        scoped_rlimit budget(m.limit(), m_dual_bound_rlimit);
        on_scope_exit remember_cancel([&] {
            external_cancel = m.limit().get_cancel_msg() == Z3_CANCELED_MSG;
        });
        ++m_dual_bound_checks;
        lbool r = l_undef;
        try {
            // Do not carry check-sat assumptions into this global query.
            assert_expr(mk_ge(i, inf_eps(rational(0), inf_rational(value, rational(1)))));
            r = m_context.check(0, nullptr);
        }
        catch (z3_exception const& ex) {
            // Nonlinear arithmetic can throw on resource exhaustion. Inspect
            // the limit before popping our budget clears its canceled state.
            if (!m.limit().is_canceled() ||
                (std::strcmp(ex.what(), Z3_CANCELED_MSG) != 0 && std::strcmp(ex.what(), Z3_MAX_RESOURCE_MSG) != 0))
                throw;
            set_reason_unknown(m.limit().get_cancel_msg());
        }
        if (r == l_false)
            ++m_dual_bound_refutations;
        IF_VERBOSE(2, verbose_stream() << "(optsmt dual bound check " << value << " " << r << ")\n");
        return r;
    }

    lbool opt_solver::bound_value(unsigned i, inf_eps& val) {
        push_core();
        on_scope_exit pop([&] { pop_core(1); });
        expr_ref ge = mk_ge(i, val);
        assert_expr(ge);
        lbool is_sat = m_context.check(0, nullptr);
        is_sat = adjust_result(is_sat);
        if (is_sat == l_true) {
            m_context.get_model(m_model);
            m_objective_models.set(i, m_model.get());
        }
        return is_sat;
    }

    lbool opt_solver::adjust_result(lbool r) {
        if (r == l_undef && m_context.last_failure() == smt::QUANTIFIERS) {
            r = l_true;
            m_was_unknown = true;
        }
        return r;
    }
    
    void opt_solver::get_unsat_core(expr_ref_vector & r) {
        r.reset();
        unsigned sz = m_context.get_unsat_core_size();
        for (unsigned i = 0; i < sz; ++i) {
            r.push_back(m_context.get_unsat_core_expr(i));
        }
    }

    void opt_solver::get_model_core(model_ref & m) {  
        if (m_model.get()) {
            m = m_model.get();
            return;
        }

        for (unsigned i = m_objective_models.size(); i-- > 0; ) {
            auto* mdl = m_objective_models[i];
            if (mdl) {
                TRACE(opt, tout << "get " << i << "\n" << *mdl << "\n";);
                m = mdl;
                return;
            }
        }        
        TRACE(opt, tout << "get last\n";);
        m = m_model.get();
    }
    
    proof * opt_solver::get_proof_core() {
        return m_context.get_proof();
    }
    
    std::string opt_solver::reason_unknown() const {
        return m_context.last_failure_as_string();
    }

    void opt_solver::set_reason_unknown(char const* msg) {
        m_context.set_reason_unknown(msg);
    }
    
    void opt_solver::get_labels(svector<symbol> & r) {
        r.reset();
        buffer<symbol> tmp;
        m_context.get_relevant_labels(nullptr, tmp);
        r.append(tmp.size(), tmp.data());
    }
        
    void opt_solver::set_progress_callback(progress_callback * callback) {
        m_callback = callback;
        m_context.set_progress_callback(callback);
    }
    
    unsigned opt_solver::get_num_assertions() const {
        return m_context.size();
    }
    
    expr * opt_solver::get_assertion(unsigned idx) const {
        SASSERT(idx < get_num_assertions());
        return m_context.get_formula(idx);
    }
        
    smt::theory_var opt_solver::add_objective(app* term) {
        smt::theory_var v = get_optimizer().add_objective(term);
        TRACE(opt, tout << v << " " << mk_pp(term, m) << "\n";);
        m_objective_vars.push_back(v);
        m_objective_values.push_back(inf_eps(rational::minus_one(), inf_rational()));
        m_objective_terms.push_back(term);
        m_objective_models.push_back(nullptr);
        return v;
    }
    
    vector<inf_eps> const& opt_solver::get_objective_values() {
        return m_objective_values;
    }

    inf_eps const& opt_solver::saved_objective_value(unsigned i) {
        return m_objective_values[i];
    }

    inf_eps opt_solver::current_objective_value(unsigned i) {
        smt::theory_var v = m_objective_vars[i];
        return get_optimizer().value(v);
    }
    
    expr_ref opt_solver::mk_ge(unsigned var, inf_eps const& _val) {
        if (!_val.is_finite()) {
            return expr_ref(_val.is_pos() ? m.mk_false() : m.mk_true(), m);
        }
        inf_eps val = _val;
        if (val.get_infinitesimal().is_neg()) {
            val = inf_eps(val.get_rational());
        }
        smt::theory_opt& opt = get_optimizer();
        smt::theory_var v = m_objective_vars[var];
        TRACE(opt, tout << "v" << var << " " << val << "\n";);

        if (typeid(smt::theory_inf_arith) == typeid(opt)) {
            smt::theory_inf_arith& th = dynamic_cast<smt::theory_inf_arith&>(opt); 
            // Pass the original value (with its negative infinitesimal, if any):
            // theory_inf_arith's bounds are inf_rational and represent a strict
            // supremum r - delta faithfully as the lower bound (r, -1), which is
            // required to validate a strict maximization optimum.
            return th.mk_ge(m_fm, v, _val);
        }

        if (typeid(smt::theory_mi_arith) == typeid(opt)) {
            smt::theory_mi_arith& th = dynamic_cast<smt::theory_mi_arith&>(opt); 
            SASSERT(_val.is_finite());
            // As above: theory_mi_arith's bounds are inf_rational, so pass the
            // delta-rational value through unprojected for faithful validation.
            return th.mk_ge(m_fm, v, _val.get_numeral());
        }

        if (typeid(smt::theory_i_arith) == typeid(opt)) {
            SASSERT(val.is_finite());
            SASSERT(val.get_infinitesimal().is_zero());
            smt::theory_i_arith& th = dynamic_cast<smt::theory_i_arith&>(opt); 
            return th.mk_ge(m_fm, v, val.get_rational());
        }

        if (typeid(smt::theory_idl) == typeid(opt)) {
            smt::theory_idl& th = dynamic_cast<smt::theory_idl&>(opt);
            return th.mk_ge(m_fm, v, val);
        }

        if (typeid(smt::theory_rdl) == typeid(opt)) {
            smt::theory_rdl& th = dynamic_cast<smt::theory_rdl&>(opt);
            return th.mk_ge(m_fm, v, val);
        }
        
        if (typeid(smt::theory_dense_i) == typeid(opt) &&
            val.get_infinitesimal().is_zero()) {
            smt::theory_dense_i& th = dynamic_cast<smt::theory_dense_i&>(opt);
            return th.mk_ge(m_fm, v, val);
        }

        if (typeid(smt::theory_dense_mi) == typeid(opt) &&
            val.get_infinitesimal().is_zero()) {
            smt::theory_dense_mi& th = dynamic_cast<smt::theory_dense_mi&>(opt);
            return th.mk_ge(m_fm, v, val);
        }

        if (typeid(smt::theory_lra) == typeid(opt)) {
            smt::theory_lra& th = dynamic_cast<smt::theory_lra&>(opt); 
            SASSERT(_val.is_finite());
            // Pass the ORIGINAL value (with its negative infinitesimal, if any):
            // theory_lra faithfully encodes a lower bound v >= r - delta, which
            // is required to validate a strict maximization supremum.  'val'
            // above has had a negative infinitesimal projected away for the
            // benefit of theories that cannot represent it.
            return th.mk_ge(m_fm, v, _val.get_numeral());
        }

        // difference logic?
        if (typeid(smt::theory_dense_si) == typeid(opt) &&
            val.get_infinitesimal().is_zero()) {
            smt::theory_dense_si& th = dynamic_cast<smt::theory_dense_si&>(opt);
            return th.mk_ge(m_fm, v, val);
        }

        if (typeid(smt::theory_dense_smi) == typeid(opt) &&
            val.get_infinitesimal().is_zero()) {
            smt::theory_dense_smi& th = dynamic_cast<smt::theory_dense_smi&>(opt);
            return th.mk_ge(m_fm, v, val);
        }

        if (typeid(smt::theory_dense_mi) == typeid(opt)) {
            smt::theory_dense_mi& th = dynamic_cast<smt::theory_dense_mi&>(opt);
            return th.mk_ge(m_fm, v, val);
        }
        
        IF_VERBOSE(0, verbose_stream() << "WARNING: unhandled theory " << typeid(opt).name() << "\n";);
        return expr_ref(m.mk_true(), m);
    } 

    void opt_solver::reset_objectives() {
        m_objective_vars.reset();
        m_objective_values.reset();
        m_objective_terms.reset();
    }

    opt_solver& opt_solver::to_opt(solver& s) {
        if (typeid(opt_solver) != typeid(s)) {
            throw default_exception("BUG: optimization context has not been initialized correctly");
        }
        return dynamic_cast<opt_solver&>(s);
    }

    
    void opt_solver::to_smt2_benchmark(
        std::ofstream & buffer, 
        unsigned num_assumptions, 
        expr * const * assumptions,
        char const * name, 
        symbol const& logic,
        char const * status, 
        char const * attributes) {        
        ast_smt_pp pp(m);
        pp.set_benchmark_name(name);
        pp.set_logic(logic);
        pp.set_status(status);
        pp.add_attributes(attributes);
        pp_params params;
        pp.set_simplify_implies(params.simplify_implies());

        for (unsigned i = 0; i < num_assumptions; ++i) {
            pp.add_assumption(assumptions[i]);
        }
        for (unsigned i = 0; i < get_num_assertions(); ++i) {
            pp.add_assumption(get_assertion(i));
        }
        pp.display_smt2(buffer, m.mk_true());        
    }


}
