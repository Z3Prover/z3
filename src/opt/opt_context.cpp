/*++
Copyright (c) 2013 Microsoft Corporation

Module Name:

    opt_context.cpp

Abstract:

    Facility for running optimization problem.

Author:

    Anh-Dung Phan (t-anphan) 2013-10-16

Notes:

--*/

#include "util/gparams.h"
#include "ast/for_each_expr.h"
#include "ast/ast_pp.h"
#include "ast/ast_translation.h"
#include "ast/bv_decl_plugin.h"
#include "ast/pb_decl_plugin.h"
#include "ast/recfun_decl_plugin.h"
#include "ast/ast_smt_pp.h"
#include "ast/ast_pp_util.h"
#include "ast/ast_ll_pp.h"
#include "ast/display_dimacs.h"
#include "ast/occurs.h"
#include "model/model_smt2_pp.h"
#include "tactic/goal.h"
#include "tactic/tactic.h"
#include "tactic/arith/lia2card_tactic.h"
#include "qe/qe_tactic.h"
#include "qe/qsat.h"
#include "smt/smt_solver.h"
#include "ast/rewriter/th_rewriter.h"
#include "ast/rewriter/var_subst.h"
#include "ast/expr_abstract.h"
#include "tactic/core/solve_eqs_tactic.h"
#include "tactic/core/simplify_tactic.h"
#include "tactic/core/propagate_values_tactic.h"
#include "tactic/core/solve_eqs_tactic.h"
#include "tactic/core/elim_uncnstr_tactic.h"
#include "tactic/tactical.h"
#include "tactic/arith/card2bv_tactic.h"
#include "tactic/arith/eq2bv_tactic.h"
#include "tactic/bv/dt2bv_tactic.h"
#include "ast/converters/generic_model_converter.h"
#include "ackermannization/ackermannize_bv_tactic.h"
#include "sat/sat_solver/inc_sat_solver.h"
#include "params/sat_params.hpp"
#include "solver/tactic2solver.h"
#include "nlsat/tactic/qfnra_nlsat_tactic.h"
#include "opt/opt_context.h"
#include "opt/opt_solver.h"
#include "opt/opt_nlsat.h"
#include "opt/opt_pareto_solver.h"
#include "opt/opt_params.hpp"


namespace opt {

    void context::scoped_state::push() {
        m_asms_lim.push_back(m_asms.size());
        m_hard_lim.push_back(m_hard.size());
        m_values_lim.push_back(m_values.size());
        m_objectives_lim.push_back(m_objectives.size());        
        m_objectives_term_trail_lim.push_back(m_objectives_term_trail.size());
    }

    void context::scoped_state::pop() {
        m_hard.shrink(m_hard_lim.back());
        m_asms.shrink(m_asms_lim.back());
        m_values.shrink(m_values_lim.back());
        unsigned k = m_objectives_term_trail_lim.back();
        while (m_objectives_term_trail.size() > k) {
            unsigned idx = m_objectives_term_trail.back();
            m_objectives[idx].m_terms.pop_back();
            m_objectives[idx].m_weights.pop_back();
            m_objectives_term_trail.pop_back();
        }
        m_objectives_term_trail_lim.pop_back();
        k = m_objectives_lim.back();
        while (m_objectives.size() > k) {
            objective& obj = m_objectives.back();
            if (obj.m_type == O_MAXSMT) {
                m_indices.erase(obj.m_id);
            }
            m_objectives.pop_back();
        }
        m_objectives_lim.pop_back();            
        m_hard_lim.pop_back();   
        m_asms_lim.pop_back();
        m_values_lim.pop_back();
    }
    
    void context::scoped_state::add(expr* hard) {
        m_hard.push_back(hard);
    }

    bool context::scoped_state::set(expr_ref_vector const & hard) {
        bool eq = hard.size() == m_hard.size();
        for (unsigned i = 0; eq && i < hard.size(); ++i) {
            eq = hard.get(i) == m_hard.get(i);
        }
        m_hard.reset();
        m_hard.append(hard);
        return !eq;
    }

    unsigned context::scoped_state::add(expr* f, rational const& w, symbol const& id) {
        if (!m.is_bool(f)) {
            throw default_exception("Soft constraint should be Boolean");
        }
        if (!m_indices.contains(id)) {
            m_objectives.push_back(objective(m, id));
            m_indices.insert(id, m_objectives.size() - 1);
        }
        SASSERT(m_indices.contains(id));        
        unsigned idx = m_indices[id];
        if (!w.is_zero()) {
            m_objectives[idx].m_terms.push_back(f);
            m_objectives[idx].m_weights.push_back(w);
            m_objectives_term_trail.push_back(idx);
        }
        return idx;
    }

    unsigned context::scoped_state::add(app* t, bool is_max) {
        app_ref tr(t, m);
        if (!m_bv.is_bv(t) && !m_arith.is_int_real(t)) {
            throw default_exception("Objective must be bit-vector, integer or real");   
        }
        unsigned index = m_objectives.size();
        m_objectives.push_back(objective(is_max, tr, index));
        return index;
    }

    context::context(ast_manager& m):
        opt_wrapper(m),
        m_arith(m),
        m_bv(m),
        m_hard_constraints(m),
        m_solver(nullptr),
        m_pareto1(false),
        m_box_index(UINT_MAX),
        m_optsmt(m, *this),
        m_scoped_state(m),
        m_fm(alloc(generic_model_converter, m, "opt")),
        m_model_fixed(),
        m_objective_refs(m),
        m_core(m),
        m_elim_quantifiers_pinned(m),
        m_unknown("unknown")
    {
        params_ref p;
        p.set_bool("model", true);
        p.set_bool("unsat_core", true);
        p.set_bool("elim_to_real", true);
        updt_params(p);
        m_model_counter = 0;
    }

    context::~context() {
        reset_maxsmts();
    }

    context* context::translate(ast_manager& target_m) {
        // Create AST translator
        ast_translation translator(m, target_m);
        
        // Create new context in target manager
        context* result = alloc(context, target_m);
        
        // Copy parameters
        result->updt_params(m_params);
        
        // Set logic
        if (m_logic != symbol::null) {
            result->set_logic(m_logic);
        }
        
        // Translate hard constraints from scoped state
        for (expr* e : m_scoped_state.m_hard) {
            result->add_hard_constraint(translator(e));
        }

        // Translate the literals that enable tracked hard constraints
        for (expr* e : m_scoped_state.m_asms) {
            result->m_scoped_state.m_asms.push_back(translator(e));
        }
        
        // Translate objectives
        for (auto const& obj : m_scoped_state.m_objectives) {
            if (obj.m_type == O_MAXIMIZE || obj.m_type == O_MINIMIZE) {
                // Translate maximize/minimize objectives
                app_ref translated_term(to_app(translator(obj.m_term.get())), target_m);
                result->add_objective(translated_term, obj.m_type == O_MAXIMIZE);
            }
            else if (obj.m_type == O_MAXSMT) {
                // Translate soft constraints for MaxSMT objectives
                for (unsigned i = 0; i < obj.m_terms.size(); ++i) {
                    result->add_soft_constraint(
                        translator(obj.m_terms.get(i)),
                        obj.m_weights[i],
                        obj.m_id
                    );
                }
            }
        }
        
        // Copy configuration flags
        result->m_enable_sat = m_enable_sat;
        result->m_enable_sls = m_enable_sls;
        result->m_is_clausal = m_is_clausal;
        result->m_pp_neat = m_pp_neat;
        result->m_pp_wcnf = m_pp_wcnf;
        result->m_incremental = m_incremental;
        result->m_maxsat_engine = m_maxsat_engine;
        
        return result;
    }

    void context::reset_maxsmts() {
        for (auto& kv : m_maxsmts) {
            dealloc(kv.m_value);
        }
        m_maxsmts.reset();
    }

    void context::push() {
        m_scoped_state.push();
    }

    void context::pop(unsigned n) {
        n = std::min(n, m_scoped_state.num_scopes());
        for (unsigned i = 0; i < n; ++i) {
            m_scoped_state.pop();
        }
        clear_state();
        reset_maxsmts();
        m_optsmt.reset();        
        // the objectives of the last optimization refer to the state reset above.
        m_objectives.reset();
        m_hard_constraints.reset();
    }

    void context::get_labels(svector<symbol> & r) {
        r.append(m_labels);
    }

    void context::get_unsat_core(expr_ref_vector & r) { 
        r.append(m_core);
    }

    void context::set_hard_constraints(expr_ref_vector const& fmls) {
        if (m_calling_on_model) {
            for (expr* f : fmls)
                add_hard_constraint(f);
            return;
        }
        if (m_scoped_state.set(fmls)) 
            clear_state();
    }

    void context::add_hard_constraint(expr* f) {
        if (m_calling_on_model) {
            if (!m_incremental)
                throw default_exception("Set opt.incremental = true to allow adding constraints during search");
            get_solver().assert_expr(f);
            for (auto const& [k, v] : m_maxsmts)
                v->reset_upper();
            for (unsigned i = 0; i < num_objectives(); ++i) {
                auto const& o = m_scoped_state.m_objectives[i]; 
                if (o.m_type != O_MAXSMT)
                    m_optsmt.update_upper(o.m_index, inf_eps::infinity());
            }
        }
        else {
            m_scoped_state.add(f);
            clear_state();
        }
    }
    

    void context::add_hard_constraint(expr* f, expr* t) {
        if (m_calling_on_model) 
            throw default_exception("adding hard constraints is not supported during callbacks");
        m_scoped_state.m_asms.push_back(t);
        m_scoped_state.add(m.mk_implies(t, f));
        clear_state();
    }

    void context::get_hard_constraints(expr_ref_vector& hard) {
        hard.append(m_scoped_state.m_hard);
    }

    expr_ref context::get_objective(unsigned i) {
        SASSERT(i < num_objectives());
        objective const& o = m_scoped_state.m_objectives[i];
        expr_ref result(m), zero(m);
        expr_ref_vector args(m);
        switch (o.m_type) {
        case O_MAXSMT:
            zero = m_arith.mk_numeral(rational(0), false);
            for (unsigned i = 0; i < o.m_terms.size(); ++i) {
                args.push_back(m.mk_ite(o.m_terms[i], zero, m_arith.mk_numeral(o.m_weights[i], false)));
            }
            result = m_arith.mk_add(args.size(), args.data());
            break;
        case O_MAXIMIZE:
            result = o.m_term;
            if (m_arith.is_int_real(result)) {
                result = m_arith.mk_uminus(result);
            }
            else if (m_bv.is_bv(result)) {
                result = m_bv.mk_bv_neg(result);
            }
            else {
                UNREACHABLE();
            }
            break;
        case O_MINIMIZE:
            result = o.m_term;
            break;
        }
        return result;
    }


    unsigned context::add_soft_constraint(expr* f, rational const& w, symbol const& id) { 
        clear_state();
        return m_scoped_state.add(f, w, id);
    }

    unsigned context::add_objective(app* t, bool is_max) {
        clear_state();
        return m_scoped_state.add(t, is_max);
    }



    void context::import_scoped_state() {
        m_optsmt.reset();        
        reset_maxsmts();
        m_objectives.reset();
        m_hard_constraints.reset();
        scoped_state& s = m_scoped_state;        
        for (unsigned i = 0; i < s.m_objectives.size(); ++i) {
            objective& obj = s.m_objectives[i];
            m_objectives.push_back(obj);
            if (obj.m_type == O_MAXSMT) {
                add_maxsmt(obj.m_id, i);
            }
        }
        m_hard_constraints.append(s.m_hard);
    }

    lbool context::optimize(expr_ref_vector const& _asms) {
        scoped_time _st(*this);
        if (m_pareto) {
            return execute_pareto();
        }
        if (m_box_index != UINT_MAX) {
            return execute_box();
        }
        clear_state();
        init_solver(); 
        import_scoped_state(); 
        expr_ref_vector asms(_asms);
        asms.append(m_scoped_state.m_asms);
        m_has_assumptions = !asms.empty();
        normalize(asms);
        if (m_hard_constraints.size() == 1 && m.is_false(m_hard_constraints.get(0))) {
            return l_false;
        }
        internalize();
        // Before the first check: all checks have to treat the objectives alike.
        m_opt_solver->set_has_objective(any_of(m_objectives, [](objective const& o) { return o.m_type != O_MAXSMT; }));
        update_solver();
        // The SMT solver selects its theories from the hard constraints. An equality
        // between constants has no theory symbol, so define it there.
        datatype_util dt(m);
        auto has_theory = [&](expr* e) { return m_bv.is_bv(e) || dt.is_datatype(e->get_sort()); };
        if (!m_sat_solver)
            for (objective const& obj : m_objectives)
                for (expr* t : obj.m_terms)
                    if (any_of(subterms::all(expr_ref(t, m)), has_theory))
                        purify(m_fm, t);
        // A timeout or Ctrl-C during normalize: report unknown, as when
        // the first check below is canceled.
        if (!m.inc())
            return l_undef;
        if (contains_quantifiers()) {
            warning_msg("optimization with quantified constraints is not supported");
        }
        solver& s = get_solver();
        s.assert_expr(m_hard_constraints);
        if (m_model_converter)
            m_model_converter->convert_initialize_value(m_scoped_state.m_values);
        for (auto & [var, value] : m_scoped_state.m_values) 
            s.user_propagate_initialize_value(var, value);
        if (m_preferred) {
            auto p = m_preferred;
            s.user_propagate_init(p, p->push_eh, p->pop_eh, p->fresh_eh);
            s.user_propagate_register_decide(p->decide_eh);
        }
        
        opt_params optp(m_params);
        symbol pri = optp.priority();

        IF_VERBOSE(1, verbose_stream() << "(optimize:check-sat)\n");
        
        lbool is_sat = s.check_sat(asms.size(), asms.data());

        TRACE(opt, s.display(tout << "initial search result: " << is_sat << "\n");); 
        if (is_sat != l_false) {
            s.get_model(m_model);
            s.get_labels(m_labels);
            model_updated(m_model.get());
            if (!m_model) {
                is_sat = l_undef;
            }
        }        
        if (is_sat != l_true) {
            TRACE(opt, tout << m_hard_constraints << " " << asms << "\n";);            
            if (!asms.empty()) {
                s.get_unsat_core(m_core);
            }
            return is_sat;
        }
        s.assert_expr(asms);
        IF_VERBOSE(1, verbose_stream() << "(optimize:sat)\n");
        TRACE(opt, model_smt2_pp(tout, m, *m_model, 0););
        m_optsmt.setup(*m_opt_solver.get());
        update_lower();
        
        switch (m_objectives.size()) {
        case 0:
            break;
        case 1:
            if (m_pareto1) {
                is_sat = l_false;
                m_pareto1 = false;
            }
            else {
                m_pareto1 = (pri == symbol("pareto"));
                is_sat = execute(m_objectives[0], true, false);
            }
            break;
        default: {
            opt_params optp(m_params);
            symbol pri = optp.priority();
            if (pri == symbol("pareto")) {
                is_sat = execute_pareto();
            }
            else if (pri == symbol("box")) {
                is_sat = execute_box();
            }
            else {
                is_sat = execute_lex();
            }
        }
        }
        if (is_sat == l_true) validate_model();
        return adjust_unknown(is_sat);
    }

    lbool context::adjust_unknown(lbool r) {
        if (r == l_true && m_opt_solver.get() && m_opt_solver->was_unknown()) {
            r = l_undef;
        }
        return r;
    }

    void context::get_base_model(model_ref& mdl) {
        mdl = m_model;
    }

    void context::fix_model(model_ref& mdl) {
        if (mdl && !m_model_fixed.contains(mdl.get())) {
            TRACE(opt, m_fm->display(tout << "fix-model\n");
                  tout << *mdl << "\n";
                  if (m_model_converter) m_model_converter->display(tout););
            (*m_fm)(mdl);
            apply(m_model_converter, mdl);
            m_model_fixed.push_back(mdl.get());
        }
    }

    void context::set_model(model_ref& m) { 
        m_model = m;
        m_model_available = true;
        opt_params optp(m_params);
        symbol prefix = optp.solution_prefix();
        bool model2console = optp.dump_models();
        bool model2file = prefix != symbol::null && prefix != symbol("");
    
        if ((model2console || model2file) && m) {
            model_ref md = m->copy();
            fix_model(md);
            if (model2file) {
                std::ostringstream buffer;
                buffer << prefix << (m_model_counter++) << ".smt2";
                std::ofstream out(buffer.str());        
                if (out) {
                    out << *md;
                    out.close();
                }
            }
            if (model2console)
                std::cout << *md;
        }
        if (m_on_model_eh && m) {
            model_ref md = m->copy();
            if (!m_model_fixed.contains(md.get()))
                fix_model(md);
            flet<bool> _calling(m_calling_on_model, true);
            m_on_model_eh(m_on_model_ctx, md);
            m_model_fixed.pop_back();
        }
    }


    void context::get_model_core(model_ref& mdl) {
        if (!m_model_available)
            throw default_exception("model is not available");
        mdl = m_model;
        CTRACE(opt, mdl, tout << *mdl;);
        fix_model(mdl);
        if (mdl) mdl->set_model_completion(true);
        CTRACE(opt, mdl, tout << *mdl;);
    }

    void context::get_box_model(model_ref& mdl, unsigned index) {
        if (index >= m_box_models.size()) {
            throw default_exception("index into models is out of bounds");
        }
        mdl = m_box_models[index];
        fix_model(mdl);
    }

    bool context::contains_quantifiers() const {
        for (expr* f : m_hard_constraints) {
            if (has_quantifiers(f)) return true;
        }
        return false;
    }


    lbool context::execute_min_max(unsigned index, bool committed, bool scoped, bool is_max) {
        // Bounds before optimization come from the initial model, which the
        // core checked against the quantified constraints (update_lower in
        // optimize()). The theory-level push below does not instantiate
        // quantifiers, so an "unbounded" verdict from it is not trustworthy.
        inf_eps lower0 = m_optsmt.get_lower(index).rational_bound();
        inf_eps upper0 = m_optsmt.get_upper(index).rational_bound();
        if (scoped) get_solver().push();            
        lbool result = m_optsmt.lex(index, is_max);
        if (result == l_true && m_optsmt.is_unbounded(index, is_max) && contains_quantifiers()) {
            // Give up on this objective: keep the initial model and its
            // bounds and answer unknown, rather than throwing and leaving
            // 'oo' behind for get-objectives to report.
            if (scoped) get_solver().pop(1);
            m_optsmt.update_lower(index, lower0);
            m_optsmt.update_upper(index, upper0);
            warning_msg("unbounded objectives on quantified constraints is not supported");
            return l_undef;
        }
        if (result == l_true && m_optsmt.has_open_bound(index)) {
            if (committed && m_objectives.size() > 1) {
                // A later lex objective cannot be optimized by fixing the
                // earlier objective to an unattainable real value.
                m_opt_solver->set_reason_unknown("later lexicographic objectives after an unattained nonlinear optimum are not supported");
                result = l_undef;
            }
            // A single objective also requests a commitment, but there is
            // no following objective and no real assignment at this limit.
            committed = false;
        }
        if (result == l_true) { m_optsmt.get_model(m_model, m_labels); SASSERT(m_model); }
        if (result == l_undef) {
            // best model found so far, e.g. the lower end of a reported interval.
            model_ref mdl;
            svector<symbol> labels;
            m_optsmt.get_model(mdl, labels);
            if (mdl) {
                m_model = mdl;
                m_labels = labels;
            }
        }
        if (scoped) get_solver().pop(1);        
        if (result == l_true && committed) m_optsmt.commit_assignment(index);
        return result;
    }
    
    lbool context::execute_maxsat(symbol const& id, bool committed, bool scoped) {
        model_ref tmp;
        maxsmt& ms = *m_maxsmts.find(id);
        if (scoped) get_solver().push();         
        lbool result = ms(committed);
        if (result != l_false && (ms.get_model(tmp, m_labels), tmp.get())) {
            ms.get_model(m_model, m_labels);
        }
        if (scoped) get_solver().pop(1);
        if (result == l_true && committed) ms.commit_assignment();
        DEBUG_CODE(if (result == l_true) validate_maxsat(id););
        return result;
    }

    lbool context::execute(objective const& obj, bool committed, bool scoped) {
        switch(obj.m_type) {
        case O_MAXIMIZE: return execute_min_max(obj.m_index, committed, scoped, true);
        case O_MINIMIZE: return execute_min_max(obj.m_index, committed, scoped, false);
        case O_MAXSMT: return execute_maxsat(obj.m_id, committed, scoped);
        }
        UNREACHABLE();
        return l_undef;
    }
    
    /**
       \brief there is no need to use push/pop when all objectives are maxsat and engine
       is maxres.
    */
    bool context::scoped_lex() {
        if (m_maxsat_engine == symbol("maxres")) {
            for (auto const& o : m_objectives) {
                if (o.m_type != O_MAXSMT) return true;
            }
            return false;
        }
        return true;
    }

    lbool context::execute_lex() {
        lbool r = l_true;
        bool sc = scoped_lex();
        IF_VERBOSE(1, verbose_stream() << "(opt :lex)\n";);
        unsigned sz = m_objectives.size();
        for (unsigned i = 0; r == l_true && i < sz; ++i) {
            objective const& o = m_objectives[i];
            bool is_last = i + 1 == sz;            
            r = execute(o, i + 1 < sz, sc && !is_last);
            bool unbounded =
                (o.m_type == O_MINIMIZE && !get_lower_value(i).is_finite()) ||
                (o.m_type == O_MAXIMIZE && !get_upper_value(i).is_finite());
            if (r == l_true && unbounded) {
                if (!is_last)
                    r = execute_lex_after_unbounded(i);
                return r;
            }
            if (r == l_true && i + 1 < sz) {
                update_lower(i + 1);
            }
        }
        DEBUG_CODE(if (r == l_true) validate_lex(););
        return r;
    }    

    // With finitely many soft costs, the limiting optimum is the least cost
    // cap under which the preceding objective is still unbounded.
    lbool context::execute_soft_after_unbounded(objective const& unbounded, objective const& o, bool commit) {
        if (o.m_terms.empty())
            return l_true;
        rational num, den(1);
        for (auto const& w : o.m_weights) {
            num = gcd(num, numerator(w));
            den = lcm(den, denominator(w));
        }
        rational unit = num / den;
        bool is_int = m_arith.is_int(unbounded.m_term);
        expr_ref zero(m_arith.mk_numeral(rational(0), is_int), m);
        expr_ref_vector costs(m);
        rational lo, hi;
        for (unsigned i = 0; i < o.m_terms.size(); ++i) {
            rational w = o.m_weights[i] / unit;
            costs.push_back(m.mk_ite(o.m_terms[i], zero, m_arith.mk_numeral(w, is_int)));
            hi += w;
        }
        expr_ref cost(m_arith.mk_add(costs), m);
        maxsmt& ms = *m_maxsmts.find(o.m_id);
        solver& s = get_solver();
        unsigned rounds = opt_params(m_params).optsmt_bisect_rounds();
        for (unsigned i = 0; lo < hi && i < rounds; ++i) {
            rational mid = floor((lo + hi) / rational(2));
            solver::scoped_push scope(s);
            s.assert_expr(m_arith.mk_le(cost, m_arith.mk_numeral(mid, is_int)));
            model_ref witness;
            switch (m_optsmt.reaches_infinity(unbounded.m_index, witness)) {
            case l_true:
                hi = mid;
                ms.update_upper(hi * unit);
                break;
            case l_false:
                lo = mid + 1;
                ms.update_lower(lo * unit);
                break;
            case l_undef:
                return l_undef;
            }
        }
        if (lo != hi)
            return l_true;

        // A model of a cheaper finite prefix need not realize the limiting cost.
        expr_ref exact(m.mk_eq(cost, m_arith.mk_numeral(lo, is_int)), m);
        {
            solver::scoped_push scope(s);
            s.assert_expr(exact);
            if (s.check_sat(0, nullptr) != l_true)
                return l_undef;
            s.get_model(m_model);
            s.get_labels(m_labels);
        }
        if (commit)
            s.assert_expr(exact);
        return l_true;
    }

    // Objective unbounded_index has no finite optimum. Each later
    // objective takes the limit of its optima as that objective grows without
    // bound. A determined limit is committed before the next objective; an
    // objective left with an interval ends the search, and the later
    // objectives keep their unrestricted intervals.
    lbool context::execute_lex_after_unbounded(unsigned unbounded_index) {
        unsigned sz = m_objectives.size();
        unsigned u = m_objectives[unbounded_index].m_index;
        // A feasible model from before optimizing u gives no upper bound
        // on the limiting penalty, including for objectives we may never visit.
        for (unsigned j = unbounded_index + 1; j < sz; ++j) {
            objective const& o = m_objectives[j];
            if (o.m_type == O_MAXSMT)
                m_maxsmts.find(o.m_id)->reset_upper();
        }
        if (!opt_params(m_params).optsmt_lex_after_unbounded())
            return l_true;
        for (unsigned j = unbounded_index + 1; j < sz; ++j) {
            objective const& o = m_objectives[j];
            if (o.m_type == O_MAXSMT) {
                lbool r = execute_soft_after_unbounded(m_objectives[unbounded_index], o, j + 1 < sz);
                if (r != l_true || get_lower_value(j) != get_upper_value(j))
                    return r;
                continue;
            }
            lbool r = m_optsmt.lex_after_unbounded(u, o.m_index, o.m_type == O_MAXIMIZE);
            model_ref mdl;
            svector<symbol> labels;
            m_optsmt.get_model(mdl, labels);
            if (mdl) {
                m_model = mdl;
                m_labels = labels;
            }
            if (r != l_true)
                return r;
            if (j + 1 < sz) {
                if (get_lower_value(j) != get_upper_value(j))
                    return l_true;
                m_optsmt.commit_assignment(o.m_index);
            }
        }
        return l_true;
    }

    lbool context::execute_box() {
        if (m_box_index < m_box_models.size()) {
            m_model = m_box_models[m_box_index];
            CTRACE(opt, m_model, tout << *m_model << "\n";);
            ++m_box_index;           
            return l_true;
        }
        if (m_box_index < m_objectives.size()) {
            m_model = nullptr;
            ++m_box_index;
            return l_undef;
        }
        if (m_box_index != UINT_MAX && m_box_index >= m_objectives.size()) {
            m_box_index = UINT_MAX;
            return l_false;
        }
        m_box_index = 1;
        m_box_models.reset();
        lbool r = m_optsmt.box();
        for (unsigned i = 0, j = 0; r == l_true && i < m_objectives.size(); ++i) {
            objective const& obj = m_objectives[i];
            if (obj.m_type == O_MAXSMT) {
                solver::scoped_push _sp(get_solver());
                r = execute(obj, false, false);
                m_box_models.push_back(m_model.get());
            }
            else {
                model* mdl = m_optsmt.get_model(j);
                if (!mdl) mdl = m_model.get();
                m_box_models.push_back(mdl);
                ++j;
            }
        }
        if (r == l_true && !m_box_models.empty()) {
            m_model = m_box_models[0];
            CTRACE(opt, m_model, tout << *m_model << "\n";);
        }
        return r;
    }

    expr_ref context::mk_le(unsigned i, model_ref& mdl) {
        objective const& obj = m_objectives[i];
        return mk_cmp(false, mdl, obj);
    }
    
    expr_ref context::mk_ge(unsigned i, model_ref& mdl) {
        objective const& obj = m_objectives[i];
        return mk_cmp(true, mdl, obj);
    }
        
    expr_ref context::mk_gt(unsigned i, model_ref& mdl) {
        expr_ref result = mk_le(i, mdl);
        result = mk_not(m, result);
        return result;
    }

    expr_ref context::mk_cmp(bool is_ge, model_ref& mdl, objective const& obj) {
        rational k(0);
        expr_ref val(m), result(m);
        switch (obj.m_type) {
        case O_MINIMIZE:
            is_ge = !is_ge;
            Z3_fallthrough;
        case O_MAXIMIZE:
            val = (*mdl)(obj.m_term);
            if (m_pareto_exact_comparison && m_arith.is_irrational_algebraic_numeral(val)) {
                // The nlsat-backed Pareto solver (mk_pareto_solver) decides
                // atoms over algebraic numerals, so compare the objective
                // against its exact model value.
                result = is_ge ? mk_ge(obj.m_term, val) : mk_ge(val, obj.m_term);
                break;
            }
            // The model may pin the objective to an irrational algebraic
            // value v. The smt backend does not internalize an irrational
            // algebraic numeral (it reports the term unsupported and answers
            // unknown), so replace v by an endpoint of a rational isolating
            // interval l < v < u: l in term >= v, u in term <= v. The
            // weakened atom holds in the current model, and its negation
            // (term < l, resp. term > u) implies term < v (resp. term > v),
            // a strict improvement.
            if (!is_numeral(val, k) && model_value_bound(m_arith, val, is_ge, k))
                val = m_arith.mk_numeral(k, false);
            if (is_numeral(val, k)) {
                if (is_ge) {
                    result = mk_ge(obj.m_term, val);
                }
                else {
                    result = mk_ge(val, obj.m_term);
                }
            }
            else {
                // The model value is neither a numeral nor an irrational
                // algebraic number; the trivial constraint silently weakens
                // the Pareto dominance test.
                IF_VERBOSE(5, verbose_stream() << "(opt.pareto :unhandled-objective-value "
                           << val << ")\n");
                result = m.mk_true();
            }
            break;
        case O_MAXSMT: {
            pb_util      pb(m);
            unsigned sz = obj.m_terms.size();
            ptr_vector<expr> terms;
            vector<rational> coeffs;
            for (unsigned i = 0; i < sz; ++i) {
                terms.push_back(obj.m_terms[i]);
                coeffs.push_back(obj.m_weights[i]);
                if (mdl->is_true(obj.m_terms[i])) {
                    k += obj.m_weights[i];
                }
                else {
                    TRACE(opt, tout << (*mdl)(obj.m_terms[i]) << "\n";);
                }
            }
            if (is_ge) {
                result = pb.mk_ge(sz, coeffs.data(), terms.data(), k);
            }
            else {
                result = pb.mk_le(sz, coeffs.data(), terms.data(), k);
            }
            break;
        }
        }
        TRACE(opt, 
              tout << (is_ge?">= ":"<= ") << k << "\n";
              display_objective(tout, obj);
              tout << "\n";
              tout << result << "\n";);
        return result;
    }    

    expr_ref context::mk_ge(expr* t, expr* s) {
        expr_ref result(m);
        if (m_bv.is_bv(t)) {
            result = m_bv.mk_ule(s, t);
        }
        else {
            result = m_arith.mk_ge(t, s);
        }
        return result;
    }

    void context::publish_pareto_result() {
        SASSERT (m_pareto);
        m_pareto->get_model(m_model, m_labels);
        update_bound(true);
        update_bound(false);
        TRACE(opt, model_smt2_pp(tout, m, *m_model.get(), 0););
    }

    // Let f_1, ..., f_n be the objectives, oriented for maximization, and
    // v_i = f_i(mdl). For k = 1, ..., n, replace mdl by a model where f_k
    // attains its maximum over the assertions of s and f_i >= v_i for all i,
    // then update the values v_i. If every maximum is attained, the final
    // model maximizes (f_1, ..., f_n) lexicographically over that set, so no
    // model of the assertions dominates it. On a continuous front the plain
    // climb can instead improve forever by ever smaller steps. On the
    // nlsat-backed solver the loop stops at the first maximum that is not
    // attained; on the opt_solver it leaves mdl unchanged for that objective
    // and moves on to the next one, so the result maximizes only some of the
    // objectives. The step ends when opt.pareto_cone_rlimit is exhausted. In
    // all cases mdl stays a model of the assertions and the values v_i never
    // decrease.
    void context::maximize_in_cone(solver& s, model_ref& mdl) {
        unsigned budget = opt_params(m_params).pareto_cone_rlimit();
        // On the nlsat-backed solver the assertions of s and the constraints
        // f_i >= v_i, with exact algebraic v_i, lie in the fragment nlsat_opt
        // decides. Otherwise s is the opt_solver, whose arithmetic solver
        // maximizes the objectives registered by optsmt. Pushing a resource
        // scope clears the cancellation flag, so do not enter one when the
        // enclosing operation has already been canceled.
        bool on_opt_solver = !m_pareto_exact_comparison && &s == m_opt_solver.get();
        bool supported = m_pareto_exact_comparison || on_opt_solver;
        if (!supported || budget == 0 || !m.inc())
            return;
        expr_ref_vector assertions(m);
        s.get_assertions(assertions);
        // The smt solver may answer sat on quantified assertions without
        // deciding them, and the model check below cannot decide them either.
        if (on_opt_solver && any_of(assertions, [&](expr* f) { return has_quantifiers(f); }))
            return;
        bool external_cancel = false;
        {
            scoped_rlimit limit(m.limit(), budget);
            try {
                for (unsigned i = 0; i < m_objectives.size(); ++i) {
                    bool attained = on_opt_solver
                        ? maximize_objective_in_cone_smt(assertions, i, mdl)
                        : maximize_objective_in_cone(assertions, i, mdl);
                    // On the opt_solver a failed objective leaves mdl as it
                    // was, and the later objectives can still reach the front
                    // from it, for example when the supremum of the first
                    // objective is open in the whole cone.
                    if (!attained && !on_opt_solver)
                        break;
                }
            }
            catch (z3_exception& ex) {
                if (!m.limit().is_canceled())
                    throw;
                IF_VERBOSE(2, verbose_stream() << "(opt.pareto :cone-maximization-interrupted " << ex.what() << ")\n");
            }
            external_cancel = m.limit().get_cancel_msg() == Z3_CANCELED_MSG;
        }
        // Popping the private budget must not swallow a timeout or Ctrl-C.
        if (external_cancel)
            m.limit().cancel();
    }

    // Maximize objective index over the assertions and f_i >= f_i(mdl) for
    // all objectives i. Returns true when the maximum is attained; mdl is then
    // replaced by a model of the assertions where it is attained.
    bool context::maximize_objective_in_cone(expr_ref_vector const& assertions, unsigned index, model_ref& mdl) {
        objective const& obj = m_objectives[index];
        if (obj.m_type != O_MAXIMIZE && obj.m_type != O_MINIMIZE)
            return false;
        mdl->set_model_completion(true);
        expr_ref_vector hard(assertions);
        for (unsigned i = 0; i < m_objectives.size(); ++i)
            hard.push_back(mk_ge(i, mdl));
        expr_ref term(obj.m_term, m);
        if (obj.m_type == O_MINIMIZE)
            term = m_arith.mk_uminus(term);
        rational lower;
        if (!model_value_bound(m_arith, (*mdl)(term), true, lower))
            return false;
        nlsat_opt engine(m, params_ref());
        nlsat_opt::result res(m);
        // Only an attained maximum is used, so skip the supremum and
        // unboundedness proofs, which could take the whole budget.
        lbool r = engine.maximize(hard, term, lower, std::nullopt, opt_params(m_params).optsmt_bisect_rounds(), res, 0, false);
        IF_VERBOSE(2, verbose_stream() << "(opt.pareto :cone-maximum " << index << " " << r
                   << " :attained " << res.m_attained << " :value " << res.m_value << ")\n");
        if (r != l_true || !res.m_attained || !res.m_model)
            return false;
        model_ref candidate = res.m_model;
        candidate->set_model_completion(true);
        for (expr* f : assertions) {
            if (!candidate->is_true(f)) {
                IF_VERBOSE(1, verbose_stream() << "(opt.pareto :cone-model-rejected " << mk_pp(f, m) << ")\n");
                return false;
            }
        }
        mdl = candidate;
        return true;
    }

    // The same on the opt_solver: with f = f_index and b the value of f in
    // the best model so far, assert f > b and, while that is satisfiable,
    // take the model of the check as the new best and let the arithmetic
    // solver maximize f within the branch found. Its model is only a
    // candidate: it is adopted when the solver validated the maximum and
    // the model improves on b. When f > b becomes unsat, b is the maximum
    // and the best model attains it. If the supremum r of a real f in a
    // branch is not attained there, for example because the branch contains
    // a strict dominance constraint f_j > v_j that the cone already implies
    // by f_j >= v'_j with v'_j > v_j, assert f >= r instead; if that is
    // unsat, the maximum is not certified, mdl is left unchanged, and the
    // step moves on to the next objective.
    bool context::maximize_objective_in_cone_smt(expr_ref_vector const& assertions, unsigned index, model_ref& mdl) {
        objective const& obj = m_objectives[index];
        if (obj.m_type != O_MAXIMIZE && obj.m_type != O_MINIMIZE)
            return false;
        if (!m_arith.is_int_real(obj.m_term))
            return false;
        expr_ref term(obj.m_term, m);
        if (obj.m_type == O_MINIMIZE)
            term = m_arith.mk_uminus(term);
        bool is_int = m_arith.is_int(term);
        mdl->set_model_completion(true);
        rational best_value, value;
        if (!m_arith.is_numeral((*mdl)(term), best_value))
            return false;
        opt_solver& s = *m_opt_solver;
        model_ref best = mdl;
        // Adopt the current model of s if it improves on the best value.
        auto adopt = [&]() {
            model_ref candidate;
            s.get_model(candidate);
            if (!candidate)
                return false;
            candidate->set_model_completion(true);
            if (!m_arith.is_numeral((*candidate)(term), value) || value <= best_value)
                return false;
            best = candidate;
            best_value = value;
            return true;
        };
        {
            solver::scoped_push _push(s);
            for (unsigned i = 0; i < m_objectives.size(); ++i)
                s.assert_expr(mk_ge(i, mdl));
            expr_ref improvement(m_arith.mk_gt(term, m_arith.mk_numeral(best_value, is_int)), m);
            bool strict_improvement = true;
            while (true) {
                s.assert_expr(improvement);
                lbool r = s.check_sat(0, nullptr);
                if (r == l_false && strict_improvement)
                    break;
                // The model of the check satisfies the improvement asserted.
                if (r != l_true || !adopt())
                    return false;
                expr_ref blocker(m);
                maximize_result result = s.maximize_objective(obj.m_index, blocker, false, false);
                if (!result.hint.is_finite())
                    return false;
                // Without validation, the model left by the maximization can
                // be an assignment of the relaxation that violates the scope.
                if (result.bound_valid && result.hint_status == l_true)
                    adopt();
                rational supremum = result.hint.get_rational();
                strict_improvement = is_int || result.hint.get_infinitesimal().is_zero() || supremum <= best_value;
                if (strict_improvement)
                    improvement = m_arith.mk_gt(term, m_arith.mk_numeral(best_value, is_int));
                else
                    improvement = m_arith.mk_ge(term, m_arith.mk_numeral(supremum, false));
            }
        }
        if (best == mdl)
            return true;
        for (expr* f : assertions) {
            if (!best->is_true(f)) {
                IF_VERBOSE(1, verbose_stream() << "(opt.pareto :cone-model-rejected " << mk_pp(f, m) << ")\n");
                return false;
            }
        }
        IF_VERBOSE(2, verbose_stream() << "(opt.pareto :cone-maximum " << index << " :value " << best_value << ")\n");
        mdl = best;
        return true;
    }

    // Pick the solver the GIA loop runs on. On a pure NRA problem the
    // dominance and blocking constraints go to an nlsat-backed solver:
    // nlsat decides atoms over irrational algebraic numerals, which the
    // smt core reports unsupported at internalization, so mk_cmp can
    // compare an objective against its exact model value instead of a
    // rounded isolating-interval endpoint (opt.pareto_nlsat to disable).
    solver* context::mk_pareto_solver() {
        opt_params optp(m_params);
        m_pareto_exact_comparison = false;
        if (!optp.pareto_nlsat() || m_has_assumptions)
            return m_solver.get();
        expr_ref_vector terms(m_hard_constraints);
        for (objective const& obj : m_objectives) {
            if (obj.m_type != O_MAXIMIZE && obj.m_type != O_MINIMIZE)
                return m_solver.get();
            if (!m_arith.is_real(obj.m_term))
                return m_solver.get();
            if (!in_nra_fragment(m, m_arith, m_hard_constraints, obj.m_term))
                return m_solver.get();
            terms.push_back(obj.m_term);
        }
        solver* s;
        bool reuse_nlsat_solver = optp.pareto_nlsat_reuse() && can_reuse_nlsat_solver(terms);
        if (reuse_nlsat_solver)
            s = mk_pareto_nlsat_solver(m, m_params);
        else {
            tactic_ref t = mk_qfnra_nlsat_tactic(m, m_params);
            s = mk_tactic2solver(m, t.get(), m_params);
        }
        for (expr* f : m_hard_constraints)
            s->assert_expr(f);
        m_pareto_exact_comparison = true;
        IF_VERBOSE(2, verbose_stream() << "(opt.pareto :solver " << (reuse_nlsat_solver ? "incremental-nlsat" : "qfnra-nlsat") << ")\n");
        return s;
    }

    lbool context::execute_pareto() {
        if (!m_pareto) {
            m_pareto_unknown.clear();
            set_pareto(alloc(gia_pareto, m, *this, mk_pareto_solver(), m_params));
        }
        lbool is_sat = (*(m_pareto.get()))();
        if (is_sat != l_true) {
            if (is_sat == l_undef)
                m_pareto_unknown = m_pareto->reason_unknown();
            if (m_pareto_exact_comparison) {
                statistics stats;
                m_pareto->collect_statistics(stats);
                add_statistics(stats);
            }
            set_pareto(nullptr);
        }
        if (is_sat == l_true) {
            publish_pareto_result();
        }
        return is_sat;
    }


    std::string context::reason_unknown() const { 
        if (!m.inc()) {
            return Z3_CANCELED_MSG;
        }
        if (!m_pareto_unknown.empty())
            return m_pareto_unknown;
        if (m_unknown != "unknown")
            return m_unknown;
        if (m_solver.get()) {
            return m_solver->reason_unknown();
        }
        return m_unknown;
    }

    void context::set_reason_unknown(char const* msg) {
        m_unknown = msg;
        if (m_solver)
            m_solver->set_reason_unknown(msg);
    }

    void context::display_bounds(std::ostream& out, bounds_t const& b) const {
        for (unsigned i = 0; i < m_objectives.size(); ++i) {
            objective const& obj = m_objectives[i];
            display_objective(out, obj);
            auto [lower, upper] = b[i];
            if (obj.m_type == O_MAXIMIZE) {
                out << " |-> [" << lower << ":" << upper << "]\n";
            }
            else {
                out << " |-> [" << -upper << ":" << -lower << "]\n";
            }
        }        
    }

    solver& context::get_solver() { 
        return *m_solver.get(); 
    }

    void context::init_solver() {
        setup_arith_solver();
        m_sat_solver = nullptr;
        m_opt_solver = alloc(opt_solver, m, m_params, *m_fm);
        m_opt_solver->set_logic(m_logic);
        m_solver = m_opt_solver.get();
        m_opt_solver->ensure_pb();    
    }

    void context::setup_arith_solver() {
        opt_params p(m_params);        
        if (p.optsmt_engine() == symbol("symba") ||
            p.optsmt_engine() == symbol("farkas")) {
            m_params.set_uint("arith.solver", static_cast<unsigned>(arith_solver_id::AS_OPTINF));
        }
    }

    void context::initialize_value(expr* var, expr* value) {
        m_scoped_state.m_values.push_back({expr_ref(var, m), expr_ref(value, m)});
    }


    /**
     * Set the solver to the SAT core.
     * It requres:
     * - either EUF is enabled or the query is finite domain.
     * - it is a MaxSAT query because linear optimiation is not exposed over the EUF core.
     *   - opt_solver relies on features from the legacy core.
     * - the MaxSAT engine does not depend on old core features (branch and bound solver for MaxSAT)
     * - proofs are not enabled
     * Relaxation of these filters are possible by adding functionality to the new core.
     * - Pareto optimizaiton might already be possible with EUF = true
     * - optsmt needs to be disetangled from the legacy core
     */
    void context::update_solver() {
        sat_params p(m_params);
        if (!p.euf() && (!m_enable_sat || !probe_fd())) 
            return;
        
        if (!is_maxsat_query())
            return;

        if (m_maxsat_engine != symbol("maxres") && 
            m_maxsat_engine != symbol("maxresw") &&
            m_maxsat_engine != symbol("rc2") &&
            m_maxsat_engine != symbol("rc2tot") &&
            m_maxsat_engine != symbol("rc2bin") &&
            m_maxsat_engine != symbol("maxres-bin") &&
            m_maxsat_engine != symbol("maxres-bin-delay") &&
            m_maxsat_engine != symbol("pd-maxres") &&
            m_maxsat_engine != symbol("bcd2") &&
            m_maxsat_engine != symbol("sls")) {
            return;
        }
        
        if (opt_params(m_params).priority() == symbol("pareto")) 
            return;
        
        if (m.proofs_enabled()) 
            return;
        
        m_params.set_bool("minimize_core_partial", true);
        m_params.set_bool("minimize_core", true);
        m_sat_solver = mk_inc_sat_solver(m, m_params);
        expr_ref_vector fmls(m);
        get_solver().get_assertions(fmls);
        m_sat_solver->assert_expr(fmls);
        m_solver = m_sat_solver.get();
    }

    void context::enable_sls(bool force) {
        if ((force || m_enable_sls) && m_sat_solver.get()) {
            m_params.set_bool("optimize_model", true);
            m_sat_solver->updt_params(m_params);
        }
    }

    struct context::is_fd {
        struct found_fd {};
        ast_manager& m;
        pb_util      pb;
        bv_util      bv;
        is_fd(ast_manager& m): m(m), pb(m), bv(m) {}
        void operator()(var *) { throw found_fd(); }
        void operator()(quantifier *) { throw found_fd(); }
        void operator()(app *n) {
            family_id fid = n->get_family_id();
            if (fid != m.get_basic_family_id() &&
                fid != pb.get_family_id() &&
                fid != bv.get_family_id() &&
                (!is_uninterp_const(n) || (!m.is_bool(n) && !bv.is_bv(n)))) {
                throw found_fd();
            }
        }        
    };

    bool context::is_maxsat_query() {
        for (objective& obj : m_objectives) 
            if (obj.m_type != O_MAXSMT)
                return false;
        return true;
    }

    bool context::probe_fd() {
        expr_fast_mark1 visited;
        is_fd proc(m);
        if (!is_maxsat_query())
            return false;
        try {            
            for (objective& obj : m_objectives) {
                maxsmt& ms = *m_maxsmts.find(obj.m_id);
                for (unsigned j = 0; j < ms.size(); ++j) 
                    quick_for_each_expr(proc, visited, ms[j]);
            }
            unsigned sz = get_solver().get_num_assertions();
            for (unsigned i = 0; i < sz; ++i) 
                quick_for_each_expr(proc, visited, get_solver().get_assertion(i));
            for (expr* f : m_hard_constraints) 
                quick_for_each_expr(proc, visited, f);
        }
        catch (const is_fd::found_fd &) {
            return false;
        }
        return true;
    }

    struct context::is_propositional_fn {
        struct found {};
        ast_manager& m;
        is_propositional_fn(ast_manager& m): m(m) {}
        void operator()(var *) { throw found(); }
        void operator()(quantifier *) { throw found(); }
        void operator()(app *n) {
            family_id fid = n->get_family_id();
            if (fid != m.get_basic_family_id() &&
                !is_uninterp_const(n)) {
                throw found();
            }
        }        
    };

    bool context::is_propositional(expr* p) {
        expr* np;
        if (is_uninterp_const(p) || (m.is_not(p, np) && is_uninterp_const(np))) {
            return true;
        }
        is_propositional_fn proc(m);
        expr_fast_mark1 visited;
        try {
            quick_for_each_expr(proc, visited, p);
        }
        catch (const is_propositional_fn::found &) {
            return false;
        }
        return true;
    }


    void context::add_maxsmt(symbol const& id, unsigned index) {
        maxsmt* ms = alloc(maxsmt, *this, index);
        ms->updt_params(m_params);
        m_maxsmts.insert(id, ms);        
    }

    bool context::is_numeral(expr* e, rational & n) const {
        unsigned sz;
        return m_arith.is_numeral(e, n) || m_bv.is_numeral(e, n, sz);
    }

    void context::normalize(expr_ref_vector const& asms) {
        expr_ref_vector fmls(m);
        m_model_converter = nullptr;
        to_fmls(fmls);
        // A timeout or Ctrl-C during quantifier elimination is raised again
        // only after from_fmls, which would throw otherwise; optimize then
        // reports unknown.
        bool canceled = !eliminate_quantifiers(fmls);
        if (!canceled) {
            simplify_fmls(fmls, asms);
            while (asms.empty() && simplify_min_max_of_sums(fmls))
                simplify_fmls(fmls, asms);
        }
        from_fmls(fmls);
        if (canceled)
            m.limit().cancel();
    }

    namespace {
        // Formulas over Boolean connectives, quantifiers, and linear
        // arithmetic whose integer or real constants and bound variables
        // are all of one sort. The constants seen are collected.
        class linear_arith_fragment {
            ast_manager&             m;
            arith_util               a;
            bool                     m_has_int = false;
            bool                     m_has_real = false;
            bool                     m_has_mod_div = false;
            obj_hashtable<func_decl> m_constants;

            bool check_sort(sort* s) {
                if (m.is_bool(s))
                    return true;
                if (a.is_int(s))
                    m_has_int = true;
                else if (a.is_real(s))
                    m_has_real = true;
                else
                    return false;
                return true;
            }

            bool check_app(app* e) {
                rational divisor;
                if (a.is_numeral(e))
                    return true;
                if (is_uninterp_const(e)) {
                    m_constants.insert(e->get_decl());
                    return check_sort(e->get_sort());
                }
                if (e->get_family_id() == m.get_basic_family_id())
                    return true;
                if (e->get_family_id() != a.get_family_id())
                    return false;
                switch (e->get_decl_kind()) {
                case OP_LE: case OP_GE: case OP_LT: case OP_GT:
                case OP_ADD: case OP_SUB: case OP_UMINUS:
                    return true;
                case OP_MUL: {
                    unsigned num_terms = 0;
                    for (expr* arg : *e)
                        if (!a.is_numeral(arg))
                            ++num_terms;
                    return num_terms <= 1;
                }
                case OP_IDIV: case OP_MOD:
                    m_has_mod_div = true;
                    return a.is_numeral(e->get_arg(1), divisor) && !divisor.is_zero();
                case OP_DIV:
                    return a.is_numeral(e->get_arg(1), divisor) && !divisor.is_zero();
                default:
                    return false;
                }
            }

        public:
            linear_arith_fragment(ast_manager& m): m(m), a(m) {}

            bool contains(expr* f) {
                ast_mark visited;
                ptr_buffer<expr> todo;
                todo.push_back(f);
                while (!todo.empty()) {
                    expr* e = todo.back();
                    todo.pop_back();
                    if (visited.is_marked(e))
                        continue;
                    visited.mark(e, true);
                    if (is_var(e)) {
                        if (!check_sort(e->get_sort()))
                            return false;
                    }
                    else if (is_quantifier(e)) {
                        quantifier* q = to_quantifier(e);
                        if (is_lambda(q))
                            return false;
                        for (unsigned i = 0; i < q->get_num_decls(); ++i)
                            if (!check_sort(q->get_decl_sort(i)))
                                return false;
                        todo.push_back(q->get_expr());
                    }
                    else {
                        app* ap = to_app(e);
                        if (!check_app(ap))
                            return false;
                        for (expr* arg : *ap)
                            todo.push_back(arg);
                    }
                }
                return !(m_has_int && m_has_real);
            }

            obj_hashtable<func_decl> const& constants() const { return m_constants; }

            // Whether the formula contains integer div or mod.
            bool has_mod_div() const { return m_has_mod_div; }
        };

        // The arithmetic plugin of the qe tactic does not eliminate
        // variables correctly from some formulas with mod (for example, a
        // negative divisor, or a positive one with an offset inside mod).
        // Before elimination, each integer (div t k) and (mod t k) inside a
        // quantifier is replaced by a fresh variable of that quantifier:
        // t = k q + r and 0 <= r < |k| define q = (div t k) and
        // r = (mod t k) uniquely, so binding q and r existentially (under
        // exists) or universally with the definition as premise (under
        // forall) gives an equivalent formula in pure linear arithmetic.
        class mod_div_purifier {
            ast_manager&          m;
            arith_util            a;
            obj_map<expr, expr*>  m_cache;
            expr_ref_vector       m_pinned;

            expr* pin(expr* e) {
                m_pinned.push_back(e);
                return e;
            }

            // Replaces div and mod outside nested quantifiers of the
            // instantiated body e. The quotient and remainder of each (t, k)
            // are added to vars and their definitions to defs.
            expr* replace(expr* e, obj_map<expr, expr*>& cache, obj_map<expr, std::pair<app*, app*>>& divisions,
                          app_ref_vector& vars, expr_ref_vector& defs) {
                expr* r = nullptr;
                if (!is_app(e))
                    return e;
                if (cache.find(e, r))
                    return r;
                app* ap = to_app(e);
                ptr_buffer<expr> args;
                for (expr* arg : *ap)
                    args.push_back(replace(arg, cache, divisions, vars, defs));
                r = pin(m.mk_app(ap->get_decl(), args.size(), args.data()));
                rational k;
                if ((a.is_mod(r) || a.is_idiv(r)) && a.is_numeral(args[1], k) && !k.is_zero()) {
                    expr* key = pin(a.mk_mod(args[0], args[1]));
                    std::pair<app*, app*> qr;
                    if (!divisions.find(key, qr)) {
                        qr.first = m.mk_fresh_const("q", a.mk_int());
                        qr.second = m.mk_fresh_const("r", a.mk_int());
                        vars.push_back(qr.first);
                        vars.push_back(qr.second);
                        defs.push_back(m.mk_eq(args[0], a.mk_add(a.mk_mul(a.mk_int(k), qr.first), qr.second)));
                        defs.push_back(a.mk_ge(qr.second, a.mk_int(0)));
                        defs.push_back(a.mk_lt(qr.second, a.mk_int(abs(k))));
                        divisions.insert(key, qr);
                    }
                    r = a.is_mod(r) ? qr.second : qr.first;
                }
                cache.insert(e, r);
                return r;
            }

        public:
            mod_div_purifier(ast_manager& m): m(m), a(m), m_pinned(m) {}

            expr* operator()(expr* e) {
                expr* r = nullptr;
                if (is_var(e))
                    return e;
                if (m_cache.find(e, r))
                    return r;
                if (is_quantifier(e)) {
                    quantifier* q = to_quantifier(e);
                    unsigned n = q->get_num_decls();
                    app_ref_vector vars(m);
                    for (unsigned i = 0; i < n; ++i)
                        vars.push_back(m.mk_fresh_const(q->get_decl_name(i), q->get_decl_sort(i)));
                    expr_ref body = instantiate(m, q, (expr* const*) vars.data());
                    body = (*this)(body);
                    obj_map<expr, expr*> cache;
                    obj_map<expr, std::pair<app*, app*>> divisions;
                    expr_ref_vector defs(m);
                    body = replace(body, cache, divisions, vars, defs);
                    if (!defs.empty())
                        body = is_forall(q) ? m.mk_implies(mk_and(defs), body) : m.mk_and(mk_and(defs), body);
                    body = expr_abstract(vars, body);
                    ptr_buffer<sort> sorts;
                    buffer<symbol> names;
                    for (app* v : vars) {
                        sorts.push_back(v->get_sort());
                        names.push_back(v->get_decl()->get_name());
                    }
                    for (unsigned i = 0; i < n; ++i)
                        names[i] = q->get_decl_name(i);
                    r = pin(m.mk_quantifier(q->get_kind(), vars.size(), sorts.data(), names.data(), body));
                }
                else {
                    app* ap = to_app(e);
                    ptr_buffer<expr> args;
                    for (expr* arg : *ap)
                        args.push_back((*this)(arg));
                    r = pin(m.mk_app(ap->get_decl(), args.size(), args.data()));
                }
                m_cache.insert(e, r);
                return r;
            }
        };

        // The quantifier-free formula that tactic t finds for f, or null if
        // t fails or the result is not a formula of the fragment over the
        // given constants.
        expr_ref eliminate_with(ast_manager& m, tactic& t, expr* f, obj_hashtable<func_decl> const& constants) {
            goal_ref g = alloc(::goal, m, false, false);
            g->assert_expr(f);
            goal_ref_buffer goals;
            try {
                t(g, goals);
            }
            catch (z3_exception& ex) {
                IF_VERBOSE(2, verbose_stream() << "(opt.elim-quantifiers :failed " << t.name() << " " << ex.what() << ")\n");
                return expr_ref(m);
            }
            if (goals.size() != 1)
                return expr_ref(m);
            expr_ref_vector conjuncts(m);
            goals[0]->get_formulas(conjuncts);
            expr_ref result = mk_and(conjuncts);
            linear_arith_fragment output(m);
            if (has_quantifiers(result) || !output.contains(result))
                return expr_ref(m);
            for (func_decl* c : output.constants())
                if (!constants.contains(c))
                    return expr_ref(m);
            return result;
        }
    }

    // A hard constraint that quantifies over linear integer or linear real
    // arithmetic is replaced by a quantifier-free formula found for it by
    // quantifier elimination. The two are equivalent over the free constants,
    // so the optimum and the models of the free constants are unchanged.
    // Constraints for which no such formula is found within
    // opt.elim_quantifiers_rlimit are kept. The outcome for each constraint
    // is remembered, so later check-sat calls do not repeat the work.
    // Returns false if a timeout or Ctrl-C arrived; the caller must raise
    // it again, because popping the private budget clears it.
    bool context::eliminate_quantifiers(expr_ref_vector& fmls) {
        unsigned budget = opt_params(m_params).elim_quantifiers_rlimit();
        if (budget == 0 || !m.inc())
            return true;
        if (budget != m_elim_quantifiers_budget) {
            m_elim_quantifiers_cache.reset();
            m_elim_quantifiers_pinned.reset();
            m_elim_quantifiers_budget = budget;
        }
        bool external_cancel = false;
        {
            // Pushing a resource scope clears the cancellation flag.
            scoped_rlimit limit(m.limit(), budget);
            for (unsigned i = 0; i < fmls.size(); ++i) {
                expr* f = fmls.get(i);
                expr* cached = nullptr;
                if (m_elim_quantifiers_cache.find(f, cached)) {
                    fmls[i] = cached;
                    continue;
                }
                if (!m.inc() || !has_quantifiers(f) || is_objective(f))
                    continue;
                expr_ref result = eliminate_quantifiers(f);
                // A constraint that failed because of a timeout or Ctrl-C
                // may succeed next time.
                if (result.get() == f && !m.inc() && m.limit().get_cancel_msg() == Z3_CANCELED_MSG)
                    continue;
                m_elim_quantifiers_pinned.push_back(f);
                m_elim_quantifiers_pinned.push_back(result);
                m_elim_quantifiers_cache.insert(f, result);
                fmls[i] = result;
            }
            external_cancel = m.limit().get_cancel_msg() == Z3_CANCELED_MSG;
        }
        return !external_cancel;
    }

    // The quantifier-free equivalent of f, or f itself. Neither the qe
    // tactic nor the model-based qe_rec tactic is correct on every linear
    // integer formula, so both run, and a result is used only if a
    // quantifier-free check proves the two results equivalent.
    expr_ref context::eliminate_quantifiers(expr* f) {
        expr_ref g(f, m), result(m);
        linear_arith_fragment input(m);
        try {
            // Fold numerals such as (- 1) and (/ 1.0 2.0).
            th_rewriter rw(m);
            rw(g);
            if (!input.contains(g))
                return expr_ref(f, m);
            expr_ref pure(g);
            if (input.has_mod_div()) {
                mod_div_purifier purify(m);
                pure = purify(g);
            }
            // qe_rec gives up on some div and mod terms, for example with a
            // negative divisor, but not on their purified form.
            tactic_ref qe_rec = mk_qe_rec_tactic(m, params_ref());
            expr_ref r1 = eliminate_with(m, *qe_rec, g, input.constants());
            if (!r1 && pure != g && m.inc())
                r1 = eliminate_with(m, *qe_rec, pure, input.constants());
            if (!r1) {
                IF_VERBOSE(2, verbose_stream() << "(opt.elim-quantifiers :failed qe_rec)\n");
                return expr_ref(f, m);
            }
            tactic_ref qe = mk_qe_tactic(m, params_ref());
            expr_ref r2 = eliminate_with(m, *qe, pure, input.constants());
            if (!r2)
                return expr_ref(f, m);
            ref<solver> s = mk_smt_solver(m, params_ref(), symbol::null);
            s->assert_expr(m.mk_not(m.mk_eq(r1, r2)));
            lbool differ = s->check_sat(0, nullptr);
            if (differ != l_false) {
                IF_VERBOSE(2, verbose_stream() << "(opt.elim-quantifiers :failed "
                           << (differ == l_true ? "results differ" : "equivalence check unknown") << ")\n");
                return expr_ref(f, m);
            }
            result = get_num_exprs(r2) < get_num_exprs(r1) ? r2 : r1;
        }
        catch (z3_exception& ex) {
            IF_VERBOSE(2, verbose_stream() << "(opt.elim-quantifiers :failed " << ex.what() << ")\n");
            return expr_ref(f, m);
        }
        IF_VERBOSE(2, verbose_stream() << "(opt.elim-quantifiers " << mk_bounded_pp(result, m, 2) << ")\n");
        return result;
    }

    void context::simplify_fmls(expr_ref_vector& fmls, expr_ref_vector const& asms) {
        if (m_is_clausal) {
            return;
        }

        goal_ref g(alloc(goal, m, true, !asms.empty()));
        for (expr* fml : fmls) 
            g->assert_expr(fml);
        for (expr * a : asms) 
            g->assert_expr(a, a);
        params_ref som_params(m_params);
        som_params.set_bool("som", true);
        tactic_ref tac0 = 
            and_then(mk_simplify_tactic(m, som_params), 
                     mk_propagate_values_tactic(m),
                     m_incremental ? mk_skip_tactic() : mk_solve_eqs_tactic(m),
                     mk_simplify_tactic(m));   
        opt_params optp(m_params);
        tactic_ref tac1, tac2, tac3, tac4;
        bool has_dep = false;
        for (unsigned i = 0; !has_dep && i < g->size(); ++i) {
            ptr_vector<expr> deps;
            expr_dependency_ref core(g->dep(i), m);
            m.linearize(core, deps);           
            has_dep |= !deps.empty();
        }
        if (optp.elim_01() && m_logic.is_null() && !has_dep && !m_incremental) {
            tac1 = mk_dt2bv_tactic(m);
            tac2 = mk_lia2card_tactic(m);
            tac3 = mk_eq2bv_tactic(m);
            params_ref lia_p;
            lia_p.set_bool("compile_equality", optp.pb_compile_equality());
            tac2->updt_params(lia_p);
            set_simplify(and_then(tac0.get(), tac1.get(), tac2.get(), tac3.get(), mk_simplify_tactic(m)));
        }
        else {
            set_simplify(tac0.get());
        }
        goal_ref_buffer result;
        TRACE(opt, g->display(tout););
        (*m_simplify)(g, result); 
        SASSERT(result.size() == 1);
        goal* r = result[0];
        m_model_converter = concat(m_model_converter.get(), r->mc());
        CTRACE(opt, r->mc(), r->mc()->display(tout););
        fmls.reset();
        expr_ref tmp(m);
        for (unsigned i = 0; i < r->size(); ++i) {
            if (asms.empty()) {
                fmls.push_back(r->form(i));
                continue;
            }

            ptr_vector<expr> deps;
            expr_dependency_ref core(r->dep(i), m);
            m.linearize(core, deps);
            if (deps.empty())
                fmls.push_back(r->form(i));                
            else if (deps.size() == 1 && deps[0] == r->form(i))
                continue;
            else if (is_objective(r->form(i)))
                fmls.push_back(r->form(i));
            else
                fmls.push_back(m.mk_implies(mk_and(m, deps), r->form(i)));
        }        
        if (r->inconsistent()) {
            ptr_vector<expr> core_elems;
            expr_dependency_ref core(r->dep(0), m);
            m.linearize(core, core_elems);
            m_core.append(core_elems.size(), core_elems.data());
        }
    }

    bool context::is_objective(expr* fml) {
        return is_app(fml) && m_objective_fns.contains(to_app(fml)->get_decl());
    }

    bool context::is_maximize(expr* fml, app_ref& term, expr_ref& orig_term, unsigned& index) {
        if (is_app(fml) && m_objective_fns.find(to_app(fml)->get_decl(), index) && 
            m_objectives[index].m_type == O_MAXIMIZE) {
            term = to_app(to_app(fml)->get_arg(0));
            orig_term = m_objective_orig.find(to_app(fml)->get_decl());
            return true;
        }
        return false;
    }

    bool context::is_minimize(expr* fml, app_ref& term, expr_ref& orig_term, unsigned& index) {
        if (is_app(fml) && m_objective_fns.find(to_app(fml)->get_decl(), index) && 
            m_objectives[index].m_type == O_MINIMIZE) {
            term = to_app(to_app(fml)->get_arg(0));
            orig_term = m_objective_orig.find(to_app(fml)->get_decl());
            return true;
        }
        return false;
    }

    bool context::simplify_min_max_of_sums(expr_ref_vector& fmls) {
        // Recursive definitions may contain objective dependencies outside the asserted ASTs.
        if (recfun::util(m).has_rec_defs())
            return false;
        bool simplified = false;
        bool progress = true;
        while (progress) {
            progress = false;
            for (auto f : fmls) {
                if (is_min_max_of_sums(f, fmls)) {
                    progress = true;
                    simplified = true;
                    break;
                }
            }                
        }
        return simplified;
    }

    bool context::is_min_max_of_sums(expr* fml, expr_ref_vector& fmls) {
        app_ref term(m);        
        expr_ref orig_term(m);
        unsigned index = 0;
        bool is_max = is_maximize(fml, term, orig_term, index);
        bool is_min = !is_max && is_minimize(fml, term, orig_term, index);
        if (!is_max && !is_min)
            return false;
        // Other applications may alias terms that do not syntactically contain the objective.
        if (!is_uninterp_const(term))
            return false;
        ptr_vector<expr> _fmls(fmls.size(), fmls.data());
        expr_mark mark;
        mark_occurs(_fmls, term, mark);
        unsigned max_cardinality = 0, min_cardinality = UINT_MAX;
        expr_ref_vector cardinalities(m);
        arith_util a(m);
        expr *x = nullptr, *y = nullptr, *cnd = nullptr, *th = nullptr, *el = nullptr;
        rational n;
        auto is_zero_one = [&](expr *t) -> bool {
            return m.is_ite(t, cnd, th, el) && a.is_numeral(th, n) && 
                    (n == 1 || n == 0) && a.is_numeral(el, n) &&
                    (n == 1 || n == 0);
        };
        auto is_cardinality = [&](expr *t) {
            if (mark.is_marked(t))
                return false;
            bool is_zo = is_zero_one(t);
            if (!is_zo && !a.is_add(t))
                return false;
            if (!is_zo && !all_of(*to_app(t), is_zero_one))
                return false;
            cardinalities.push_back(t);
            unsigned cardinality = is_zo ? 1 : to_app(t)->get_num_args();
            max_cardinality = std::max(max_cardinality, cardinality);
            min_cardinality = std::min(min_cardinality, cardinality);
            return true;
        };
        auto is_lower_bound = [&](expr *f) {
            // TODO pattern match against a.is_ge(f, y, x) too or something more general
            return a.is_le(f, x, y) && x == term && is_cardinality(y);
        };
        auto is_upper_bound = [&](expr *f) {
            return a.is_ge(f, x, y) && x == term && is_cardinality(y);
        };

        for (auto f : fmls) {
            if (fml == f)
                continue;
            if (!mark.is_marked(f))
                continue;
            if (is_max && is_lower_bound(f))
                continue;
            if (!is_max && is_upper_bound(f))
                continue;            
            return false;
        }
        if (min_cardinality == UINT_MAX)
            return false;
        expr_ref_vector new_fmls(m);
        expr_ref_vector soft(m);
        unsigned num_thresholds = is_max ? min_cardinality : max_cardinality;
        for (unsigned k = 1; k <= num_thresholds; ++k) {
            auto p_k = m.mk_fresh_const("p", m.mk_bool_sort());
            expr_ref one(a.mk_numeral(rational(1), term->get_sort()), m);
            expr_ref zero(a.mk_numeral(rational(0), term->get_sort()), m);
            soft.push_back(m.mk_ite(p_k, one, zero));
            for (auto c : cardinalities)
                // p_k => c >= k
                if (is_max)
                    new_fmls.push_back(m.mk_implies(p_k, a.mk_ge(c, a.mk_int(k))));
                // c >= k => p_k
                else
                    new_fmls.push_back(m.mk_implies(a.mk_ge(c, a.mk_int(k)), p_k));
        }
        // min x | x >= c_i, min sum p_k : /\_i c_i >= k => p_k
        // max x | x <= c_i, max sum p_k : /\_i p_k => c_i >= k 
        app_ref sum(a.mk_add(soft.size(), soft.data()), m);
        new_fmls.push_back(m.mk_eq(term, sum));
        if (is_max)
            new_fmls.push_back(mk_maximize(index, sum));
        else
            new_fmls.push_back(mk_minimize(index, sum));
        unsigned j = 0;
        for (auto f : fmls) 
            if (!mark.is_marked(f))
                fmls[j++] = f;
        fmls.shrink(j);
        fmls.append(new_fmls);
        return true;
    }

    bool context::is_maxsat(expr* fml, expr_ref_vector& terms, 
                            vector<rational>& weights, rational& offset, 
                            bool& neg, symbol& id, expr_ref& orig_term, unsigned& index) {
        if (!is_app(fml))
            return false;
        neg = false;
        orig_term = nullptr;
        index = 0;
        app* a = to_app(fml);
        
        if (m_objective_fns.find(a->get_decl(), index) && m_objectives[index].m_type == O_MAXSMT) {
            for (unsigned i = 0; i < a->get_num_args(); ++i) {
                expr_ref arg(a->get_arg(i), m);
                rational weight = m_objectives[index].m_weights[i];
                if (weight.is_neg()) {
                    weight.neg();
                    arg = mk_not(m, arg);
                    offset -= weight;
                }
                if (m.is_true(arg)) {
                    IF_VERBOSE(5, verbose_stream() << weight << ": " << mk_pp(m_objectives[index].m_terms[i].get(), m) << " |-> true\n";);
                }
                else if (weight.is_zero()) {
                    // skip
                }
                else if (m.is_false(arg)) {
                    IF_VERBOSE(5, verbose_stream() << weight << ": " << mk_pp(m_objectives[index].m_terms[i].get(), m) << " |-> false\n";);
                    offset += weight;
                }
                else {
                    terms.push_back(arg);
                    weights.push_back(weight);
                }
            } 
            id = m_objectives[index].m_id;
            return true;
        }
        app_ref term(m);
        offset = rational::zero();
        bool is_max = is_maximize(fml, term, orig_term, index);
        bool is_min = !is_max && is_minimize(fml, term, orig_term, index);
        if (!is_max && !is_min)
            return false;
        if (is_min && get_pb_sum(term, terms, weights, offset)) {
            TRACE(opt, tout << "try to convert minimization\n" << mk_pp(term, m) << "\n";);
            // minimize 2*x + 3*y 
            // <=>
            // (assert-soft (not x) 2)
            // (assert-soft (not y) 3)
            //
            for (unsigned i = 0; i < weights.size(); ++i) {
                if (weights[i].is_neg()) {
                    offset += weights[i];
                    weights[i].neg();
                }
                else {
                    terms[i] = mk_not(m, terms[i].get());
                }
            }
            TRACE(opt, 
                  tout << "Convert minimization " << orig_term << "\n";
                  tout << "to maxsat: " << term << "\n";
                  for (unsigned i = 0; i < weights.size(); ++i) {
                      tout << mk_pp(terms.get(i), m) << ": " << weights[i] << "\n";
                  }
                  tout << "offset: " << offset << "\n";
                  );
            std::ostringstream out;
            out << mk_bounded_pp(orig_term, m, 2) << ':' << index;
            id = symbol(out.str());
            return true;
        }
        if (is_max && get_pb_sum(term, terms, weights, offset)) {
            TRACE(opt, tout << "try to convert maximization " << mk_pp(term, m) << "\n";);
            // maximize 2*x + 3*y - z 
            // <=>
            // (assert-soft x 2)
            // (assert-soft y 3)
            // (assert-soft (not z) 1)
            // offset := 6
            // maximize = offset - penalty
            // 
            for (unsigned i = 0; i < weights.size(); ++i) {
                if (weights[i].is_neg()) {
                    weights[i].neg();
                    terms[i] = mk_not(m, terms[i].get());
                }
                offset += weights[i];
            }
            neg = true;
            std::ostringstream out;
            out << mk_bounded_pp(orig_term, m) << ':' << index;
            id = symbol(out.str());
            return true;
        }
        if ((is_max || is_min) && m_bv.is_bv(term)) {
            offset.reset();
            unsigned bv_size = m_bv.get_bv_size(term);
            expr_ref val(m);
            val = m_bv.mk_numeral(is_max, 1);
            for (unsigned i = 0; i < bv_size; ++i) {
                rational w = power(rational(2),i);
                weights.push_back(w);
                terms.push_back(m.mk_eq(val, m_bv.mk_extract(i, i, term)));
                if (is_max) {
                    offset += w;
                }
            }
            neg = is_max;
            std::ostringstream out;
            out << mk_bounded_pp(orig_term, m, 2) << ':' << index;
            id = symbol(out.str());
            return true;
        }
        return false;
    }

    expr* context::mk_objective_fn(unsigned index, objective_t ty, unsigned sz, expr*const* args) {
        ptr_vector<sort> domain;
        for (unsigned i = 0; i < sz; ++i) {
            domain.push_back(args[i]->get_sort());
        }
        char const* name = "";
        switch(ty) {
        case O_MAXIMIZE: name = "maximize"; break;
        case O_MINIMIZE: name = "minimize"; break;
        case O_MAXSMT: name = "maxsat"; break;
        }
        func_decl* f = m.mk_fresh_func_decl(name,"", domain.size(), domain.data(), m.mk_bool_sort());
        m_objective_fns.insert(f, index);
        m_objective_refs.push_back(f);
        m_objective_orig.insert(f, sz > 0 ? args[0] : nullptr);
        if (sz > 0)
            m_objective_refs.push_back(args[0]);
        return m.mk_app(f, sz, args);
    }

    expr* context::mk_maximize(unsigned index, app* t) {
        expr* t_ = t;
        return mk_objective_fn(index, O_MAXIMIZE, 1, &t_);
    }

    expr* context::mk_minimize(unsigned index, app* t) {
        expr* t_ = t;
        return mk_objective_fn(index, O_MINIMIZE, 1, &t_);
    }

    expr* context::mk_maxsat(unsigned index, unsigned num_fmls, expr* const* fmls) {
        return mk_objective_fn(index, O_MAXSMT, num_fmls, fmls);
    }

    void context::from_fmls(expr_ref_vector const& fmls) {
        TRACE(opt, tout << fmls << "\n";);
        m_hard_constraints.reset();
        for (expr * fml : fmls) {
            app_ref tr(m);
            expr_ref orig_term(m);
            expr_ref_vector terms(m);
            vector<rational> weights;
            rational offset(0);
            unsigned index = 0;
            symbol id;
            bool neg;
            if (is_maxsat(fml, terms, weights, offset, neg, id, orig_term, index)) {
                objective& obj = m_objectives[index];

                if (obj.m_type != O_MAXSMT) {
                    // change from maximize/minimize.
                    obj.m_id = id;
                    obj.m_type = O_MAXSMT;
                    SASSERT(!m_maxsmts.contains(id));
                    add_maxsmt(id, index);
                }
                mk_atomic(terms);
                SASSERT(obj.m_id == id);
                obj.m_term = orig_term?to_app(orig_term):nullptr;
                obj.m_terms.reset();
                obj.m_terms.append(terms);
                obj.m_weights.reset();
                obj.m_weights.append(weights);
                obj.m_adjust_value.set_offset(offset);
                obj.m_adjust_value.set_negate(neg);
                TRACE(opt, tout << "maxsat: " << neg << " " << id << " offset: " << offset << "\n";
                      tout << terms << "\n";);
            }
            else if (is_maximize(fml, tr, orig_term, index)) {
                purify(tr);
                m_objectives[index].m_term = tr;
            }
            else if (is_minimize(fml, tr, orig_term, index)) {
                purify(tr);
                m_objectives[index].m_term = tr;
                m_objectives[index].m_adjust_value.set_negate(true);
            }
            else {

                m_hard_constraints.push_back(fml);
            }
        }
        // fix types of objectives:
        for (objective & obj : m_objectives) {
            expr* t = obj.m_term;
            switch(obj.m_type) {
            case O_MINIMIZE:
            case O_MAXIMIZE:
                if (!m_arith.is_int(t) && !m_arith.is_real(t)) {
                    obj.m_term = m_arith.mk_numeral(rational(0), true);
                }
                break;
            default:
                break;
            }
        }
    }


    void context::model_updated(model* md) {
        model_ref mdl = md;
        set_model(mdl);
    }

    rational context::adjust(unsigned id, rational const& v) {
        return m_objectives[id].m_adjust_value(v);
    }

    void context::add_offset(unsigned id, rational const& o) {
        m_objectives[id].m_adjust_value.add_offset(o);
    }
    
    bool context::verify_model(unsigned index, model* md, rational const& _v) {
        rational r;
        app_ref term = m_objectives[index].m_term;
        if (!term) {
            return true;
        }
        rational v = m_objectives[index].m_adjust_value(_v);
        expr_ref val(m);
        model_ref mdl = md->copy();
        fix_model(mdl);
        mdl->set_model_completion(true);
        val = (*mdl)(term);
        unsigned bvsz;
        if (!m_arith.is_numeral(val, r) && !m_bv.is_numeral(val, r, bvsz)) {
            TRACE(opt, tout << "model does not evaluate objective to a value but instead " << val << "\n";
                  tout << *mdl << "\n";
                  );
            return false;
        }
        if (r != v) {
            TRACE(opt, tout << "Out of bounds: " << term << " " << val << " != " << v << "\n";);
            return false;
        }
        else {
            TRACE(opt, tout << "validated: " << term << " = " << val << "\n";);
        }
        return true;
    }

    void context::purify(app_ref& term) {
        generic_model_converter_ref fm;
        if (m_arith.is_add(term)) {
            expr_ref_vector args(m);
            for (expr* arg : *term) {
                if (is_mul_const(arg)) {
                    args.push_back(arg);
                }
                else {
                    args.push_back(purify(fm, arg));
                }
            }
            term = m_arith.mk_add(args.size(), args.data());
        }
        else if (m.is_ite(term) || !is_mul_const(term)) {
            TRACE(opt, tout << "Purifying " << term << "\n";);
            term = purify(fm, term);
        }
        if (fm) {
            m_model_converter = concat(m_model_converter.get(), fm.get());
        }
    }

    bool context::is_mul_const(expr* e) {
        expr* e1, *e2;
        return 
            is_uninterp_const(e) ||
            m_arith.is_numeral(e) ||
            (m_arith.is_mul(e, e1, e2) && m_arith.is_numeral(e1) && is_uninterp_const(e2)) ||
            (m_arith.is_mul(e, e2, e1) && m_arith.is_numeral(e1) && is_uninterp_const(e2));
    }

    app* context::purify(generic_model_converter_ref& fm, expr* term) {
       std::ostringstream out;
       out << mk_bounded_pp(term, m, 3);
       app* q = m.mk_fresh_const(out.str(), term->get_sort());
       if (!fm) fm = alloc(generic_model_converter, m, "opt");
       if (m_arith.is_int_real(term)) {
           m_hard_constraints.push_back(m_arith.mk_ge(q, term));
           m_hard_constraints.push_back(m_arith.mk_le(q, term));
       }
       else {
           m_hard_constraints.push_back(m.mk_eq(q, term));
       }
       fm->hide(q);
       return q;
    }

    /**
       To select the proper theory solver we have to ensure that all theory 
       symbols from soft constraints are reflected in the hard constraints.

       - filter "obj" from generated model.
     */
    void context::mk_atomic(expr_ref_vector& terms) {
        generic_model_converter_ref fm;
        for (unsigned i = 0; i < terms.size(); ++i) {
            expr_ref p(terms[i].get(), m);
            app_ref q(m);
            if (is_propositional(p)) {
                terms[i] = p;
            }
            else {
                terms[i] = purify(fm, p);
            }
        }
        if (fm) {
            m_model_converter = concat(m_model_converter.get(), fm.get());
        }
    }

    void context::to_fmls(expr_ref_vector& fmls) {
        m_objective_fns.reset();
        m_objective_orig.reset();
        m_objective_refs.reset();
        fmls.append(m_hard_constraints);
        for (unsigned i = 0; i < m_objectives.size(); ++i) {
            objective const& obj = m_objectives[i];
            switch(obj.m_type) {
            case O_MINIMIZE:
                fmls.push_back(mk_minimize(i, obj.m_term));
                break;
            case O_MAXIMIZE:
                fmls.push_back(mk_maximize(i, obj.m_term));
                break;
            case O_MAXSMT: 
                fmls.push_back(mk_maxsat(i, obj.m_terms.size(), obj.m_terms.data()));
                break;
            }
        }
        TRACE(opt, tout << fmls << "\n";);
    }

    void context::internalize() {
        for (objective & obj : m_objectives) {
            switch(obj.m_type) {
            case O_MINIMIZE: {
                app_ref tmp(m);
                tmp = obj.m_term;
                if (m_arith.is_int(tmp) || m_arith.is_real(tmp)) {
                    tmp = m_arith.mk_uminus(obj.m_term);
                }
                obj.m_index = m_optsmt.add(tmp);
                break;
            }
            case O_MAXIMIZE:
                obj.m_index = m_optsmt.add(obj.m_term);
                break;
            case O_MAXSMT: {
                maxsmt& ms = *m_maxsmts.find(obj.m_id);
                for (unsigned j = 0; j < obj.m_terms.size(); ++j) {
                    ms.add(obj.m_terms.get(j), obj.m_weights[j]);        
                }
                break;
            }
            }
        }
    }

    void context::update_bound(bool is_lower, unsigned start) {
        expr_ref val(m);
        if (!m_model.get()) return;
        for (unsigned i = start; i < m_objectives.size(); ++i) {
            objective const& obj = m_objectives[i];
            rational r;
            switch(obj.m_type) {
            case O_MINIMIZE: {
                val = (*m_model)(obj.m_term);
                TRACE(opt, tout << obj.m_term << " " << val << "\n";);
                // The model value v may be irrational algebraic. Substitute
                // an endpoint of a rational isolating interval l < v < u,
                // with the side chosen so that the bound survives
                // adjust_value: negation reverses order (x <= v iff
                // -x >= -v), so when adjust_value negates the term the
                // requested side flips.
                // model_value_bound also accepts plain arithmetic numerals;
                // the second check backstops bit-vector objective values.
                if (model_value_bound(m_arith, val, is_lower != obj.m_adjust_value.get_negate(), r) || m_bv.is_numeral(val, r)) {
                    inf_eps val = inf_eps(obj.m_adjust_value(r));
                    TRACE(opt, tout << "adjusted value: " << val << "\n";);
                    if (is_lower) {
                        m_optsmt.update_lower(obj.m_index, val);
                    }
                    else {
                        m_optsmt.update_upper(obj.m_index, val);
                    }
                }
                break;
            }
            case O_MAXIMIZE: {
                val = (*m_model)(obj.m_term);
                TRACE(opt, tout << obj.m_term << " " << val << "\n";);
                if (model_value_bound(m_arith, val, is_lower != obj.m_adjust_value.get_negate(), r) || m_bv.is_numeral(val, r)) {
                    inf_eps val = inf_eps(obj.m_adjust_value(r));
                    TRACE(opt, tout << "adjusted value: " << val << "\n";);
                    if (is_lower) {
                        m_optsmt.update_lower(obj.m_index, val);
                    }
                    else {
                        m_optsmt.update_upper(obj.m_index, val);
                    }
                }
                break;
            }
            case O_MAXSMT: {
                for (unsigned j = 0; j < obj.m_terms.size(); ++j) {
                    val = (*m_model)(obj.m_terms[j]);
                    TRACE(opt, tout << mk_pp(obj.m_terms[j], m) << " " << val << "\n";);
                    if (!m.is_true(val)) 
                        r += obj.m_weights[j];
                }

                maxsmt& ms = *m_maxsmts.find(obj.m_id);
                if (is_lower) {
                    ms.update_upper(r);
                    TRACE(opt, tout << "update upper from " << r << " to " << ms.get_upper() << "\n";);           
                }
                else {
                    ms.update_lower(r);
                    TRACE(opt, tout << "update lower from " << r << " to " << ms.get_lower() << "\n";);           
                }
                break;
            }
            }
        }
    }

    void context::display_benchmark() {
        display(verbose_stream());
        return;

        if (opt_params(m_params).dump_benchmarks() && 
            sat_enabled() && 
            m_objectives.size() == 1 &&
            m_objectives[0].m_type == O_MAXSMT
            ) {
            objective& o = m_objectives[0];
            unsigned sz = o.m_terms.size();
            inc_sat_display(verbose_stream(), get_solver(), sz, o.m_terms.data(), o.m_weights.data());
        }

        
    }

    void context::display(std::ostream& out) {
        display_assignment(out);
    }

    void context::display_assignment(std::ostream& out) {
        if (m_scoped_state.m_objectives.size() != m_objectives.size()) {
            throw default_exception("check-sat has not been called with latest objectives");
        }
        out << "(objectives\n";
        for (unsigned i = 0; i < m_scoped_state.m_objectives.size(); ++i) {
            objective const& obj = m_scoped_state.m_objectives[i];
            out << " (";
            display_objective(out, obj);
            objective_value lower = get_lower_value(i);
            objective_value upper = get_upper_value(i);
            if (lower != upper) {
                out << "  (interval " << lower.to_expr() << " " << upper.to_expr() << ")";
            }
            else if (lower.exact_finite() && !lower.has_infinitesimal()) {
                // Keep the attained numeral's original SMT-LIB sort, while
                // the bound APIs retain their integral-rational normalization.
                out << " " << expr_ref(lower.exact_finite(), m);
            }
            else {
                out << " " << lower.to_expr();
            }
            out << ")\n";
        }
        out << ")\n";
    }

    void context::display_objective(std::ostream& out, objective const& obj) const {
        switch(obj.m_type) {
        case O_MAXSMT: {
            symbol s = obj.m_id;
            if (s != symbol::null) {
                out << s;
            }
            break;
        }
        default:
            out << obj.m_term;
            break;
        }
    }

    objective_value context::get_lower_value(unsigned idx) {
        if (idx >= m_objectives.size()) {
            throw default_exception("index out of bounds"); 
        }
        objective const& obj = m_objectives[idx];
        switch(obj.m_type) {
        case O_MAXSMT: {
            maxsmt const& ms = *m_maxsmts.find(obj.m_id);
            return objective_value(m, inf_eps(obj.m_adjust_value.get_negate() ?
                ms.get_upper() : ms.get_lower()));
        }
        case O_MINIMIZE:
            return obj.m_adjust_value(m_optsmt.get_upper(obj.m_index));
        case O_MAXIMIZE: 
            return obj.m_adjust_value(m_optsmt.get_lower(obj.m_index));
        }        
        UNREACHABLE();
        return objective_value(m);
    }

    objective_value context::get_upper_value(unsigned idx) {
        if (idx >= m_objectives.size()) {
            throw default_exception("index out of bounds"); 
        }
        objective const& obj = m_objectives[idx];
        switch(obj.m_type) {
        case O_MAXSMT: {
            maxsmt const& ms = *m_maxsmts.find(obj.m_id);
            return objective_value(m, inf_eps(obj.m_adjust_value.get_negate() ?
                ms.get_lower() : ms.get_upper()));
        }
        case O_MINIMIZE:
            return obj.m_adjust_value(m_optsmt.get_lower(obj.m_index));
        case O_MAXIMIZE: 
            return obj.m_adjust_value(m_optsmt.get_upper(obj.m_index));
        }
        UNREACHABLE();
        return objective_value(m);
    }

    expr_ref context::get_lower(unsigned idx) {
        return get_lower_value(idx).to_expr();
    }

    expr_ref context::get_upper(unsigned idx) {
        return get_upper_value(idx).to_expr();
    }
       
    void context::set_simplify(tactic* tac) {
        m_simplify = tac;        
    }

    void context::clear_state() {
        m_pareto = nullptr;
        m_pareto_unknown.clear();
        m_pareto1 = false;
        m_box_index = UINT_MAX;
        m_box_models.reset();
        m_model.reset();
        m_model_fixed.reset();
        m_core.reset();
        m_model_available = false;
    }

    void context::set_pareto(pareto_base* p) {
        m_pareto = p;        
        m_pareto1 = p != nullptr;
    }

    void context::collect_statistics_core(statistics& stats) const {
        if (m_solver) 
            m_solver->collect_statistics(stats);
        if (m_pareto && m_pareto_exact_comparison)
            m_pareto->collect_statistics(stats);
        if (m_simplify) 
            m_simplify->collect_statistics(stats);        
        for (auto const& kv : m_maxsmts) 
            kv.m_value->collect_statistics(stats);
        get_memory_statistics(stats);
        get_rlimit_statistics(m.limit(), stats);
    }

    void context::collect_param_descrs(param_descrs & r) {
        opt_params::collect_param_descrs(r);
        smt::kernel::collect_param_descrs(r);
        insert_timeout(r);
        insert_ctrl_c(r);
    }
    
    void context::updt_params(params_ref const& p) {
        m_params.append(p);
        if (m_solver) {
            m_solver->updt_params(m_params);
        }
        if (m_sat_solver) {
            m_sat_solver->updt_params(m_params);
        }
        m_optsmt.updt_params(m_params);
        for (auto & kv : m_maxsmts) {
            kv.m_value->updt_params(m_params);
        }
        opt_params _p(p);
        m_enable_sat = _p.enable_sat();
        m_enable_sls = _p.enable_sls();
        m_maxsat_engine = _p.maxsat_engine();
        m_pp_neat = _p.pp_neat();
        m_pp_wcnf = _p.pp_wcnf();
        m_incremental = _p.incremental();
    }

    std::string context::to_string()  {
        if (m_pp_wcnf)
            return to_wcnf();
        return to_string(false, m_scoped_state.m_hard, m_scoped_state.m_objectives);
    }

    std::string context::to_string_internal() const {
        return to_string(true, m_hard_constraints, m_objectives);
    }

    std::string context::to_wcnf() {
        import_scoped_state(); 
        expr_ref_vector asms(m);
        normalize(asms);
        auto const& objectives = m_objectives;
        if (objectives.size() > 1)
            throw default_exception("only single objective weighted MaxSAT wcnf output is supported");
        ptr_vector<expr> soft_f;
        vector<rational> soft_w;
        svector<std::pair<expr*, unsigned>> soft;
        if (objectives.size() == 1) {
            auto const& obj = objectives[0];
            if (obj.m_type != O_MAXSMT)
                throw default_exception("only single objective weighted MaxSAT wcnf output is supported");
            for (unsigned j = 0; j < obj.m_terms.size(); ++j) {
                rational w = obj.m_weights[j];
                if (!w.is_unsigned())
                    throw default_exception("only single objective weighted MaxSAT wcnf output is supported");
                soft_f.push_back(obj.m_terms[j]);
                soft_w.push_back(w);
            }
        }
        std::ostringstream strm;
        m_sat_solver = mk_inc_sat_solver(m, m_params);
        m_sat_solver->assert_expr(m_hard_constraints);
        inc_sat_display(strm, *m_sat_solver.get(), soft_f.size(), soft_f.data(), soft_w.data());
        return strm.str();
    }

    std::string context::to_string(bool is_internal, expr_ref_vector const& hard, vector<objective> const& objectives) const {
        smt2_pp_environment_dbg env(m);
        ast_pp_util visitor(m);
        std::ostringstream out;
        visitor.collect(hard);
        model_converter_ref mc = concat(m_model_converter.get(), m_fm.get());
                
        for (objective const& obj : objectives) {
            switch(obj.m_type) {
            case O_MAXIMIZE: 
            case O_MINIMIZE:
                visitor.collect(obj.m_term);
                break;
            case O_MAXSMT: 
                visitor.collect(obj.m_terms);
                break;
            }
        }

        if (is_internal && mc) { 
            mc->set_env(&visitor); 
        }

        param_descrs descrs;
        collect_param_descrs(descrs);
        m_params.display_smt2(out, "opt", descrs);
        visitor.display_decls(out);
        visitor.display_asserts(out, hard, m_pp_neat);
        for (objective const& obj : objectives) {
            switch(obj.m_type) {
            case O_MAXIMIZE: 
                out << "(maximize ";
                ast_smt2_pp(out, obj.m_term, env);
                out << ")\n";
                break;
            case O_MINIMIZE:
                out << "(minimize ";
                ast_smt2_pp(out, obj.m_term, env);
                out << ")\n";
                break;
            case O_MAXSMT: 
                for (unsigned j = 0; j < obj.m_terms.size(); ++j) {
                    out << "(assert-soft ";
                    ast_smt2_pp(out, obj.m_terms[j], env);
                    rational w = obj.m_weights[j];
                    
                    w.display_decimal(out << " :weight ", 3, true);
                    if (obj.m_id != symbol::null) {
                        if (is_smt2_quoted_symbol(obj.m_id)) {
                            out << " :id " << mk_smt2_quoted_symbol(obj.m_id);
                        }
                        else {
                            out << " :id " << obj.m_id;
                        }
                    }
                    out << ")\n";
                }
                break;
            }
        }        
        if (is_internal && mc) {
            mc->display(out);
        }
        if (is_internal && mc) { 
            mc->set_env(nullptr);
        }       
        out << "(check-sat)\n"; 
        return out.str();
    }

    void context::validate_model() {
        return;
        if (!gparams::get_ref().get_bool("model_validate", false)) return;
        expr_ref_vector fmls(m);
        get_hard_constraints(fmls);
        expr_ref tmp(m);
        model_ref mdl;
        get_model(mdl);
        mdl->set_model_completion(true);
        for (expr * f : fmls) {
            if (!mdl->is_true(f)) {
                IF_VERBOSE(0, 
                           verbose_stream() << "Failed to validate " << mk_pp(f, m) << "\n" << tmp << "\n";
                           m_fm->display(verbose_stream() << "fm\n");
                           m_model_converter->display(verbose_stream() << "mc\n");
                           model_smt2_pp(verbose_stream(), m, *mdl, 0);
                           verbose_stream() << to_string_internal() << "\n");
            }
        }
    }

    void context::validate_maxsat(symbol const& id) {
        maxsmt& ms = *m_maxsmts.find(id);
        TRACE(opt, tout << "Validate: " << id << "\n";);
        for (objective const& obj : m_objectives) {
            if (obj.m_id == id && obj.m_type == O_MAXSMT) {        
                SASSERT(obj.m_type == O_MAXSMT);
                rational value(0);
                expr_ref val(m);
                for (unsigned i = 0; i < obj.m_terms.size(); ++i) {
                    auto const& t = obj.m_terms[i];
                    if (!m_model->is_true(t)) {
                        value += obj.m_weights[i];
                    }
                    // TBD: check that optimal was not changed.
                }
                value = obj.m_adjust_value(value);
                rational value0 = ms.get_lower();
                TRACE(opt, tout << "value " << value << " " << value0 << "\n";);
                // TBD is this correct? SASSERT(value == value0);
            }
        }
    }

    void context::validate_lex() {
        rational r1;
        expr_ref val(m);
        SASSERT(m_model);
        for (unsigned i = 0; i < m_objectives.size(); ++i) {
            objective const& obj = m_objectives[i];
            switch(obj.m_type) {
            case O_MINIMIZE:
            case O_MAXIMIZE: 
                break;
            case O_MAXSMT: {
                rational value(0);
                for (unsigned i = 0; i < obj.m_terms.size(); ++i) {
                    if (!m_model->is_true(obj.m_terms[i])) {
                        value += obj.m_weights[i];
                    }
                    // TBD: check that optimal was not changed.
                }
                maxsmt& ms = *m_maxsmts.find(obj.m_id);
                rational value0 = ms.get_lower();
                TRACE(opt, tout << "value " << value << " other " << value0 << "\n";);
                // TBD SASSERT(value0 == value);
                break;
            }
            }       
        } 
    }
}
