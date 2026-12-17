/*++
Copyright (c) 2015 Microsoft Corporation

Module Name:

    theory_special_relations.cpp

Abstract:

    Special Relations theory plugin.

Author:

    Nikolaj Bjorner (nbjorner) 2015-9-16
    Ashutosh Gupta 2016

Notes:

--*/

#include <fstream>

#include "ast/reg_decl_plugins.h"
#include "ast/datatype_decl_plugin.h"
#include "ast/recfun_decl_plugin.h"
#include "ast/ast_pp.h"
#include "ast/ast_util.h"
#include "ast/rewriter/recfun_replace.h"
#include "util/uint_set.h"
#include "smt/smt_context.h"
#include "smt/theory_arith.h"
#include "smt/theory_special_relations.h"


namespace smt {

    func_decl* theory_special_relations::relation::next() {
        if (!m_next) {
            sort* s = decl()->get_domain(0);
            sort* domain[2] = {s, s};
            m_next = m.mk_fresh_func_decl("specrel.next", "", 2, domain, s, false);
        }
        return m_next;
    }

    void theory_special_relations::relation::push() {
        m_scopes.push_back(scope());
        scope& s = m_scopes.back();
        s.m_asserted_atoms_lim = m_asserted_atoms.size();
        s.m_asserted_qhead_old = m_asserted_qhead;
        m_graph.push();        
        m_ufctx.get_trail_stack().push_scope();
    }

    void theory_special_relations::relation::pop(unsigned num_scopes) {
        unsigned new_lvl = m_scopes.size() - num_scopes;
        scope& s = m_scopes[new_lvl];
        m_asserted_atoms.shrink(s.m_asserted_atoms_lim);
        m_asserted_qhead = s.m_asserted_qhead_old;
        m_scopes.shrink(new_lvl);
        m_graph.pop(num_scopes);        
        m_ufctx.get_trail_stack().pop_scope(num_scopes);
    }

    void theory_special_relations::relation::ensure_var(theory_var v) {
        while ((unsigned)v >= m_uf.get_num_vars())
            m_graph.init_var(m_uf.mk_var());
    }

    bool theory_special_relations::relation::new_eq_eh(literal l, theory_var v1, theory_var v2) {
        ensure_var(v1);
        ensure_var(v2);
        literal_vector ls;
        ls.push_back(l);        
        return m_graph.add_non_strict_edge(v1, v2, ls) && m_graph.add_non_strict_edge(v2, v1, ls);
    }

    std::ostream& theory_special_relations::relation::display(theory_special_relations const& th, std::ostream& out) const {
        out << mk_pp(m_decl, th.get_manager());
        for (unsigned i = 0; i < m_decl->get_num_parameters(); ++i) {
            th.get_manager().display(out << " ", m_decl->get_parameter(i));
        }
        out << ":\n";
        m_graph.display(out);
        out << "explanation: " << m_explanation << "\n";
        m_uf.display(out);
        for (atom* ap : m_asserted_atoms) {
            th.display_atom(out, *ap);
        }
        return out;
    }

    theory_special_relations::theory_special_relations(context& ctx, ast_manager& m):
        theory(ctx, m.mk_family_id("specrels")),
        m_util(m),
        m_can_propagate(false) {
    }

    theory_special_relations::~theory_special_relations() {
        reset_eh();
    }

    theory * theory_special_relations::mk_fresh(context * new_ctx) {
        return alloc(theory_special_relations, *new_ctx, new_ctx->get_manager());
    }

    /**
       \brief for term := next(next(a,b),b) for relation f,
       where tc is the literal TC(f)(next(a,b),b)
       assert tc => f(next(a,b),b) or term != b
       assert tc => f(next(a,b),b) or term != next(a,b)
       assert tc => f(next(a,b),b) or term != a
       The terms a, next(a,b), next(next(a,b),b) are different because
       they are taken as successive nodes on a shortest path to b.
       The axioms depend on tc: next(a,b) is unconstrained when a does not reach b.
     */
    void theory_special_relations::internalize_next(func_decl* f, literal tc, app* term) {
        ast_manager& m = get_manager();
        func_decl* nxt = term->get_decl();
        expr* src = term->get_arg(0);
        expr* dst = term->get_arg(1);
        expr_ref f_rel(m.mk_app(f, src, dst), m);
        ensure_enode(term);
        ensure_enode(f_rel);
        literal f_lit = ctx.get_literal(f_rel);
        auto add_diseq = [&](expr* t) {
            literal eq = mk_eq(term, t, false);
            ctx.mark_as_relevant(eq);
            ctx.mk_th_axiom(get_id(), ~tc, f_lit, ~eq);
        };
        add_diseq(dst);
        add_diseq(src);
        while (is_app(src) && to_app(src)->get_decl() == nxt && to_app(src)->get_arg(1) == dst) {
            src = to_app(src)->get_arg(0);
            add_diseq(src);
        }
    }

    bool theory_special_relations::internalize_term(app * term) {
        m_terms.push_back(term);
        ctx.push_trail(push_back_vector(m_terms));
        std::stringstream strm;
        strm << "term not not handled by special relations procedure. Use sat.smt=true " << mk_pp(term, m);
        warning_msg(strm.str().c_str());
        return false;
    }

    bool theory_special_relations::internalize_atom(app * atm, bool gate_ctx) {
        SASSERT(m_util.is_special_relation(atm));
        relation* r = nullptr;
        ast_manager& m = get_manager();
        if (!m_relations.find(atm->get_decl(), r)) {
            r = alloc(relation, m_util.get_property(atm), atm->get_decl(), m);
            m_relations.insert(atm->get_decl(), r);
            // the relation can be created during search, after equalities were asserted.
            // They are added in the scopes where they were asserted.
            unsigned j = 0;
            for (unsigned i = 0; i <= m_atoms_lim.size(); ++i) {
                unsigned lim = i < m_eqs_lim.size() ? m_eqs_lim[i] : m_eqs.size();
                for (; j < lim; ++j) {
                    auto const& e = m_eqs[j];
                    r->new_eq_eh(e.m_eq, e.m_v1, e.m_v2);
                }
                if (i < m_atoms_lim.size())
                    r->push();
            }
        }
        expr* arg0 = atm->get_arg(0);
        expr* arg1 = atm->get_arg(1);
        theory_var v0 = mk_var(arg0);
        theory_var v1 = mk_var(arg1);
        bool_var v = ctx.mk_bool_var(atm);
        ctx.set_var_theory(v, get_id());
        atom* a = alloc(atom, v, *r, v0, v1);
        m_atoms.push_back(a);
        TRACE(special_relations, tout << mk_pp(atm, m) << " : bv" << v << " v" << a->v1() << " v" << a->v2() << ' ' << gate_ctx << "\n";);
        m_bool_var2atom.insert(v, a);
        return true;
    }

    theory_var theory_special_relations::mk_var(expr* e) {
        if (!ctx.e_internalized(e)) 
            ctx.internalize(e, false);
        enode * n = ctx.get_enode(e);
        theory_var v = n->get_th_var(get_id());
        // a root can inherit the variable of a node it is merged with. It is not a variable for e.
        if (!is_attached_to_var(n)) {
            v = theory::mk_var(n);
            TRACE(special_relations, tout << "v" << v << " := " << mk_pp(e, get_manager()) << "\n";);
            ctx.attach_th_var(n, this, v);
        }
        return v;
    }

    void theory_special_relations::new_eq_eh(theory_var v1, theory_var v2) {
        expr* t1 = get_expr(v1);
        expr* t2 = get_expr(v2);
        literal eq = mk_eq(t1, t2, false);
        m_eqs.push_back({ eq, v1, v2 });
        for (auto const& kv : m_relations) {
            relation& r = *kv.m_value;
            if (!r.new_eq_eh(eq, v1, v2)) {
                set_neg_cycle_conflict(r);
                break;
            }
        }
    }

    final_check_status theory_special_relations::final_check_eh(unsigned) {
        TRACE(special_relations, tout << "\n";);
        for (auto const& kv : m_relations) {
            lbool r = final_check(*kv.m_value);
            switch (r) {
            case l_undef:
                return FC_GIVEUP;
            case l_false:
                return FC_CONTINUE;
            default:
                break;
            }
        }
        bool new_equality = false;
        for (auto const& kv : m_relations) {
            if (extract_equalities(*kv.m_value)) {
                new_equality = true;
            }
            if (ctx.inconsistent()) {
                return FC_CONTINUE;
            }
        }
        if (new_equality) {
            return FC_CONTINUE;
        }
        else if (!m_terms.empty()) 
            return FC_GIVEUP;
        else 
            return FC_DONE;
    }

    lbool theory_special_relations::final_check_lo(relation& r) {
        // all constraints are saturated by propagation.
        return l_true;
    }

    enode* theory_special_relations::ensure_enode(expr* e) {
        if (!ctx.e_internalized(e)) {
            ctx.internalize(e, false);
        }
        enode* n = ctx.get_enode(e);
        ctx.mark_as_relevant(n);
        return n;
    }

    literal theory_special_relations::mk_literal(expr* _e) {
        expr_ref e(_e, get_manager());
        ensure_enode(e);
        return ctx.get_literal(e);
    }

    theory_var theory_special_relations::mk_var(enode* n) {
        if (is_attached_to_var(n)) {
            return n->get_th_var(get_id());
        }
        else {
            theory_var v = theory::mk_var(n);
            ctx.attach_th_var(n, this, v);
            ctx.mark_as_relevant(n);
            return v;
        }
    }

    lbool theory_special_relations::final_check_plo(relation& r) {
        //
        // ensure that !Rxy -> Ryx between connected components
        // (where Rzx & Rzy or Rxz & Ryz for some z)
        //
        lbool res = l_true;
        for (unsigned i = 0; res == l_true && i < r.m_asserted_atoms.size(); ++i) {
            atom& a = *r.m_asserted_atoms[i];
            if (!a.phase() && r.m_uf.find(a.v1()) == r.m_uf.find(a.v2())) {
                res = enable(a);
            }
        }
        return res;
    }


    lbool theory_special_relations::final_check_tc(relation& r) {
        //
        // Ensure that Rxy -> TC(R)xy
        //
        func_decl* tcf = r.decl();
        func_decl* f = to_func_decl(tcf->get_parameter(0).get_ast());
        ast_manager& m = get_manager();
        bool new_assertion = false;
        graph r_graph;
        for (enode* n : ctx.enodes_of(f)) {
            literal lit = ctx.enode2literal(n);
            if (l_true == ctx.get_assignment(lit) && ctx.is_relevant(lit)) {
                expr* e = ctx.bool_var2expr(lit.var());
                expr* arg1 = to_app(e)->get_arg(0);
                expr* arg2 = to_app(e)->get_arg(1);
                expr_ref tc_app(m.mk_app(tcf, arg1, arg2), m);
                enode* tcn = ensure_enode(tc_app);
                if (ctx.get_assignment(tcn) != l_true) {
                    literal consequent = ctx.get_literal(tc_app);
                    ctx.mark_as_relevant(consequent);
                    justification* j = ctx.mk_justification(theory_propagation_justification(get_id(), ctx, 1, &lit, consequent));
                    TRACE(special_relations, tout << "propagate: " << tc_app << "\n";);
                    ctx.assign(consequent, j);
                    new_assertion = true;
                }
                else {
                    TRACE(special_relations, tout << "add edge " << tc_app << " relevant: " << ctx.is_relevant(tcn) << "\n");
                    theory_var v1 = get_representative(get_th_var(arg1));
                    theory_var v2 = get_representative(get_th_var(arg2));
                    r_graph.init_var(v1);
                    r_graph.init_var(v2);
                    literal_vector ls;
                    r_graph.enable_edge(r_graph.add_edge(v1, v2, s_integer(0), ls));
                }
            }
        }

        //
        // A transitive relation is its own closure: TC(R)xy <=> Rxy.
        // This holds for the other special relations and for nested closures.
        // The theory of R decides the atoms.
        //
        if (is_transitive(f)) {
            unsigned sz = r.m_asserted_atoms.size();
            for (unsigned i = 0; i < sz; ++i) {
                atom& a = *r.m_asserted_atoms[i];
                expr_ref f_app(m.mk_app(f, get_expr(a.v1()), get_expr(a.v2())), m);
                ensure_enode(f_app);
                literal f_lit = ctx.get_literal(f_app);
                ctx.mark_as_relevant(f_lit);
                if (!a.phase())
                    f_lit.neg();
                if (ctx.get_assignment(f_lit) != l_true) {
                    ctx.mk_th_axiom(get_id(), ~a.explanation(), f_lit);
                    new_assertion = true;
                }
            }
            return new_assertion ? l_false : l_true;
        }

        //
        // Ensure that  TC(R)xy -> Rxz1 Rz1z2 .. Rzky
        //
        // if not Rxy and no path in graph:
        // Introduce next(x,y), such that
        // TC(R)(x,y) => R(x,y) or TR(R)(next(x,y),y) & R(x,next(x,y))
        //
        // next(x,y) is fresh unless R(x,y) is true:
        // R(x,y) or x != next(x,y)
        // R(x,y) or y != next(x,y)
        // 
        unsigned sz = r.m_asserted_atoms.size();
        for (unsigned i = 0; i < sz; ++i) {
            atom& a = *r.m_asserted_atoms[i];
            if (a.phase()) {
                bool_var bv = a.var();
                expr* arg1 = get_expr(a.v1());
                expr* arg2 = get_expr(a.v2());

                // we need reachability in the R graph not R* graph
                theory_var r1 = get_representative(a.v1());
                theory_var r2 = get_representative(a.v2());
                if (r_graph.can_reach(r1, r2)) {
                    TRACE(special_relations, 
                          tout << a.v1() << ": " << mk_pp(arg1, m) << " -> " 
                          << a.v2() << ": " << mk_pp(arg2, m) << " is positive reachable\n";
                          r.m_graph.display(tout);
                          );
                    continue;
                }
                expr_ref f_app(m.mk_app(f, arg1, arg2), m);   
                ensure_enode(f_app);
                literal f_lit = ctx.get_literal(f_app);
                ctx.mark_as_relevant(f_lit);
                switch (ctx.get_assignment(f_lit)) {
                case l_true: {
                    // R(x,y) was not relevant when the edges of r_graph were collected.
                    r_graph.init_var(r1);
                    r_graph.init_var(r2);
                    literal_vector ls;
                    r_graph.enable_edge(r_graph.add_edge(r1, r2, s_integer(0), ls));
                    break;
                }
                case l_false: {
                    //
                    // Add the axioms:
                    //  TC(R)(x,y) => R(x,y) or TC(R)(next(x,y),y) 
                    //  TC(R)(x,y) => R(x,y) or R(x,next(x,y))
                    //  TC(R)(x,y) => R(x,y) or next(x,y) != x
                    //  TC(R)(x,y) => R(x,y) or next(x,y) != y,
                    // and recursively on all next subterms of x.
                    // Add the literal R(next(x,y),y) - set case split preference to true.
                    //
                    // TBD: perhaps replace by recursion unfolding similar to theory_rec_fun
                    //
                    
                    app_ref next(r.next(arg1, arg2), m);
                    internalize_next(f, literal(bv), next);
                    expr_ref a2next(m.mk_app(f, arg1, next), m);
                    expr_ref next2b(m.mk_app(tcf, next, arg2), m);
                    expr_ref next_b(m.mk_app(f, next, arg2), m);
                    ensure_enode(a2next);
                    ensure_enode(next2b);
                    ensure_enode(next_b);
                    literal next2b_l = ctx.get_literal(next2b);
                    literal a2next_l = ctx.get_literal(a2next);
                    if (ctx.get_assignment(next2b_l) == l_true && ctx.get_assignment(a2next_l) == l_true) {
                        break;
                    }
                    ctx.mk_th_axiom(get_id(), ~literal(bv), f_lit, a2next_l);
                    ctx.mk_th_axiom(get_id(), ~literal(bv), f_lit, next2b_l);
                    ctx.set_true_first_flag(ctx.get_literal(next_b).var());
                    new_assertion = true;
                    break;
                }
                case l_undef:
                    // prefer the edge R(x,y) over a path with new nodes.
                    ctx.set_true_first_flag(f_lit.var());
                    TRACE(special_relations, tout << f_app << " is undefined\n";);
                    new_assertion = true;
                    break;
                }
            }
        }
        if (new_assertion) {
            TRACE(special_relations, tout << "new assertion\n";);
            return l_false;
        }
        return final_check_tc_neg(r);
    }

    /**
       \brief Ensure that not TC(R)xy is consistent with the asserted TC(R) atoms:
       there is no path TC(R)xz1, TC(R)z1z2, .., TC(R)zky.
       The transitive closure is not reflexive: a path contains at least one atom.
       Paths are therefore searched over the asserted atoms modulo equalities
       and not in r.m_graph, where equalities are edges.
     */
    lbool theory_special_relations::final_check_tc_neg(relation& r) {
        graph tc_graph;
        for (atom* ap : r.m_asserted_atoms) {
            atom& a = *ap;
            if (!a.phase())
                continue;
            theory_var v1 = get_representative(a.v1());
            theory_var v2 = get_representative(a.v2());
            tc_graph.init_var(v1);
            tc_graph.init_var(v2);
            literal_vector ls;
            ls.push_back(a.explanation());
            tc_graph.enable_edge(tc_graph.add_edge(v1, v2, s_integer(0), ls));
        }
        for (atom* ap : r.m_asserted_atoms) {
            atom& a = *ap;
            if (a.phase())
                continue;
            theory_var v1 = get_representative(a.v1());
            theory_var v2 = get_representative(a.v2());
            if (!tc_graph.can_reach(v1, v2))
                continue;
            r.m_explanation.reset();
            VERIFY(tc_graph.find_shortest_reachable_path(v1, v2, tc_graph.get_timestamp(), r));
            r.m_explanation.push_back(a.explanation());
            literal_vector const& lits = r.m_explanation;
            // the arguments of consecutive atoms on the path are equal to the same representative.
            svector<enode_pair> eqs;
            for (literal lit : lits) {
                atom& b = *m_bool_var2atom[lit.var()];
                for (theory_var v : { b.v1(), b.v2() })
                    if (v != get_representative(v))
                        eqs.push_back(enode_pair(get_enode(v), get_enode(get_representative(v))));
            }
            TRACE(special_relations, ctx.display_literals_verbose(tout << "check tc conflict\n", lits) << "\n";);
            ctx.set_conflict(
                ctx.mk_justification(
                    ext_theory_conflict_justification(
                        get_id(), ctx, lits.size(), lits.data(), eqs.size(), eqs.data())));
            return l_false;
        }
        return l_true;
    }


    lbool theory_special_relations::final_check_to(relation& r) {
        uint_set visited, target;
        for (atom* ap : r.m_asserted_atoms) {
            atom& a = *ap;
            if (a.phase()) {
                continue;
            }
            TRACE(special_relations, tout << a.v1() << " !<= " << a.v2() << "\n";);
            target.reset();
            theory_var w;
            // v1 !<= v2 is asserted
            target.insert(a.v1());
            if (r.m_graph.reachable(a.v2(), target, visited, w)) {
                // we already have v2 <= v1
                TRACE(special_relations, tout << "already: " << a.v2() << " <= " << a.v1() << "\n";);
                continue;
            }
            if (a.v1() == a.v2()) {
                r.m_explanation.reset();
                r.m_explanation.push_back(a.explanation());
                set_conflict(r);                
                return l_false;
            }
            // the nodes visited from v1 become target for v2
            if (r.m_graph.reachable(a.v2(), visited, target, w)) {
                //
                // we have the following:
                // v1 <= w
                // v2 <= w
                // v1 !<= v2
                //
                // enforce the assertion
                //
                //   v1 <= w & v2 <= w & v1 !<= v2 -> v2 <= v1
                //
                unsigned timestamp = r.m_graph.get_timestamp();
                r.m_explanation.reset();
                r.m_graph.find_shortest_reachable_path(a.v1(), w, timestamp, r);
                r.m_graph.find_shortest_reachable_path(a.v2(), w, timestamp, r);
                TRACE(special_relations, tout << "added edge\n";);
                r.m_explanation.push_back(a.explanation());
                literal_vector const& lits = r.m_explanation;
                if (!r.m_graph.add_non_strict_edge(a.v2(), a.v1(), lits)) {
                    set_neg_cycle_conflict(r);
                    return l_false;
                }
            }
            target.reset();
            visited.reset();
            target.insert(a.v2());
            if (r.m_graph.reachable(a.v1(), target, visited, w)) {
                // we have v1 <= v2
                unsigned timestamp = r.m_graph.get_timestamp();
                r.m_explanation.reset();
                r.m_graph.find_shortest_reachable_path(a.v1(), w, timestamp, r);
                r.m_explanation.push_back(a.explanation());
                set_conflict(r);                
            }

        }
        return l_true;
    }

    lbool theory_special_relations::enable(atom& a) {
        if (!a.enable()) {
            relation& r = a.get_relation();
            set_neg_cycle_conflict(r);
            return l_false;
        }
        else {
            return l_true;
        }
    }

    void theory_special_relations::set_neg_cycle_conflict(relation& r) {
        r.m_explanation.reset();
        r.m_graph.traverse_neg_cycle2(false, r);
        set_conflict(r);
    }

    void theory_special_relations::set_conflict(relation& r) {
        literal_vector const& lits = r.m_explanation;
        TRACE(special_relations, ctx.display_literals_verbose(tout, lits) << "\n";);
        vector<parameter> params;
        ctx.set_conflict(
            ctx.mk_justification(
                ext_theory_conflict_justification(
                    get_id(), ctx, 
                    lits.size(), lits.data(), 0, nullptr, params.size(), params.data())));
    }

    lbool theory_special_relations::final_check(relation& r) {
        lbool res = propagate(r);
        if (res != l_true) return res;
        switch (r.m_property) {
        case sr_lo:
            res = final_check_lo(r);
            break;
        case sr_po:
            res = final_check_po(r);
            break;
        case sr_plo:
            res = final_check_plo(r);
            break;
        case sr_to:
            res = final_check_to(r);
            break;
        case sr_tc:
            res = final_check_tc(r);
            break;
        default:
            UNREACHABLE();
            res = l_undef;
            break;
        }
        TRACE(special_relations, r.display(*this, tout << res << "\n"););
        return res;
    }

    bool theory_special_relations::extract_equalities(relation& r) {
        switch (r.m_property) {
        case sr_tc:
            return false;
        default:
            break;
        }
        bool new_eq = false;
        int_vector scc_id;
        u_map<unsigned> roots;
        ast_manager& m = get_manager();
        (void)m;
        r.m_graph.compute_zero_edge_scc(scc_id);
        int start = ctx.get_random_value();
        for (unsigned idx = 0, j = 0; !ctx.inconsistent() && idx < scc_id.size(); ++idx) {
            unsigned i = (start + idx) % scc_id.size();
            if (scc_id[i] == -1) {
                continue;
            }
            enode* x = get_enode(i);
            if (roots.find(scc_id[i], j)) {
                enode* y = get_enode(j);
                if (x->get_root() != y->get_root()) {
                    new_eq = true;
                    unsigned timestamp = r.m_graph.get_timestamp();
                    r.m_explanation.reset();
                    r.m_graph.find_shortest_zero_edge_path(i, j, timestamp, r);
                    r.m_graph.find_shortest_zero_edge_path(j, i, timestamp, r);
                    literal_vector const& lits = r.m_explanation;
                    TRACE(special_relations, ctx.display_literals_verbose(tout << mk_pp(x->get_expr(), m) << " = " << mk_pp(y->get_expr(), m) << "\n", lits) << "\n";);
                    IF_VERBOSE(20, ctx.display_literals_verbose(verbose_stream() << mk_pp(x->get_expr(), m) << " = " << mk_pp(y->get_expr(), m) << "\n", lits) << "\n";);
                    eq_justification js(ctx.mk_justification(ext_theory_eq_propagation_justification(get_id(), ctx, lits.size(), lits.data(), 0, nullptr, 
                                                                                                     x, y)));
                    ctx.assign_eq(x, y, js);
                }
            }
            else {
                roots.insert(scc_id[i], i);
            }
        }
        return new_eq;
    }

    /*
      \brief Propagation for piecewise linear orders
    */
    lbool theory_special_relations::propagate_plo(atom& a) {
        lbool res = l_true;
        relation& r = a.get_relation();
        if (a.phase()) {
            r.m_uf.merge(a.v1(), a.v2());
            res = enable(a);
        }
        else if (r.m_uf.find(a.v1()) == r.m_uf.find(a.v2())) {
            res = enable(a);
        }
        return res;
    }
    
    lbool theory_special_relations::propagate_po(atom& a) {
        lbool res = l_true;
        if (a.phase()) {
            relation& r = a.get_relation();
            r.m_uf.merge(a.v1(), a.v2());
            res = enable(a);
        }
        return res;
    }

    lbool theory_special_relations::propagate_tc(atom& a) {
        if (a.phase()) {
            VERIFY(a.enable());
            relation& r = a.get_relation();
            r.m_uf.merge(a.v1(), a.v2());
        }
        return l_true;
    }

    lbool theory_special_relations::final_check_po(relation& r) {
        for (atom* ap : r.m_asserted_atoms) {
            atom& a = *ap;
            if (a.phase())
                continue;
            // v1 !-> v2
            // find v1 -> v3 -> v4 -> v2 path
            r.m_explanation.reset();
            unsigned timestamp = r.m_graph.get_timestamp();
            bool found_path = a.v1() == a.v2() || r.m_graph.find_shortest_reachable_path(a.v1(), a.v2(), timestamp, r);
            TRACE(special_relations, tout << "check " << a.v1() << " -> " << a.v2() << " found_path: " << found_path << "\n");
            if (found_path) {
                TRACE(special_relations, tout << "check po conflict\n";);
                r.m_explanation.push_back(a.explanation());
                set_conflict(r);
                return l_false;
            }
        }
        return l_true;
    }

    void theory_special_relations::propagate() {
        if (m_can_propagate) {
            for (auto const& kv : m_relations) 
                propagate(*kv.m_value);
            m_can_propagate = false;
        }
    }

    lbool theory_special_relations::propagate(relation& r) {
        lbool res = l_true;
        while (res == l_true && r.m_asserted_qhead < r.m_asserted_atoms.size()) {
            atom& a = *r.m_asserted_atoms[r.m_asserted_qhead];
            switch (r.m_property) {
            case sr_lo:
                res = enable(a);
                break;
            case sr_plo:
                res = propagate_plo(a);
                break;
            case sr_po:
                res = propagate_po(a);
                break;
            case sr_tc:
                res = propagate_tc(a);
                break;
            default:
                if (a.phase()) {
                    res = enable(a);
                }
                break;
            }
            ++r.m_asserted_qhead;
        }
        return res;
    }

    void theory_special_relations::reset_eh() {
        for (auto const& kv : m_relations) {
            dealloc(kv.m_value);
        }
        m_relations.reset();
        del_atoms(0);
    }

    void theory_special_relations::assign_eh(bool_var v, bool is_true) {
        TRACE(special_relations, tout << "assign bv" << v << " " << (is_true?" <- true":" <- false") << "\n";);
        atom* a = m_bool_var2atom[v];
        a->set_phase(is_true);
        a->get_relation().m_asserted_atoms.push_back(a);
        m_can_propagate = true;
    }

    void theory_special_relations::push_scope_eh() {
        theory::push_scope_eh();
        for (auto const& kv : m_relations) {
            kv.m_value->push();
        }
        m_atoms_lim.push_back(m_atoms.size());
        m_eqs_lim.push_back(m_eqs.size());
    }

    void theory_special_relations::pop_scope_eh(unsigned num_scopes) {
        for (auto const& kv : m_relations) {
            kv.m_value->pop(num_scopes);
        }
        unsigned new_lvl = m_atoms_lim.size() - num_scopes;
        del_atoms(m_atoms_lim[new_lvl]);
        m_atoms_lim.shrink(new_lvl);
        m_eqs.shrink(m_eqs_lim[new_lvl]);
        m_eqs_lim.shrink(new_lvl);
        theory::pop_scope_eh(num_scopes);
    }

    void theory_special_relations::del_atoms(unsigned old_size) {
        atoms::iterator begin = m_atoms.begin() + old_size;
        atoms::iterator it    = m_atoms.end();
        while (it != begin) {
            --it;
            atom* a = *it;
            m_bool_var2atom.erase(a->var());
            dealloc(a);
        }
        m_atoms.shrink(old_size);
    }


    void theory_special_relations::collect_statistics(::statistics & st) const {
        for (auto const& kv : m_relations) {
            kv.m_value->m_graph.collect_statistics(st);
        }
    }

    model_value_proc * theory_special_relations::mk_value(enode * n, model_generator & mg) {
        UNREACHABLE();
        return nullptr;
    }

    void theory_special_relations::ensure_strict(graph& g) {
        unsigned sz = g.get_num_edges();
        for (unsigned i = 0; i < sz; ++i) {
            if (!g.is_enabled(i)) continue;
            if (g.get_weight(i) != s_integer(0)) continue;
            dl_var src = g.get_source(i);
            dl_var dst = g.get_target(i);
            if (get_enode(src)->get_root() == get_enode(dst)->get_root()) continue;
            VERIFY(g.add_strict_edge(src, dst, literal_vector()));
        }
        TRACE(special_relations, g.display(tout););
    }

    /**
       src1 <= i, src2 <= i, src1 != src2 => src1 !<= src2
     */

    void theory_special_relations::ensure_tree(graph& g) {
        unsigned sz = g.get_num_nodes();
        for (unsigned i = 0; i < sz; ++i) {
            int_vector const& edges = g.get_in_edges(i);
            for (unsigned j = 0; j < edges.size(); ++j) {
                edge_id e1 = edges[j];
                if (!g.is_enabled(e1)) continue;
                SASSERT ((int)i == g.get_target(e1));
                dl_var src1 = g.get_source(e1);
                for (unsigned k = j + 1; k < edges.size(); ++k) {
                    edge_id e2 = edges[k];
                    if (!g.is_enabled(e2)) continue;
                    dl_var src2 = g.get_source(e2);
                    if (get_enode(src1)->get_root() != get_enode(src2)->get_root() && 
                        disconnected(g, src1, src2)) {
                        VERIFY(g.add_strict_edge(src1, src2, literal_vector()));
                    }
                }
            }
        }
        TRACE(special_relations, g.display(tout););
    }

    bool theory_special_relations::disconnected(graph const& g, dl_var u, dl_var v) const {
        s_integer val_u = g.get_assignment(u);
        s_integer val_v = g.get_assignment(v);
        if (val_u == val_v) 
            return u != v;
        if (val_u < val_v) {
            std::swap(u, v);
            std::swap(val_u, val_v);
        }
        SASSERT(val_u > val_v);
        svector<dl_var> todo;
        todo.push_back(u);
        while (!todo.empty()) {
            u = todo.back();
            todo.pop_back();
            if (u == v) {
                return false;
            }
            SASSERT(g.get_assignment(u) <= val_u);
            if (g.get_assignment(u) <= val_v) {
                continue;
            }
            for (edge_id e : g.get_out_edges(u)) {
                if (is_strict_neighbour_edge(g, e)) {
                    todo.push_back(g.get_target(e));
                }
            }
        }
        return true;
    }

    expr_ref theory_special_relations::mk_inj(relation& r, model_generator& mg) {
        ast_manager& m = get_manager();
        r.push();
        ensure_strict(r.m_graph);
        func_decl_ref fn(m);
        expr_ref result(m);
        arith_util arith(m);
        sort* const* ty = r.decl()->get_domain();
        fn = m.mk_fresh_func_decl("inj", 1, ty, arith.mk_int());
        unsigned sz = r.m_uf.get_num_vars();
        func_interp* fi = alloc(func_interp, m, 1);
        for (unsigned i = 0; i < sz; ++i) {
            s_integer val = r.m_graph.get_assignment(i);
            expr* arg = get_expr(i);
            fi->insert_new_entry(&arg, arith.mk_numeral(val.to_rational(), true));
        }
        TRACE(special_relations, r.m_graph.display(tout););
        r.pop(1);
        fi->set_else(arith.mk_numeral(rational(0), true));
        mg.get_model().register_decl(fn, fi);
        expr_ref lhs(m.mk_app(fn, m.mk_var(0, *ty)), m);
        expr_ref rhs(m.mk_app(fn, m.mk_var(1, *ty)), m);
        result = arith.mk_ge(lhs, rhs);
        return result;
    }

    expr_ref theory_special_relations::mk_class(relation& r, model_generator& mg) {
        ast_manager& m = get_manager();
        expr_ref result(m);
        func_decl_ref fn(m);
        arith_util arith(m);
        func_interp* fi = alloc(func_interp, m, 1);
        sort* const* ty = r.decl()->get_domain();
        fn = m.mk_fresh_func_decl("class", 1, ty, arith.mk_int());
        unsigned sz = r.m_uf.get_num_vars();
        for (unsigned i = 0; i < sz; ++i) {
            unsigned val = r.m_uf.find(i);
            expr* arg = get_expr(i);
            fi->insert_new_entry(&arg, arith.mk_numeral(rational(val), true));
        }
        fi->set_else(arith.mk_numeral(rational(0), true));
        mg.get_model().register_decl(fn, fi);
        expr_ref lhs(m.mk_app(fn, m.mk_var(0, *ty)), m);
        expr_ref rhs(m.mk_app(fn, m.mk_var(1, *ty)), m);
        result = m.mk_eq(lhs, rhs);
        return result;
    }

    expr_ref theory_special_relations::mk_interval(relation& r, model_generator& mg, unsigned_vector & lo, unsigned_vector& hi) {
        ast_manager& m = get_manager();
        expr_ref result(m);
        func_decl_ref lofn(m), hifn(m);
        arith_util arith(m);
        func_interp* lofi = alloc(func_interp, m, 1);
        func_interp* hifi = alloc(func_interp, m, 1);
        sort* const* ty = r.decl()->get_domain();
        lofn = m.mk_fresh_func_decl("lo", 1, ty, arith.mk_int());
        hifn = m.mk_fresh_func_decl("hi", 1, ty, arith.mk_int());
        unsigned sz = r.m_uf.get_num_vars();
        for (unsigned i = 0; i < sz; ++i) {
            expr* arg = get_expr(i);
            lofi->insert_new_entry(&arg, arith.mk_numeral(rational(lo[i]), true));
            hifi->insert_new_entry(&arg, arith.mk_numeral(rational(hi[i]), true));
        }
        lofi->set_else(arith.mk_numeral(rational(0), true));
        hifi->set_else(arith.mk_numeral(rational(0), true));
        mg.get_model().register_decl(lofn, lofi);
        mg.get_model().register_decl(hifn, hifi);
        expr_ref lo0(m.mk_app(lofn, m.mk_var(0, *ty)), m);
        expr_ref lo1(m.mk_app(lofn, m.mk_var(1, *ty)), m);
        expr_ref lower(arith.mk_le(lo0, lo1), m);
        expr_ref hi1(m.mk_app(hifn, m.mk_var(1, *ty)), m);
        expr_ref hi0(m.mk_app(hifn, m.mk_var(0, *ty)), m);
        expr_ref upper(arith.mk_le(hi1, hi0), m);
        result = m.mk_and(lower, upper);
        return result;
    }

    void theory_special_relations::init_model_lo(relation& r, model_generator& m) {
        expr_ref inj = mk_inj(r, m);
        func_interp* fi = alloc(func_interp, get_manager(), 2);
        fi->set_else(inj);
        m.get_model().register_decl(r.decl(), fi);
    }

    void theory_special_relations::init_model_plo(relation& r, model_generator& mg) {
        expr_ref inj = mk_inj(r, mg);
        expr_ref cls = mk_class(r, mg);
        func_interp* fi = alloc(func_interp, get_manager(), 2);
        fi->set_else(get_manager().mk_and(inj, cls));
        mg.get_model().register_decl(r.decl(), fi);
    }

    /**
       \brief model for a partial order, 
       is a recursive function that evaluates membership in partial order over
       a fixed set of edges. It runs in O(e*n^2) where n is the number of vertices and e 
       number of edges.

       connected(A, dst, S) = 
               let (A',S') = next1(a1, b1, A, next1(a2, b2, A, ... S, (nil, S)))
               if A' = nil then false else
               if member(dst, A') then true else
               connected(A', dst, S')

       next1(a, b, A, S, (A',S')) = 
              if member(a, A) and not member(b, S) then (cons(b, A'), cons(b, S')) else (A',S')
     */


    void theory_special_relations::init_model_po(relation& r, model_generator& mg, bool is_reflexive) {
        ast_manager& m = get_manager();
        sort* s = r.m_decl->get_domain(0);
        datatype_util dt(m);
        recfun::util rf(m);
        recfun::decl::plugin& p = rf.get_plugin();
        func_decl_ref nil(m), is_nil(m), cons(m), is_cons(m), hd(m), tl(m);        
        sort_ref listS(dt.mk_list_datatype(s, symbol("List"), cons, is_cons, hd, tl, nil, is_nil), m);
        func_decl_ref fst(m), snd(m), pair(m);
        expr_ref nilc(m.mk_const(nil), m);

        expr* T = m.mk_true();
        expr* F = m.mk_false();

        func_decl* memf, *nextf, *connectedf;

        std::string member, next, connected_sym, id;
        if (r.decl()->get_num_parameters() == 0) {
            // Unparameterized SMT-LIB relations need a private helper namespace.
            id = "!decl!" + std::to_string(r.decl()->get_id());
        }
        else {
            auto const& pa = r.decl()->get_parameter(0);
            if (pa.is_int())
                id = std::to_string(pa.get_int());
            else if (pa.is_ast() && is_func_decl(pa.get_ast()))
                id = to_func_decl(pa.get_ast())->get_name().str();
            else
                throw default_exception("expected an integer or function declaration");
        }
        member = "member" + id;
        next = "next" + id;
        connected_sym = "connected" + id;
        {
            sort* dom[2] = { s, listS };
            recfun::promise_def mem = p.ensure_def(symbol(member), 2, dom, m.mk_bool_sort(), true);
            memf = mem.get_def()->get_decl();

            var_ref xV(m.mk_var(1, s), m);
            var_ref SV(m.mk_var(0, listS), m);
            var_ref yV(m), vV(m), wV(m);

            expr* x = xV, *S = SV;
            expr_ref mem_body(m);
            expr_ref empty(m.mk_app(is_nil, S), m);
            expr_ref is_head(m.mk_eq(m.mk_app(hd, S), x), m);
            expr_ref in_tail(m.mk_app(memf, x, m.mk_app(tl, S)), m);
            expr_ref nonempty(m.mk_ite(is_head, T, in_tail), m);
            mem_body = m.mk_ite(empty, F, nonempty);
            recfun_replace rep(m);
            var* vars[2] = { xV, SV };
            p.set_definition(rep, mem, false, 2, vars, mem_body);
        }

        sort_ref tup(dt.mk_pair_datatype(listS, listS, fst, snd, pair), m);

        {
            sort* dom[5] = { s, s, listS, listS, tup };
            recfun::promise_def nxt = p.ensure_def(symbol(next), 5, dom, tup, true);
            nextf = nxt.get_def()->get_decl();
            
            expr_ref next_body(m);
            var_ref aV(m.mk_var(4, s), m);
            var_ref bV(m.mk_var(3, s), m);
            var_ref AV(m.mk_var(2, listS), m);
            var_ref SV(m.mk_var(1, listS), m);
            var_ref tupV(m.mk_var(0, tup), m);
            expr* a = aV, *b = bV, *A = AV, *S = SV, *t = tupV;
            expr_ref in_frontier(m.mk_app(memf, a, A), m);
            expr_ref not_visited(m.mk_not(m.mk_app(memf, b, S)), m);
            expr_ref advance(m.mk_and(in_frontier, not_visited), m);
            expr_ref frontier(m.mk_app(cons, b, m.mk_app(fst, t)), m);
            expr_ref visited(m.mk_app(cons, b, m.mk_app(snd, t)), m);
            expr_ref updated(m.mk_app(pair, frontier.get(), visited.get()), m);
            next_body = m.mk_ite(advance, updated, t);

            recfun_replace rep(m);
            var* vars[5] = { aV, bV, AV, SV, tupV };
            p.set_definition(rep, nxt, false, 5, vars, next_body);
        }

        {
            sort* dom[3] = { listS, s, listS };
            recfun::promise_def connected = p.ensure_def(symbol(connected_sym), 3, dom, m.mk_bool_sort(), true);
            connectedf = connected.get_def()->get_decl();
            var_ref AV(m.mk_var(2, listS), m);
            var_ref dstV(m.mk_var(1, s), m);
            var_ref SV(m.mk_var(0, listS), m);
            expr* A = AV, *dst = dstV, *S = SV;
            expr_ref connected_body(m);

            connected_body = m.mk_app(pair, nilc.get(), S);

            for (atom* ap : r.m_asserted_atoms) {
                atom& a = *ap;
                if (!a.phase()) continue;
                SASSERT(ctx.get_assignment(a.var()) == l_true);
                expr* x = get_enode(a.v1())->get_root()->get_expr();
                expr* y = get_enode(a.v2())->get_root()->get_expr();
                expr* cb = connected_body;
                expr* args[5] = { x, y, A, S, cb };
                connected_body = m.mk_app(nextf, 5, args);
            }
            expr_ref Ap(m.mk_app(fst, connected_body.get()), m);
            expr_ref Sp(m.mk_app(snd, connected_body.get()), m);

            expr_ref empty(m.mk_eq(Ap, nilc), m);
            expr_ref reached(m.mk_app(memf, dst, Ap), m);
            expr_ref recurse(m.mk_app(connectedf, Ap, dst, Sp), m);
            expr_ref nonempty(m.mk_ite(reached, T, recurse), m);
            connected_body = m.mk_ite(empty, F, nonempty);

            TRACE(special_relations, tout << connected_body << "\n";);
            recfun_replace rep(m);
            var* vars[3] = { AV, dstV, SV };
            p.set_definition(rep, connected, false, 3, vars, connected_body);
        }

        {
            var_ref xV(m.mk_var(0, s), m);
            var_ref yV(m.mk_var(1, s), m);
            expr* x = xV, *y = yV;
            
            func_interp* fi = alloc(func_interp, m, 2);
            expr_ref consx(m.mk_app(cons, x, nilc), m);
            expr_ref pred(m.mk_app(connectedf, consx, y, consx), m); 
            if (is_reflexive) {
                pred = m.mk_or(pred, m.mk_eq(x, y));
            }
            fi->set_else(pred);
            mg.get_model().register_decl(r.decl(), fi);
        }        
    }

    /**
       \brief map each node to an interval of numbers, such that
       the children are proper sub-intervals.
       Then the <= relation becomes interval containment.

       1. For each vertex, count the number of nodes below it in the transitive closure.
          Store the result in num_children.
       2. Identify each root.
       3. Process children, assigning unique (and disjoint) intervals.
       4. Extract interpretation.


     */

    void theory_special_relations::init_model_to(relation& r, model_generator& mg) {
        unsigned_vector num_children, lo, hi;
        graph const& g = r.m_graph;
        r.push();
        ensure_strict(r.m_graph);
        ensure_tree(r.m_graph);
        count_children(g, num_children);
        assign_interval(g, num_children, lo, hi);
        expr_ref iv = mk_interval(r, mg, lo, hi);
        r.pop(1);
        func_interp* fi = alloc(func_interp, get_manager(), 2);
        fi->set_else(iv);
        mg.get_model().register_decl(r.decl(), fi);
    }

    bool theory_special_relations::is_neighbour_edge(graph const& g, edge_id edge) const {
        CTRACE(special_relations_verbose, g.is_enabled(edge),
              tout << edge << ": " << g.get_source(edge) << " " << g.get_target(edge) << " ";
              tout << (g.get_assignment(g.get_target(edge)) - g.get_assignment(g.get_source(edge))) << "\n";);

        return
            g.is_enabled(edge) &&
            g.get_assignment(g.get_source(edge)) - s_integer(1) == g.get_assignment(g.get_target(edge));
    }

    bool theory_special_relations::is_strict_neighbour_edge(graph const& g, edge_id e) const {
        return is_neighbour_edge(g, e) && g.get_weight(e) != s_integer(0);
    }

    void theory_special_relations::count_children(graph const& g, unsigned_vector& num_children) {
        unsigned sz = g.get_num_nodes();
        svector<dl_var> nodes;
        num_children.resize(sz, 0);
        bool_vector processed(sz, false);
        for (unsigned i = 0; i < sz; ++i) nodes.push_back(i);
        while (!nodes.empty()) {
            dl_var v = nodes.back();
            if (processed[v]) {
                nodes.pop_back();
                continue;
            }
            unsigned nc = 1;
            bool all_p = true;
            for (edge_id e : g.get_out_edges(v)) {
                if (is_strict_neighbour_edge(g, e)) {
                    dl_var dst = g.get_target(e);
                    TRACE(special_relations, tout << v << " -> " << dst << "\n";);
                    if (!processed[dst]) {
                        all_p = false;
                        nodes.push_back(dst);
                    }
                    nc += num_children[dst];
                }
            }
            if (all_p) {
                nodes.pop_back();
                num_children[v] = nc;
                processed[v] = true;
            }
        }
        TRACE(special_relations,
              for (unsigned i = 0; i < sz; ++i) {
                  tout << i << ": " << num_children[i] << "\n";
              });
    }

    void theory_special_relations::assign_interval(graph const& g, unsigned_vector const& num_children, unsigned_vector& lo, unsigned_vector& hi) {
        svector<dl_var> nodes;
        unsigned sz = g.get_num_nodes();
        lo.resize(sz, 0);
        hi.resize(sz, 0);
        unsigned offset = 0;
        for (unsigned i = 0; i < sz; ++i) {
            bool is_root = true;
            int_vector const& edges = g.get_in_edges(i);
            for (edge_id e_id : edges) {
                is_root &= !g.is_enabled(e_id);
            }
            if (is_root) {
                lo[i] = offset;
                hi[i] = offset + num_children[i] - 1;
                offset = hi[i] + 1;
                nodes.push_back(i);
            }
        }
        while (!nodes.empty()) {
            dl_var v = nodes.back();
            int_vector const& edges = g.get_out_edges(v);
            unsigned l = lo[v];
            unsigned h = hi[v];
            (void)h;
            nodes.pop_back();
            for (unsigned i = 0; i < edges.size(); ++i) {
                SASSERT(l <= h);
                if (is_strict_neighbour_edge(g, edges[i])) {
                    dl_var dst = g.get_target(edges[i]);
                    lo[dst] = l;
                    hi[dst] = l + num_children[dst] - 1;
                    l = hi[dst] + 1;
                    nodes.push_back(dst);
                }
            }
            SASSERT(l == h);
        }
    }

    /**
       \brief model for a partial order in closed form:

          R(x, y) := x = y or Or_a (x = a and Or_b y = b)

       where a ranges over the values that have successors and b ranges over the values
       that are reachable from a using the asserted atoms.

       The recursive functions created by init_model_po refer to terms of the solver and
       they can only be unfolded on values. Model-based quantifier instantiation evaluates
       the relation on arguments that are not values. It requires the closed form.
       The size of the closed form is the size of the transitive closure of the asserted atoms.
       If the resource limit is exhausted, no interpretation is registered. The model checker
       then treats quantifiers over the relation as unsafe for MBQI.
     */

    void theory_special_relations::finalize_model_po(relation& r, model_generator& mg) {
        ast_manager& m = get_manager();
        sort* s = r.m_decl->get_domain(0);
        obj_map<expr, unsigned> val2node;
        expr_ref_vector vals(m);
        vector<unsigned_vector> succ;

        auto mk_node = [&](theory_var v) {
            enode* n = get_enode(v)->get_root();
            expr* e = n->get_expr();
            app* val = nullptr;
            if (mg.get_root2value().find(n, val))
                e = val;
            unsigned idx = vals.size();
            if (val2node.find(e, idx))
                return idx;
            val2node.insert(e, idx);
            vals.push_back(e);
            succ.push_back(unsigned_vector());
            return idx;
        };

        for (atom* ap : r.m_asserted_atoms) {
            atom& a = *ap;
            if (!a.phase())
                continue;
            unsigned src = mk_node(a.v1());
            unsigned dst = mk_node(a.v2());
            if (src != dst)
                succ[src].push_back(dst);
        }

        // Order the nodes such that successors precede their predecessors (DFS post-order).
        // The asserted atoms are acyclic because the solver merges strongly connected
        // components, but cycles are handled by iterating the propagation to a fixed point.
        unsigned n = vals.size();
        unsigned_vector order, state(n, 0u); // 0: unvisited, 1: on stack, 2: done
        svector<std::pair<unsigned, unsigned>> stack;
        bool is_cyclic = false;
        for (unsigned root = 0; root < n; ++root) {
            if (state[root] != 0)
                continue;
            state[root] = 1;
            stack.push_back({ root, 0 });
            while (!stack.empty()) {
                unsigned v = stack.back().first;
                unsigned i = stack.back().second;
                if (i < succ[v].size()) {
                    stack.back().second++;
                    unsigned w = succ[v][i];
                    if (state[w] == 0) {
                        state[w] = 1;
                        stack.push_back({ w, 0 });
                    }
                    else if (state[w] == 1)
                        is_cyclic = true;
                }
                else {
                    state[v] = 2;
                    order.push_back(v);
                    stack.pop_back();
                }
            }
        }

        // descendants of each node, computed from the descendants of its successors.
        vector<uint_set> reach(n);
        bool change = true;
        while (change) {
            change = false;
            for (unsigned v : order) {
                if (!m.inc())
                    return;
                uint_set& rv = reach[v];
                for (unsigned w : succ[v]) {
                    if (is_cyclic && rv.contains(w) && reach[w].subset_of(rv))
                        continue;
                    rv.insert(w);
                    rv |= reach[w];
                    change = true;
                }
            }
            change &= is_cyclic;
        }

        var_ref x(m.mk_var(0, s), m);
        var_ref y(m.mk_var(1, s), m);
        expr_ref_vector cases(m), targets(m);
        cases.push_back(m.mk_eq(x, y));
        for (unsigned src = 0; src < n; ++src) {
            if (reach[src].empty())
                continue;
            if (!m.inc())
                return;
            targets.reset();
            for (unsigned w : reach[src])
                if (w != src)
                    targets.push_back(m.mk_eq(y, vals.get(w)));
            if (!targets.empty())
                cases.push_back(m.mk_and(m.mk_eq(x, vals.get(src)), mk_or(targets)));
        }
        func_interp* fi = alloc(func_interp, m, 2);
        fi->set_else(mk_or(cases));
        mg.get_model().register_decl(r.decl(), fi);
    }

    void theory_special_relations::init_model(model_generator & m) {
        for (auto const& kv : m_relations) {
            switch (kv.m_value->m_property) {
            case sr_lo:
                init_model_lo(*kv.m_value, m);
                break;
            case sr_plo:
                init_model_plo(*kv.m_value, m);
                break;
            case sr_to:
                init_model_to(*kv.m_value, m);
                break;
            case sr_po:
                // finalize_model creates the model when it is checked against quantifiers
                if (!ctx.internalized_quantifiers())
                    init_model_po(*kv.m_value, m, true);
                break;
            case sr_tc:
                // built by finalize_model from the interpretation of the base relation.
                break;
            default:
                // other 28 combinations of 0x1F
                NOT_IMPLEMENTED_YET();
            }
        }
    }

    void theory_special_relations::finalize_model(model_generator & mg) {
        // the partial orders come first: the closure of a partial order is the order itself,
        // init_model_tc refers to its interpretation.
        for (auto const& kv : m_relations)
            if (kv.m_value->m_property == sr_po && ctx.internalized_quantifiers())
                finalize_model_po(*kv.m_value, mg);
        func_decl_set done;
        for (auto const& kv : m_relations)
            if (kv.m_value->m_property == sr_tc)
                init_model_tc(kv.m_value->decl(), mg, done);
    }

    /**
       \brief the special relations over a Boolean range are transitive:
       partial, linear, piecewise linear and tree orders, and transitive closures.
     */
    bool theory_special_relations::is_transitive(func_decl* f) const {
        return m_util.is_special_relation(f) && !m_util.is_ac(f);
    }

    /**
       \brief the closure of a partial, linear, piecewise linear or tree order is the order, it is reflexive.
       For TC(TC(f)) it is the closure of f.
     */
    bool theory_special_relations::is_reflexive_tc(func_decl* tcf) const {
        func_decl* f = m_util.get_relation(tcf);
        while (m_util.is_tc(f))
            f = m_util.get_relation(f);
        return is_transitive(f);
    }

    /**
       \brief the interpretation of an uninterpreted relation f is a finite table
       when it has no else value or the else value is false.
       It is not when f is a macro, the macros are added to the model after the theories.
     */
    bool theory_special_relations::has_table_model(func_decl* f, proto_model& mdl) const {
        if (f->get_family_id() != null_family_id)
            return false;
        func_interp* fi = mdl.get_func_interp(f);
        if (fi && !fi->is_partial() && !get_manager().is_false(fi->get_else()))
            return false;
        expr_ref def(get_manager());
        for (unsigned i = 0; i < ctx.get_num_macros(); ++i)
            if (ctx.get_macro_interpretation(i, def) == f)
                return false;
        return true;
    }

    /**
       \brief model for the transitive closure tcf = TC(f).
       When f is an uninterpreted relation, the interpretation of f is fixed to the finite set
       of pairs where f holds, and the closure is the table of pairs connected by a non-empty path of f.
       Thus, the interpretation of the closure is exact with respect to the interpretation of f,
       and it can be used for model-based quantifier instantiation.
       The closure is transitive, so TC(TC(g)) = TC(g): the model of TC(g) is built first and copied.
       In the other cases, the base relation has no finite table in the model, and the closure
       is approximated over the asserted TC atoms.
       Quantifiers with such closures are not safe for MBQI, see model_checker::is_safe_for_mbqi.
     */
    void theory_special_relations::init_model_tc(func_decl* tcf, model_generator& mg, func_decl_set& done) {
        if (done.contains(tcf))
            return;
        done.insert(tcf);
        func_decl* f = m_util.get_relation(tcf);
        proto_model& mdl = mg.get_model();
        func_interp* tc = nullptr;
        if (m_util.is_tc(f)) {
            init_model_tc(f, mg, done);
            if (func_interp* fi = mdl.get_func_interp(f))
                tc = fi->copy();
        }
        else if (is_transitive(f)) {
            // the order is its own closure.
            if (mdl.get_func_interp(f)) {
                ast_manager& m = get_manager();
                sort* s = f->get_domain(0);
                tc = alloc(func_interp, m, 2);
                tc->set_else(m.mk_app(f, m.mk_var(0, s), m.mk_var(1, s)));
            }
        }
        else if (has_table_model(f, mdl))
            tc = mk_tc_table(f, mdl);

        if (tc)
            mdl.register_decl(tcf, tc);
        else if (relation* r = nullptr; m_relations.find(tcf, r))
            init_model_po(*r, mg, is_reflexive_tc(tcf));
    }

    func_interp* theory_special_relations::mk_tc_table(func_decl* f, proto_model& mdl) {
        ast_manager& m = get_manager();
        func_interp* fi = mdl.get_func_interp(f);
        if (!fi) {
            fi = alloc(func_interp, m, 2);
            mdl.register_decl(f, fi);
        }
        if (fi->is_partial())
            fi->set_else(m.mk_false());

        obj_map<expr, unsigned> node2id;
        ptr_vector<expr> nodes;
        vector<unsigned_vector> succ;
        auto mk_node = [&](expr* v) {
            unsigned id = nodes.size();
            if (!node2id.find(v, id)) {
                node2id.insert(v, id);
                nodes.push_back(v);
                succ.push_back(unsigned_vector());
            }
            return id;
        };
        for (func_entry* e : *fi) {
            if (!m.is_true(e->get_result()))
                continue;
            unsigned src = mk_node(e->get_arg(0));
            unsigned dst = mk_node(e->get_arg(1));
            succ[src].push_back(dst);
        }

        func_interp* tc = alloc(func_interp, m, 2);
        unsigned_vector todo;
        bool_vector reached;
        for (unsigned src = 0; src < nodes.size(); ++src) {
            reached.reset();
            reached.resize(nodes.size(), false);
            todo.append(succ[src]);
            while (!todo.empty()) {
                unsigned dst = todo.back();
                todo.pop_back();
                if (reached[dst])
                    continue;
                reached[dst] = true;
                expr* args[2] = { nodes[src], nodes[dst] };
                tc->insert_new_entry(args, m.mk_true());
                todo.append(succ[dst]);
            }
        }
        tc->set_else(m.mk_false());
        return tc;
    }

    void theory_special_relations::display(std::ostream & out) const {
        if (m_relations.empty())
            return;
        out << "Theory Special Relations\n";
        display_var2enode(out);
        for (auto const& kv : m_relations) 
            kv.m_value->display(*this, out);
    }

    void theory_special_relations::collect_asserted_po_atoms(vector<std::pair<bool_var, bool>>& atoms) const {
        for (auto const& kv : m_relations) {
            relation& r = *kv.m_value;
            if (r.m_property != sr_po) continue;
            for (atom* ap : r.m_asserted_atoms) {
                atoms.push_back(std::make_pair(ap->var(), ap->phase()));
            }
        }
    }
    
    void theory_special_relations::display_atom(std::ostream & out, atom& a) const {
        expr* e = ctx.bool_var2expr(a.var());
        out << (a.phase() ? "" : "(not ") << mk_pp(e, get_manager()) << (a.phase() ? "" : ")") << "\n";
    }


    void theory_special_relations::get_specrels(func_decl_set& rels) const {
        for (auto [f, r] : m_relations) {
            rels.insert(r->m_decl);
            // the model of the relation under a transitive closure is fixed by init_model_tc
            for (func_decl* g = r->m_decl; m_util.is_tc(g); ) {
                g = m_util.get_relation(g);
                rels.insert(g);
            }
        }
    }

    /**
       \brief the uninterpreted relations under a transitive closure that a macro may extend
       after the model of the closure was built.

       The model of TC(f) is the closure of the finite set of pairs where f holds, see init_model_tc.
       Every asserted atom TC(f)(x,y) has a path of asserted atoms of f from x to y, see final_check_tc.
       The closure is monotone in f: when pairs are added to f, the path remains and the atom
       holds in the closure of the extended relation. Only an atom not TC(f)(x,y) can become false.
       So f is a candidate when no negative atom of a closure over f is asserted.

       The model finder takes a candidate only when the closures over it can be extended as well,
       see extend_tc_models, and when no quantifier refers to a closure over it.
     */
    void theory_special_relations::get_extensible_specrels(func_decl_set& rels) const {
        func_decl_set fixed;
        for (auto [f, r] : m_relations) {
            if (!m_util.is_tc(r->m_decl))
                continue;
            func_decl* g = r->m_decl;
            while (m_util.is_tc(g))
                g = m_util.get_relation(g);
            if (g->get_family_id() != null_family_id)
                continue;
            if (any_of(r->m_asserted_atoms, [](atom* a) { return !a->phase(); }))
                fixed.insert(g);
            else
                rels.insert(g);
        }
        // a relation can be under several closures, such as TC(f) and TC(TC(f)).
        for (func_decl* g : fixed)
            rels.remove(g);
    }

    /**
       \brief the relations in rels are candidates of get_extensible_specrels that a macro has extended.
       The model of a closure TC(f) is then still the closure of the table of f that was fixed by init_model_tc.
       It is a subset of the closure of the extended f, and it contains the asserted atoms.
       The pairs of the extended f are added to it. The result T contains f and is contained in the closure of f.
       So T is the closure of f if and only if

           T(x, y) & f(y, z) => T(x, z)

       holds in the model. It does for f(x, y) := x < y. It does not for f(x, y) := y = x + 1 with the table
       { (0, 1) }: T(0, 1) and f(1, 2) hold, T(0, 2) does not.
       The caller has to check it, see model_checker::is_tc_closed, and to take the extension back otherwise.
       A model with a closure that is not exact satisfies the asserted atoms, but it gives values to other
       terms that the solver refutes, such as a = 2 for a = ite(TC(f)(0, 5), 1, 2).

       The closures that were extended are added to tcs.
       Returns false if a closure over an extended relation has no table to extend.
     */
    bool theory_special_relations::extend_tc_models(func_decl_set const& rels, proto_model& mdl, func_decl_ref_vector& tcs) const {
        ast_manager& m = get_manager();
        func_decl_set done;
        for (auto [f, r] : m_relations) {
            func_decl* g = f;
            while (m_util.is_tc(g))
                g = m_util.get_relation(g);
            if (!rels.contains(g))
                continue;
            if (!mdl.get_func_interp(g))
                return false;
            // TC(TC(g)) is a copy of TC(g): every closure between f and g is extended.
            for (func_decl* tcf = f; m_util.is_tc(tcf); tcf = m_util.get_relation(tcf)) {
                if (done.contains(tcf))
                    continue;
                done.insert(tcf);
                func_interp* tc = mdl.get_func_interp(tcf);
                if (!tc || !tc->get_else() || !m.is_false(tc->get_else()))
                    return false;
                sort* s = g->get_domain(0);
                expr_ref v0(m.mk_var(0, s), m);
                expr_ref v1(m.mk_var(1, s), m);
                tc->set_else(m.mk_app(g, v0, v1));
                tcs.push_back(tcf);
            }
        }
        return true;
    }

}
