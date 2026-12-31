/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_req_facet.cpp

Abstract:

    See seq_req_facet.h.

Author:

    Nikolaj Bjorner (nbjorner) 2026
    Clemens Eisenhofer 2026
    Margus Veanes 2026

--*/
#include "ast/seq/seq_req_facet.h"
#include "ast/rewriter/seq_regex_bisim.h"
#include "ast/ast_pp.h"
#include <algorithm>

namespace seq {

    expr_ref str_req::fact(seq_util& u) const {
        ast_manager& m = u.get_manager();
        expr_ref result(m.mk_eq(m_p, m_q), m);
        if (!m_is_eq)
            result = m.mk_not(result);
        return result;
    }

    void req_facet::set_status(unsigned idx, lbool status) {
        m_trail.push(vector_field_trail<str_req, lbool>(m_reqs, idx, &str_req::m_status));
        m_reqs[idx].m_status = status;
    }

    void req_facet::advance_qhead(unsigned head) {
        m_trail.push(value_trail<unsigned>(m_qhead));
        m_qhead = head;
    }

    void req_facet::remove(unsigned idx, symbol rule) {
        if (m_dm.proofs_enabled()) {
            m_trail.push(vector_field_trail<str_req, proof_ref>(m_reqs, idx, &str_req::m_proof));
            m_reqs[idx].m_proof = m_dm.mk_proof(rule, m.mk_true(), nullptr, { m_reqs[idx].m_proof.get() });
        }
        m_trail.push(vector_erase_trail<str_req>(m_reqs, idx));
        m_reqs.erase(m_reqs.begin() + idx);
        // Removing a resolved request below `m_qhead` shifts later entries
        // down, so move `m_qhead` back to the same logical boundary.
        if (idx < m_qhead)
            advance_qhead(m_qhead - 1);
    }

    stx::facet_i* req_facet::clone(trail_stack& trail) const {
        req_facet* f = alloc(req_facet, trail, m, u, m_dm);
        f->m_reqs.append(m_reqs);
        f->m_qhead = m_qhead;
        return f;
    }

    std::ostream& req_facet::display(std::ostream& out) const {
        out << "req_facet: " << m_reqs.size() << " request(s), qhead=" << m_qhead << "\n";
        for (auto const& r : m_reqs) {
            out << "  " << mk_pp(r.m_p.get(), m) << (r.m_is_eq ? " = " : " != ") << mk_pp(r.m_q.get(), m)
                << "  [status=" << r.m_status << "]\n";
        }
        return out;
    }

    stx::simplify_result req_propagation::propagate(eq_tree::node& n) {
        auto ac = get_ambient(n);
        auto& f = ac.req_facet_ref();
        m_stats.m_num_propagate++;

        bool changed = false;
        unsigned head = f.qhead();
        // Examine every request from `qhead()` to the end exactly once.
        // Undecided requests are left behind because this facet never
        // mutates their `p/q`.
        while (head < f.reqs().size()) {
            str_req const& r = f.reqs()[head];
            regex_bisim bisim(m_rw);
            lbool verdict = bisim.are_equivalent(r.m_p, r.m_q);
            switch (verdict) {
            case l_true:
                if (r.m_is_eq) {
                    // p = q confirmed: discharge.
                    f.remove(head, symbol("regex-bisimulation-equivalent"));
                    changed = true;
                    continue; // re-examine same index (now the next request)
                }
                else {
                    // p != q was asserted, but p and q are equivalent: conflict.
                    n.set_conflict(stx::br_plugin_base, r.m_dep);
                    return stx::simplify_result::conflict;
                }
            case l_false:
                if (!r.m_is_eq) {
                    // p != q confirmed: discharge.
                    f.remove(head, symbol("regex-bisimulation-distinct"));
                    changed = true;
                    continue;
                }
                else {
                    // p = q was asserted, but p and q are distinct: conflict.
                    n.set_conflict(stx::br_plugin_base, r.m_dep);
                    return stx::simplify_result::conflict;
                }
            case l_undef:
            default:
                if (r.m_status != l_undef)
                    ; // already recorded, nothing to change
                else
                    f.set_status(head, l_undef);
                ++head;
                break;
            }
        }
        if (head != f.qhead()) {
            f.advance_qhead(head);
            changed = true;
        }
        m_stats.m_num_resolved += changed ? 1 : 0;
        if (!changed)
            return stx::simplify_result::noop;
        return f.is_satisfied() ? stx::simplify_result::satisfied : stx::simplify_result::proceed;
    }

} // namespace seq
