/*++
Copyright (c) 2006 Microsoft Corporation

Module Name:

    maximize_ac_sharing.cpp

Abstract:

    <abstract>

Author:

    Leonardo de Moura (leonardo) 2008-10-22.

Revision History:

--*/

#include "ast/rewriter/maximize_ac_sharing.h"
#include "ast/ast_translation.h"
#include "ast/ast_pp.h"


void maximize_ac_sharing::register_kind(decl_kind k) {
    m_kinds.push_back(k);
}


bool maximize_ac_sharing::is_target(func_decl* f, unsigned n) {
    init();
    decl_kind k = f->get_kind();
    return f->is_associative() && n > 2 &&
        std::find(m_kinds.begin(), m_kinds.end(), k) != m_kinds.end();
}

br_status maximize_ac_sharing::reduce_app(func_decl * f, unsigned num_args, expr * const * args, expr_ref & result, proof_ref& result_pr) {
    if (!is_target(f, num_args)) return BR_FAILED;
    ptr_buffer<expr, 128> _args;
    expr * numeral = nullptr;
    if (is_numeral(args[0])) {
        numeral = args[0];
        for (unsigned i = 1; i < num_args; ++i) 
            _args.push_back(args[i]);
        num_args--;
    }
    else {
        _args.append(num_args, args);
    }

    TRACE(ac_sharing_detail, tout << "before-reuse: num_args: " << num_args << "\n";);

#define MAX_NUM_ARGS_FOR_OPT 128

    // Try to reuse already created circuits.
    TRACE(ac_sharing_detail, tout << "args: "; for (unsigned i = 0; i < num_args; ++i) tout << mk_pp(_args[i], m) << "\n";);
    try_to_reuse:
    if (num_args > 1 && num_args < MAX_NUM_ARGS_FOR_OPT) {
        for (unsigned i = 0; i + 1 < num_args; ++i) {
            for (unsigned j = i + 1; j < num_args; ++j) {
                if (contains(f, _args[i], _args[j])) {
                    TRACE(ac_sharing_detail, tout << "reusing args: " << i << " " << j << "\n";);
                    _args[i] = m.mk_app(f, _args[i], _args[j]);
                    SASSERT(num_args > 1);
                    for (unsigned w = j; w + 1 < num_args; ++w) {
                        _args[w] = _args[w+1];
                    }
                    num_args--;
                    goto try_to_reuse;
                }
            }
        }
    }

    
    // Create "tree-like circuit"
    while (true) {
        TRACE(ac_sharing_detail, tout << "tree-loop: num_args: " << num_args << "\n";);
        unsigned j  = 0;
        for (unsigned i = 0; i < num_args; i += 2, ++j) {
            if (i == num_args - 1) {
                _args[j] = _args[i];
            }
            else {
                insert(f, _args[i], _args[i+1]);
                _args[j] = m.mk_app(f, _args[i], _args[i+1]);
            }
        }
        num_args = j;
        if (num_args == 1) {
            if (numeral == nullptr) {
                result = _args[0];
            }
            else {
                result = m.mk_app(f, numeral, _args[0]);
            }
            TRACE(ac_sharing_detail, tout << "result: " << result << "\n";);
            return BR_DONE;
        }
    }

    UNREACHABLE();
    return BR_FAILED;
}

bool maximize_ac_sharing::contains(func_decl * f, expr * arg1, expr * arg2) {
    entry e(f, arg1, arg2);
    return m_cache.contains(&e);
}

void maximize_ac_sharing::insert(func_decl * f, expr * arg1, expr * arg2) {
    entry * e = new (m_region) entry(f, arg1, arg2);
    m_entries.push_back(e);
    m_cache.insert(e);
    m.inc_ref(arg1);
    m.inc_ref(arg2);
}
    
maximize_ac_sharing::maximize_ac_sharing(ast_manager & m):
    m(m),
    m_init(false) {
}

maximize_ac_sharing::~maximize_ac_sharing() {
    restore_entries(0);
}

void maximize_ac_sharing::translate(maximize_ac_sharing const& src, ast_translation& tr) {
    SASSERT(src.m_scopes.empty());
    SASSERT(m_entries.empty());
    init();
    for (entry* e : src.m_entries)
        insert(tr(e->m_decl), tr(e->m_arg1), tr(e->m_arg2));
}


void maximize_ac_sharing::push_scope() {
    init();
    m_scopes.push_back(m_entries.size());
    m_region.push_scope();
}

void maximize_ac_sharing::pop_scope(unsigned num_scopes) {
    SASSERT(num_scopes <= m_scopes.size());
    unsigned new_lvl    = m_scopes.size() - num_scopes;
    unsigned old_lim    = m_scopes[new_lvl];
    restore_entries(old_lim);
    m_region.pop_scope(num_scopes);
    m_scopes.shrink(new_lvl);
}

void maximize_ac_sharing::restore_entries(unsigned old_lim) {
    unsigned i = m_entries.size();
    while (i != old_lim) {
        --i;
        entry * e = m_entries[i];
        m_cache.remove(e);
        m.dec_ref(e->m_arg1);
        m.dec_ref(e->m_arg2);
    }
    m_entries.shrink(old_lim);
}

void maximize_ac_sharing::reset() {
    m_cache.reset();
}

void maximize_bv_sharing::init_core() {
    register_kind(OP_BADD);
    register_kind(OP_BMUL);
    register_kind(OP_BOR);
    register_kind(OP_BAND);
}

bool maximize_bv_sharing::is_numeral(expr * n) const {
    return m_util.is_numeral(n);
}

maximize_bv_sharing::maximize_bv_sharing(ast_manager & m):
    maximize_ac_sharing(m),
    m_util(m) {
}

maximize_bv_sharing_rw::maximize_bv_sharing_rw(ast_manager& m):
    m_cfg(m),
    m_rewriter(m, [this](app* source, expr_ref& result, proof_ref& pr) {
        return m_cfg.reduce_app(source->get_decl(), source->get_num_args(), source->get_args(), result, pr) == BR_DONE;
    }),
    m_unchanged(m), m_unchanged_proofs(m) {}

void maximize_bv_sharing_rw::operator()(expr* term, expr_ref& result, proof_ref& pr) {
    pr = nullptr;
    m_steps = 0;
    expr_ref input(term, m());
    try {
        expr_mark seen;
        ptr_buffer<expr> todo, shared;
        todo.push_back(input);
        while (!todo.empty() && m().inc()) {
            auto* e = todo.back();
            todo.pop_back();
            if (seen.is_marked(e)) continue;
            seen.mark(e);
            if (e != input.get() && m_unchanged.find(e)) {
                if (m().proofs_enabled()) m_unchanged_proofs.find(e);
                continue;
            }
            if (is_quantifier(e) || (is_app(e) && m_cfg.is_target(to_app(e)))) {
                m_rewriter(input, result, pr);
                m_steps = m_rewriter.get_num_steps();
                return;
            }
            if (is_app(e)) {
                if (e != input.get() && to_app(e)->get_num_args() && e->get_ref_count() > 1)
                    shared.push_back(e);
                for (auto* arg : *to_app(e)) todo.push_back(arg);
            }
        }
        if (!todo.empty()) throw rewriter_exception(m().limit().get_cancel_msg());
        for (unsigned i = shared.size(); i-- > 0;) {
            m_unchanged.insert(shared[i], shared[i]);
            if (m().proofs_enabled()) m_unchanged_proofs.insert(shared[i], nullptr);
        }
        result = input;
        if (m().proofs_enabled()) pr = m().mk_reflexivity(input);
    }
    catch (...) {
        if (m().limit().is_canceled()) {
            m_cfg.reset();
            m_rewriter.reset();
            m_unchanged.reset();
            m_unchanged_proofs.reset();
        }
        throw;
    }
}
