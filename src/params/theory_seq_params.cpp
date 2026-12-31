/*++
Copyright (c) 2018 Microsoft Corporation

Module Name:

    theory_seq_params.cpp

Abstract:

    Parameters for sequence theory plugin

Revision History:


--*/

#include "params/theory_seq_params.h"
#include "params/smt_params_helper.hpp"

static void validate_regex_transition_mode(symbol const& s) {
    if (s == "light-ant" || s == "brz")
        return;
    throw default_exception("Invalid seq regex transition mode. Legal values are light-ant, brz");
}

static void validate_regex_orientation(symbol const& s) {
    if (s == "forward" || s == "reversed" || s == "retry")
        return;
    throw default_exception("Invalid seq regex orientation. Legal values are forward, reversed, retry");
}

void theory_seq_params::validate_params(params_ref const & _p) {
    smt_params_helper p(_p);
    validate_regex_transition_mode(p.seq_regex_transition_mode());
    validate_regex_orientation(p.seq_regex_orientation());
}

void theory_seq_params::updt_params(params_ref const & _p) {
    // validate before updating: an invalid value must not replace a valid one.
    validate_params(_p);
    smt_params_helper p(_p);
    m_seq_regex_budget = p.seq_regex_budget();
    m_seq_regex_split = p.seq_regex_split();
    m_seq_regex_transition_mode = p.seq_regex_transition_mode();
    m_seq_regex_orientation = p.seq_regex_orientation();
    m_seq_eq_approx = p.seq_eq_approx();
    m_seq_power_trichotomy = p.seq_power_trichotomy();
    m_seq_mem_parikh = p.seq_mem_parikh();
    m_seq_monadic_leaf = p.seq_monadic_leaf();
    m_seq_monadic_leaf_budget = p.seq_monadic_leaf_budget();
    m_seq_block_compression = p.seq_block_compression();
    m_seq_monadic_leaf_root = p.seq_monadic_leaf_root();
    m_seq_monadic_leaf_budget_root = p.seq_monadic_leaf_budget_root();
    m_seq_monadic_leaf_root_period = p.seq_monadic_leaf_root_period();
    m_seq_regex_precheck = p.seq_regex_precheck();
    m_seq_mem_monadic_endgame = p.seq_mem_monadic_endgame();
}
