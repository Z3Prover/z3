/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once
#include "ast/bv_decl_plugin.h"

namespace bv {
bool cheap_circuit_operator(ast_manager& m, bv_util const& bv, expr* t);
unsigned shared_circuit_gates(ast_manager& m, expr_ref_vector const& outs);
}
