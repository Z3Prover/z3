/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/quantifier_rewriter.h"
#include <unordered_set>

namespace arena {

bool quantifier_rewriter::independent(node_id term, unsigned index) const {
    vector<node_id> todo{term};
    std::unordered_set<uint32_t> seen;
    while (!todo.empty()) {
        if (!b.m.limit().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto n = b.a.find(todo.back());
        todo.pop_back();
        if (seen.contains(n.index)) continue;
        seen.insert(n.index);
        auto k = b.a.get_kind(n);
        // General binder-aware occurs checking belongs to the guarded DER extension.
        if (k == AST_QUANTIFIER) return false;
        if (k == AST_VAR && b.a.get_var_index(n) == index) return false;
        for (auto child : b.args(n)) todo.push_back(child);
    }
    return true;
}

br_status quantifier_rewriter::reduce(node_id n, node_id& result) {
    if (b.a.get_kind(n) != AST_QUANTIFIER) return BR_FAILED;
    auto* q = b.a.get_quantifier_template(n);
    if (is_lambda(q) || q->has_patterns() || q->get_num_no_patterns()) return BR_FAILED;
    auto body = b.a.arg(n, 0);
    bool negated = b.is_basic(body, OP_NOT);
    if (negated) body = b.a.arg(body, 0);
    bool eliminate = b.a.get_kind(body) == AST_VAR && b.a.get_var_index(body) < q->get_num_decls();
    if (b.is_basic(body, OP_EQ)) {
        auto lhs = b.a.arg(body, 0), rhs = b.a.arg(body, 1);
        if (b.a.get_kind(lhs) != AST_VAR || b.a.get_var_index(lhs) >= q->get_num_decls()) std::swap(lhs, rhs);
        if (b.a.get_kind(lhs) == AST_VAR && b.a.get_var_index(lhs) < q->get_num_decls() &&
            (b.is_bool(lhs) || (is_forall(q) == negated)))
            eliminate = independent(rhs, b.a.get_var_index(lhs));
    }
    if (!eliminate) return BR_FAILED;
    result = b.boolean(is_exists(q));
    return BR_DONE;
}

}
