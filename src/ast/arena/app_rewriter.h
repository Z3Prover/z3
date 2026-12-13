/*++
Copyright (c) 2026 Microsoft Corporation
--*/
#pragma once

#include "ast/ast.h"
#include <functional>

namespace arena {

class arena_rewriter;

// Structural postorder traversal. A successful callback supplies a final,
// same-sort replacement; it is not recursively rewritten.
class app_rewriter {
public:
    using reducer = std::function<bool(app*, expr_ref&, proof_ref&)>;
private:
    scoped_ptr<arena_rewriter> m_rewriter;
    bool const m_proofs;
public:
    app_rewriter(ast_manager& m, reducer reduce);
    ~app_rewriter();
    app_rewriter(app_rewriter const&) = delete;
    app_rewriter& operator=(app_rewriter const&) = delete;
    ast_manager& m() const;
    unsigned get_num_steps() const;
    unsigned get_cache_size() const;
    void operator()(expr* term, expr_ref& result, proof_ref& pr);
    void operator()(expr* term, expr_ref& result);
    void reset();
};

}
