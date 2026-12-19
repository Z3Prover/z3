/*++
Copyright (c) 2011 Microsoft Corporation

Module Name:

    bv1_blaster_tactic.h

Author:

    Leonardo (leonardo) 2011-10-25

Tactic Documentation:

## Tactic bv1-blast

### Short Description

Reduce bit-vector expressions into bit-vectors of size 1.

### Long Description

Rewriter for "blasting" bit-vectors of size n into bit-vectors of size 1.
Equality, ite, concat, extract and bvxor are decomposed bit by bit.
Other bit-vector terms, including bound variables, are kept and split
into 1-bit extracts. The default QF_BV strategy applies this tactic only
to goals accepted by the is-qfbv-eq probe.
This transformation is useful for handling benchmarks that contain
many BV equalities. 

### Example

```z3
(declare-const x (_ BitVec 8))
(declare-const y (_ BitVec 4))
(declare-const z (_ BitVec 4))
(assert (= (concat y z) x))
    (apply bv1-blast)
```

--*/
#pragma once

#include "util/params.h"
#include "tactic/dependent_expr_state_tactic.h"
#include "tactic/probe.h"
#include "ast/simplifiers/bv1_blaster.h"
#include "tactic/tactic.h"
class ast_manager;
class tactic;

inline tactic * mk_bv1_blaster_tactic(ast_manager & m, params_ref const & p = params_ref()) {
    return alloc(dependent_expr_state_tactic, m, p,
        [](auto& m, auto& p, auto& s) -> dependent_expr_simplifier* {
            return alloc(bv1_blaster_simplifier, m, p, s);
        });
}

probe * mk_is_qfbv_eq_probe();
Z3_ADD_TACTIC(bv1_blast, "bv1-blast", "reduce bit-vector expressions into bit-vectors of size 1.", mk_bv1_blaster_tactic(m, p));
Z3_ADD_PROBE(is_qfbv_eq, "is-qfbv-eq", "true if the goal is in a fragment of QF_BV which uses only =, extract, concat.", mk_is_qfbv_eq_probe());

