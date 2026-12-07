/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    seq_regex_bisim.h

Abstract:

    Union-find based bisimulation algorithm for symbolic regular
    expression equivalence.

    Two regexes p, q are language-equivalent iff their symmetric
    difference p XOR q is empty (accepts no word), so the algorithm
    reduces equivalence checking to an emptiness search on p XOR q's
    derivative automaton - explored by repeatedly taking the symbolic
    derivative of a reached state and visiting its leaves, each leaf
    itself being an XOR-pair (p', q') of a newly reached state pair.

    The key efficiency device is a union-find partition over regex
    states, standing in for the states of that automaton: whenever a
    leaf (p', q') is reached, p' and q' are merged into one class, and
    the pair is pushed onto the worklist for further exploration only
    if that merge was new (the two sides were not already known
    similar). Once merged, p' and q' are treated as interchangeable for
    the rest of the search, so the worklist drains as soon as every
    state reachable from p XOR q has been confirmed similar to its
    counterpart - collapsing what would otherwise be an unbounded
    explicit product-automaton exploration (every syntactically
    distinct pair kept separate forever) down to one bounded by the
    number of distinct similarity classes actually discovered.
    Encountering a nullable leaf at any point means exactly one side
    accepts the empty continuation there and the other does not, which
    both concludes inequivalence immediately and witnesses a
    distinguishing word (the path taken to reach that leaf).

    Regexes may mention free constants (parameters), e.g. the array of
    (re.of_pred A) or the string x of (str.to_re x), and a verdict must
    hold for every interpretation of them. Each derivative leaf is
    therefore paired with its path condition (guard), which is evaluated
    by seq::predicate_algebra:
      - a guard proved unsatisfiable discards the leaf (no interpretation
        takes that edge);
      - every other leaf is explored, so the explored edges
        over-approximate the transitions of every interpretation and an
        l_true verdict is sound for all of them;
      - a path is certain when each of its guards is satisfiable under
        every interpretation. A distinguishing leaf only yields l_false
        on a certain path; on an uncertain path it only rules out l_true.

    The algorithm returns:
        l_true   p and q are equivalent (bisimilar)
        l_false  p and q are inequivalent (a distinguishing prefix exists)
        l_undef  the algorithm could not decide within the configured bound,
                 encountered a regex it cannot reason about, or found a
                 distinguishing leaf only on uncertain paths

Author:

    Nikolaj Bjorner (nbjorner)
    Margus Veanes   (veanes)

--*/
#pragma once

#include "ast/seq_decl_plugin.h"
#include "ast/rewriter/guard_set.h"
#include "util/lbool.h"
#include "util/obj_hashtable.h"
#include "util/union_find.h"

class seq_rewriter;

namespace seq {

    /*
       Union-find based bisimulation algorithm for deciding equivalence
       of two closed regular expressions in ERE.

       Usage:

           seq::regex_bisim bisim(rewriter);
           lbool r = bisim.are_equivalent(p, q);
           if (r == l_true)  // p ≡ q under every interpretation
           if (r == l_false) // p ≢ q under every interpretation
           if (r == l_undef) // cannot decide

       The implementation accepts ground regexes built from the standard
       symbolic regex constructors, and re.of_pred lambdas whose bodies
       are Boolean combinations of concrete character ranges. Other
       lambdas and free de Bruijn variables are unsupported. Free constants
       are allowed; the verdict quantifies over all of their interpretations.
       For unsupported inputs the procedure conservatively returns l_undef.
    */
    class regex_bisim {
    private:
        ast_manager&             m;
        seq_rewriter&            m_rw;
        seq_util                 m_util;
        basic_union_find         m_uf;
        obj_map<expr, unsigned>  m_node_of;
        expr_ref_vector          m_pinned;
        expr_ref_vector          m_worklist;
        // m_certain[i] holds iff m_worklist[i] was reached along a path
        // whose guards are satisfiable under every interpretation.
        bool_vector              m_certain;
        unsigned                 m_num_certain { 0 };
        // Set once a distinguishing leaf is reached along an uncertain
        // path: l_true is then ruled out and only l_false or l_undef remain.
        bool                     m_uncertain  { false };
        predicate_algebra::cache m_guard_cache;
        unsigned                 m_step_bound { 50000 };
        unsigned                 m_steps      { 0 };

        unsigned node_of(expr* r);
        bool merge_leaf(expr* xor_pair);
        void push_work(expr* r, bool certain);
        lbool nullability(expr* r);
        bool is_supported(expr* r);
        // Returns true if the leaf l is non-empty under every
        // interpretation, so that reaching it along a certain path proves
        // that the original pair is inequivalent. Uses the
        // get_info().classical invariant: a classical regex has non-empty
        // language, so a bare classical leaf (implicitly empty XOR r) is
        // a distinguishing prefix. Similarly an XOR of two classical,
        // interpreted regexes with different min_length is distinguishing.
        bool classical_distinguishing(expr* l);
        void reset();

        lbool are_equivalent_core(expr* p, expr* q);

    public:
        regex_bisim(seq_rewriter& rw);

        void set_step_bound(unsigned n) { m_step_bound = n; }

        lbool are_equivalent(expr* p, expr* q);
    };

}
