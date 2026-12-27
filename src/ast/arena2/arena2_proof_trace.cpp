/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena2/arena2_proof_trace.h"
#include "ast/arena2/rewrite_arena2.h"
#include "ast/rewriter/rewriter_types.h"

namespace arena2 {

expr_ref proof_trace::term(node_id id) {
    return id.valid() ? bridge.export_version(id) : expr_ref(m);
}

unsigned proof_trace::add(kind k, node_id before, node_id after, unsigned n,
                          unsigned const* premises, symbol const& rule) {
    scoped_ptr<step> s(alloc(step, m, k, term(before), term(after)));
    s->rule = rule;
    for (unsigned i = 0; i < n; ++i)
        if (premises[i] != none) s->premises.push_back(premises[i]);
    steps.push_back(s.get());
    s.detach();
    return steps.size() - 1;
}

unsigned proof_trace::rewrite(node_id before, node_id after, symbol const& rule) {
    return add(kind::rewrite, before, after, 0, nullptr, rule);
}

unsigned proof_trace::transitivity(unsigned first, unsigned second) {
    if (first == none) return second;
    if (second == none) return first;
    unsigned premises[] = {first, second};
    return add(kind::transitivity, node_id{}, node_id{}, 2, premises);
}

unsigned proof_trace::given(proof* p) {
    if (!p) return none;
    auto id = add(kind::given, node_id{}, node_id{});
    steps[id]->value = p;
    return id;
}

proof_ref proof_trace::extract(unsigned id) {
    if (id == none) return proof_ref(m);
    unsigned_vector todo;
    todo.push_back(id);
    while (!todo.empty()) {
        auto& s = *steps[todo.back()];
        if (s.value) { todo.pop_back(); continue; }
        if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        bool ready = true;
        for (auto premise : s.premises)
            if (!steps[premise]->value) { todo.push_back(premise); ready = false; }
        if (!ready) continue;
        if (s.tag == kind::transitivity)
            s.value = m.mk_transitivity(steps[s.premises[0]]->value, steps[s.premises[1]]->value);
        else {
            expr* before = s.before;
            expr* after = s.after;
            switch (s.tag) {
            case kind::rewrite: s.value = m.mk_rewrite(before, after, s.rule); break;
            case kind::congruence: {
                ptr_buffer<proof, 3> premises;
                for (auto premise : s.premises) premises.push_back(steps[premise]->value);
                s.value = m.mk_congruence(to_app(before), to_app(after), premises.size(), premises.data());
                break;
            }
            case kind::quantifier: {
                proof_ref body(m);
                if (s.premises.empty()) body = m.mk_reflexivity(to_quantifier(before)->get_expr());
                else body = steps[s.premises[0]]->value;
                proof_ref bound(m.mk_bind_proof(to_quantifier(before), body), m);
                s.value = m.mk_quant_intro(to_quantifier(before), to_quantifier(after), bound);
                break;
            }
            case kind::eliminate: s.value = m.mk_elim_unused_vars(to_quantifier(before), after); break;
            default: UNREACHABLE();
            }
        }
        todo.pop_back();
    }
    return proof_ref(steps[id]->value, m);
}

}
