/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena.cpp

Abstract:

    Rewrite state over arena_table. See rewrite_arena.h.

    Query counts follow rewrite_arena: a node's count is the number of root slots
    resolving to it plus the argument occurrences of reachable parents, where a
    parent's arguments are its argument view. replace() moves the replaced node's count
    to the target; record_rewrite() leaves counts on the recorded node.

    Every write to per-node state is preceded by a journal record holding the previous
    value, and the journal is undone in reverse order.

--*/
#include "ast/arena/rewrite_arena.h"
#include "ast/arena/arena_proof.h"
#include "ast/bv_decl_plugin.h"
#include "ast/rewriter/rewriter_types.h"
#include "util/buffer.h"
#include "util/uint_set.h"
#include <algorithm>
#include <limits>
#include <stdexcept>
#include <ostream>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>

namespace arena {

namespace {
    constexpr unsigned none = ~0u;
}

struct rewrite_arena::imp {
    struct node_state {
        node_id root;               // null while unprocessed
        unsigned proof_index;       // current version
        unsigned origin;            // definition version
        unsigned query_count;
        unsigned query_index;
        unsigned rewrite_proof;
        unsigned root_slots;
        unsigned rep;               // replacement-class representative
        unsigned class_next;        // circular list of class members
        unsigned depth;
        bool dirty, recorded, ground, binders;
    };
    static_assert(std::is_trivially_copyable_v<node_state>);

    // One mutable field of a node, so a journal record stays 32 bytes. `flag` carries
    // the Boolean that changes together with the field: dirty with proof_index
    // (version), recorded with root.
    enum class field : uint8_t { version, dirty, root, rewrite_proof, root_slots, rep };
    struct field_undo { unsigned index; unsigned old; field f; bool flag; };
    struct allocation_undo { unsigned size; unsigned proof; };
    struct proof_undo { unsigned size; unsigned children; };
    struct root_undo { unsigned size; unsigned index; node_id old; };
    struct query_undo { unsigned node_index; unsigned count; unsigned index; unsigned size; };
    struct admission_undo { unsigned size; unsigned args; };
    struct splice_undo { unsigned a, b; };
    struct update_record {
        enum class tag_t { field, allocation, proof, root, query, admission, splice };
        uint64_t serial;
        tag_t tag;
        union {
            field_undo field_value;
            allocation_undo allocation_value;
            proof_undo proof_value;
            root_undo root_value;
            query_undo query_value;
            admission_undo admission_value;
            splice_undo splice_value;
        };
        update_record(uint64_t s, field_undo const& u): serial(s), tag(tag_t::field), field_value(u) {}
        update_record(uint64_t s, allocation_undo const& u): serial(s), tag(tag_t::allocation), allocation_value(u) {}
        update_record(uint64_t s, proof_undo const& u): serial(s), tag(tag_t::proof), proof_value(u) {}
        update_record(uint64_t s, root_undo const& u): serial(s), tag(tag_t::root), root_value(u) {}
        update_record(uint64_t s, query_undo const& u): serial(s), tag(tag_t::query), query_value(u) {}
        update_record(uint64_t s, admission_undo const& u): serial(s), tag(tag_t::admission), admission_value(u) {}
        update_record(uint64_t s, splice_undo const& u): serial(s), tag(tag_t::splice), splice_value(u) {}
    };
    static_assert(std::is_trivially_copyable_v<update_record>);
    static_assert(sizeof(update_record) <= 32);

    struct scope { unsigned limit; uint64_t id; };

    struct admission_event {
        enum class kind { definition, replacement, root, remove } tag;
        node_id node, target;
        unsigned slot = 0;
        unsigned assertion = proof_record::no_premise;
        unsigned args = 0;
    };

    ast_manager& m;
    arena_table t;
    ptr_vector<rewrite_arena_bridge> bridges;
    svector<node_state> st;
    expr_ref_vector proof_terms;
    vector<proof_record> proof_journal;
    unsigned_vector proof_children;
    svector<update_record> journal;
    bool journal_suspended = false;
    // Set when a bound-variable node is allocated; rollbacks keep it (conservative).
    bool ever_var = false;
    svector<scope> scopes;
    uint64_t base_serial = 0;
    uint64_t next_token = 1;
    statistics* stats = nullptr;
    vector<node_id> roots;
    vector<node_id> reachable;
    bool admission_enabled = false;
    vector<admission_event> admission;
    vector<node_id> admission_args;
    std::unordered_map<unsigned, uint64_t> admission_births;
    uint64_t next_birth = 1;
    size_t node_limit = SIZE_MAX;
    size_t memory_limit = SIZE_MAX;
    // Classes moved by replace(); monotone (rollback keeps it), so is_settled stays conservative.
    uint64_t moves = 0;

    explicit imp(ast_manager& m): m(m), t(m), proof_terms(m) {}

    void count(uint64_t statistics::* field) const { if (stats) ++(stats->*field); }
    void check_cancel() const { if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG); }

    node_state& state(unsigned i) { return st[i]; }
    node_state const& state(unsigned i) const { return st[i]; }

    bool contains(node_id n) const { return t.contains(n); }
    void check(node_id n) const { if (!contains(n)) throw std::invalid_argument("invalid rewrite arena node"); }
    expr* get(node_id n) const { return t.get_unchecked(n.index); }

    // root names another node: replaced or recorded.
    bool replaced(node_id n) const {
        auto const& s = st[n.index];
        return s.root.valid() && s.root != n;
    }
    // Merged into another class by replace().
    bool moved(node_id n) const { return replaced(n) && !st[n.index].recorded; }
    node_id view(unsigned index) const { return {st[index].rep}; }
    node_id view_child(node_id n, unsigned i) const { return view(child(get(n), i)->get_id()); }
    unsigned arity(node_id n) const { return num_children(get(n)); }

    node_id find(node_id n) const {
        check(n);
        unsigned x = st[n.index].rep;
        for (;;) {
            auto const& s = st[x];
            if (!s.root.valid() || s.root.index == x) return {x};
            SASSERT(s.recorded);
            count(&statistics::representative_hops);
            x = st[s.root.index].rep;
        }
    }

    uint64_t fresh() {
        if (next_token == std::numeric_limits<uint64_t>::max())
            throw std::overflow_error("rewrite arena identity exhausted");
        return next_token++;
    }

    checkpoint mark() const {
        checkpoint c;
        c.m_owner = this;
        c.m_position = journal.size();
        c.m_serial = journal.empty() ? base_serial : journal.back().serial;
        c.m_scope = scopes.empty() ? 0 : scopes.back().id;
        return c;
    }

    void validate(checkpoint const& c) const {
        if (c.m_owner != this || c.m_scope != (scopes.empty() ? 0 : scopes.back().id) ||
            c.m_position > journal.size() ||
            c.m_serial != (c.m_position == 0 ? base_serial : journal[c.m_position - 1].serial))
            throw std::invalid_argument("invalid rewrite arena checkpoint");
    }

    template<typename T> void save(T const& value) {
        if (journal_suspended) return;
        journal.push_back(update_record(fresh(), value));
        if (stats) stats->peak_undo_bytes = std::max<uint64_t>(stats->peak_undo_bytes, journal.size() * sizeof(update_record));
    }
    void save_field(unsigned i, field f) {
        auto const& n = st[i];
        unsigned old = 0;
        bool flag = false;
        switch (f) {
        case field::version: old = n.proof_index; flag = n.dirty; break;
        case field::dirty: flag = n.dirty; break;
        case field::root: old = n.root.index; flag = n.recorded; break;
        case field::rewrite_proof: old = n.rewrite_proof; break;
        case field::root_slots: old = n.root_slots; break;
        case field::rep: old = n.rep; break;
        }
        save(field_undo{i, old, f, flag});
    }

    void admit(admission_event const& e) {
        if (!admission_enabled) return;
        save(admission_undo{admission.size(), admission_args.size()});
        admission.push_back(e);
    }

    void restore(unsigned position) {
        bool removed = false;
        while (journal.size() > position) {
            auto const& r = journal.back();
            switch (r.tag) {
            case update_record::tag_t::field: {
                auto const& u = r.field_value;
                auto& n = st[u.index];
                switch (u.f) {
                case field::version: n.proof_index = u.old; n.dirty = u.flag; break;
                case field::dirty: n.dirty = u.flag; break;
                case field::root: n.root = node_id{u.old}; n.recorded = u.flag; break;
                case field::rewrite_proof: n.rewrite_proof = u.old; break;
                case field::root_slots: n.root_slots = u.old; break;
                case field::rep: n.rep = u.old; break;
                }
                break;
            }
            case update_record::tag_t::splice:
                std::swap(st[r.splice_value.a].class_next, st[r.splice_value.b].class_next);
                break;
            case update_record::tag_t::admission:
                admission.shrink(r.admission_value.size);
                admission_args.shrink(r.admission_value.args);
                break;
            case update_record::tag_t::allocation: {
                auto const& u = r.allocation_value;
                if (proof_journal.size() > u.proof) {
                    proof_children.shrink(proof_journal[u.proof].child_begin);
                    proof_journal.shrink(u.proof);
                    proof_terms.shrink(u.proof);
                }
                if (admission_enabled)
                    for (unsigned i = u.size; i < t.size(); ++i) admission_births.erase(t.inserted(i).index);
                removed |= u.size < t.size();
                t.shrink(u.size);
                break;
            }
            case update_record::tag_t::proof:
                proof_journal.shrink(r.proof_value.size);
                proof_terms.shrink(r.proof_value.size);
                proof_children.shrink(r.proof_value.children);
                break;
            case update_record::tag_t::root: {
                auto const& u = r.root_value;
                if (u.index < u.size) roots[u.index] = u.old;
                roots.shrink(u.size);
                break;
            }
            case update_record::tag_t::query: {
                auto const& u = r.query_value;
                node_id id{u.node_index};
                if (reachable.size() < u.size) {
                    if (u.index < reachable.size()) {
                        auto last = reachable[u.index];
                        st[last.index].query_index = reachable.size();
                        reachable.push_back(last);
                        reachable[u.index] = id;
                    }
                    else reachable.push_back(id);
                }
                else reachable.shrink(u.size);
                st[id.index].query_count = u.count;
                st[id.index].query_index = u.index;
                break;
            }
            }
            journal.pop_back();
        }
        if (removed)
            for (auto* bridge : bridges) bridge->discard_removed();
    }

    template<typename F> void mutate(F&& f) {
        unsigned begin = journal.size();
        try { f(); }
        catch (...) { restore(begin); throw; }
    }

    // Live uses of a representative: cells of its class members whose owner is not
    // replaced. Visits members starting at rep; returns the next live (member, cell).
    // Skips use cells of replaced owners; with recorded set, only of moved (merged) owners.
    void live(unsigned rep, unsigned& member, unsigned& cell, bool recorded = false) const {
        for (;;) {
            while (cell != arena_table::null_cell &&
                   (recorded ? moved({t.cell(cell).parent}) : replaced({t.cell(cell).parent})))
                cell = t.cell(cell).next;
            if (cell != arena_table::null_cell) return;
            member = st[member].class_next;
            if (member == rep) return;
            cell = t.first_use({member});
        }
    }
    void first_live(unsigned rep, unsigned& member, unsigned& cell, bool recorded = false) const {
        member = rep;
        cell = t.first_use({rep});
        live(rep, member, cell, recorded);
    }
    void next_live(unsigned rep, unsigned& member, unsigned& cell, bool recorded = false) const {
        cell = t.cell(cell).next;
        live(rep, member, cell, recorded);
    }
    template<typename F> void for_each_parent(node_id rep, F&& f, bool recorded = false) const {
        unsigned member, cell;
        for (first_live(rep.index, member, cell, recorded); cell != arena_table::null_cell;
             next_live(rep.index, member, cell, recorded))
            f(t.cell(cell));
    }

    void adjust_query(node_id id, unsigned amount, bool increase) {
        struct entry { node_id id; unsigned amount; };
        sbuffer<entry, 16> todo;
        todo.push_back({id, amount});
        while (!todo.empty()) {
            check_cancel();
            auto [current, delta] = todo.back();
            todo.pop_back();
            count(&statistics::query_visits);
            auto& n = st[current.index];
            if (increase && n.query_count > std::numeric_limits<unsigned>::max() - delta)
                throw std::overflow_error("rewrite arena query use count exhausted");
            SASSERT(increase || n.query_count >= delta);
            save(query_undo{current.index, n.query_count, n.query_index, reachable.size()});
            unsigned before = n.query_count;
            if (increase) n.query_count += delta;
            else n.query_count -= delta;
            if (before && n.query_count) continue;
            if (increase) {
                n.query_index = reachable.size();
                reachable.push_back(current);
                if (stats) stats->peak_query_nodes = std::max<uint64_t>(stats->peak_query_nodes, reachable.size());
            }
            else {
                unsigned index = n.query_index;
                auto last = reachable.back();
                if (last != current) {
                    st[last.index].query_index = index;
                    reachable[index] = last;
                }
                reachable.pop_back();
                n.query_index = none;
            }
            for (unsigned i = 0; i < arity(current); ++i)
                todo.push_back({view_child(current, i), 1});
        }
    }

    bool reaches(node_id from, node_id to) const {
        vector<node_id> todo{from};
        uint_set seen;
        while (!todo.empty()) {
            node_id id = find(todo.back());
            todo.pop_back();
            if (id == to) return true;
            if (seen.contains(id.index)) continue;
            seen.insert(id.index);
            for (unsigned i = 0; i < arity(id); ++i)
                todo.push_back(view_child(id, i));
        }
        return false;
    }

    expr* version_term(unsigned version, bool exporting = false) {
        check_cancel();
        if (exporting) count(&statistics::export_visits);
        if (proof_terms.get(version)) return proof_terms.get(version);
        struct frame { unsigned version; unsigned child = 0; };
        vector<frame> todo;
        todo.push_back({version});
        ptr_buffer<expr, 3> args;
        while (!todo.empty()) {
            check_cancel();
            unsigned index = todo.back().version;
            if (proof_terms.get(index)) { todo.pop_back(); continue; }
            auto const& record = proof_journal[index];
            if (record.tag == proof_record::kind::replacement) {
                if (!proof_terms.get(record.target_version)) {
                    todo.push_back({record.target_version});
                    continue;
                }
                proof_terms.set(index, proof_terms.get(record.target_version));
            }
            else {
                if (todo.back().child < record.child_count) {
                    unsigned c = proof_children[record.child_begin + todo.back().child++];
                    if (!proof_terms.get(c)) todo.push_back({c});
                    continue;
                }
                args.reset();
                for (unsigned i = 0; i < record.child_count; ++i)
                    args.push_back(proof_terms.get(proof_children[record.child_begin + i]));
                expr* e = get(record.node);
                expr_ref result(m);
                if (is_app(e))
                    result = m.mk_app(to_app(e)->get_decl(), args.size(), args.data());
                else if (is_quantifier(e)) {
                    auto* q = to_quantifier(e);
                    result = m.update_quantifier(q, q->get_num_patterns(), args.data() + 1, q->get_num_no_patterns(),
                                                 args.data() + 1 + q->get_num_patterns(), args[0]);
                }
                else result = e;
                proof_terms.set(index, result);
                count(exporting ? &statistics::export_visits : &statistics::materializations);
            }
            todo.pop_back();
        }
        return proof_terms.get(version);
    }

    void note_history() {
        if (stats) stats->peak_history_bytes = std::max<uint64_t>(stats->peak_history_bytes,
            proof_journal.size() * sizeof(proof_record) + proof_children.size() * sizeof(unsigned) +
            proof_terms.size() * sizeof(expr*));
    }

    unsigned record(proof_record::kind tag, node_id node, node_id target,
                    symbol const& rule = symbol::null, unsigned assertion = proof_record::no_premise) {
        save(proof_undo{proof_journal.size(), proof_children.size()});
        save_field(node.index, field::version);
        return append_record(tag, node, target, rule, assertion);
    }

    // Replacement and congruence versions; definitions are appended by allocate.
    unsigned append_record(proof_record::kind tag, node_id node, node_id target,
                           symbol const& rule, unsigned assertion) {
        SASSERT(tag != proof_record::kind::definition);
        proof_terms.push_back(nullptr);
        unsigned index = proof_journal.size();
        unsigned target_version = proof_record::no_premise;
        unsigned begin = proof_children.size();
        if (tag == proof_record::kind::replacement)
            target_version = st[target.index].proof_index;
        else
            for (unsigned i = 0; i < arity(node); ++i) {
                proof_children.push_back(st[view_child(node, i).index].proof_index);
                count(&statistics::child_version_entries);
            }
        proof_journal.push_back({tag, node, target, nullptr, nullptr, rule, st[node.index].proof_index,
                                 target_version, begin, proof_children.size() - begin, assertion});
        st[node.index].proof_index = index;
        st[node.index].dirty = false;
        count(&statistics::snapshots);
        if (tag == proof_record::kind::replacement)
            admit({admission_event::kind::replacement, node, target, 0, assertion});
        note_history();
        return index;
    }

    // Recorded owners keep their versions and query state, so they are invalidated too.
    void invalidate_ancestors(node_id id) {
        vector<node_id> todo;
        for_each_parent(id, [&](arena_table::use const& u) { todo.push_back({u.parent}); }, true);
        while (!todo.empty()) {
            auto current = todo.back();
            todo.pop_back();
            check_cancel();
            if (st[current.index].dirty) continue;
            count(&statistics::ancestor_visits);
            save_field(current.index, field::dirty);
            st[current.index].dirty = true;
            // A parent's argument view resolves to its class representative.
            for_each_parent({st[current.index].rep}, [&](arena_table::use const& u) { todo.push_back({u.parent}); }, true);
        }
    }

    void ensure_version(node_id root) {
        if (!st[root.index].dirty) return;
        struct frame { node_id id; unsigned next = 0; };
        vector<frame> todo;
        todo.push_back({root});
        while (!todo.empty()) {
            check_cancel();
            auto& f = todo.back();
            if (f.next < arity(f.id)) {
                auto c = view_child(f.id, f.next++);
                if (st[c.index].dirty) todo.push_back({c});
                continue;
            }
            record(proof_record::kind::congruence, f.id, {});
            todo.pop_back();
        }
    }

    // Inserts e, whose children are inserted, with its state and definition version.
    node_id allocate(expr* e) {
        if (node_limit != SIZE_MAX && t.size() >= node_limit) throw rewrite_arena::node_limit{};
        if (memory_limit != SIZE_MAX && (t.size() & 1023) == 0 && memory::get_allocation_size() > memory_limit)
            throw rewriter_exception(Z3_MAX_MEMORY_MSG);
        node_id id{e->get_id()};
        mutate([&] {
            save(allocation_undo{t.size(), proof_journal.size()});
            t.insert(e);
            if (st.size() < t.capacity()) st.resize(t.capacity());
            auto& s = st[id.index];
            s = node_state{};
            s.proof_index = s.origin = s.query_index = s.rewrite_proof = none;
            s.rep = s.class_next = id.index;
            s.ground = is_app(e);
            s.binders = is_quantifier(e);
            ever_var |= is_var(e);
            unsigned n = num_children(e);
            bool stale = false;
            unsigned begin = proof_children.size();
            for (unsigned i = 0; i < n; ++i) {
                unsigned c = child(e, i)->get_id();
                auto const& cs = st[c];
                auto const& vs = st[cs.rep];
                s.depth = std::max(s.depth, cs.depth + 1);
                s.ground &= cs.ground;
                s.binders |= cs.binders;
                stale |= cs.rep != c || vs.dirty || vs.proof_index != cs.origin;
                proof_children.push_back(cs.origin);
            }
            unsigned index = proof_journal.size();
            proof_terms.push_back(e);
            proof_journal.push_back({proof_record::kind::definition, id, {}, e, e, symbol::null,
                                     proof_record::no_premise, proof_record::no_premise, begin, n,
                                     proof_record::no_premise});
            s.proof_index = s.origin = index;
            s.dirty = stale;
            if (admission_enabled) {
                if (next_birth == UINT64_MAX) throw std::overflow_error("admission birth ID exhausted");
                admission_births.emplace(id.index, next_birth++);
                admit({admission_event::kind::definition, id, {}, 0, proof_record::no_premise, admission_args.size()});
                for (unsigned i = 0; i < n; ++i) admission_args.push_back({child(e, i)->get_id()});
            }
            count(&statistics::allocations);
            if (stats) stats->peak_nodes = std::max<uint64_t>(stats->peak_nodes, t.size());
            note_history();
        });
        return id;
    }

    // Constructors pass imported = false: like arena1, a built node counts as an allocation,
    // not an import visit.
    node_id import(expr* e, bool imported = true) {
        if (t.contains(e)) { count(&statistics::shared_hits); return {e->get_id()}; }
        unsigned begin = journal.size();
        try {
            struct frame { expr* e; unsigned next; };
            sbuffer<frame, 32> todo;
            todo.push_back({e, 0});
            while (!todo.empty()) {
                check_cancel();
                auto& f = todo.back();
                if (f.next < num_children(f.e)) {
                    expr* c = child(f.e, f.next++);
                    if (!t.contains(c)) todo.push_back({c, 0});
                    continue;
                }
                expr* current = f.e;
                todo.pop_back();
                if (t.contains(current)) continue;
                if (imported) count(&statistics::import_visits);
                allocate(current);
            }
        }
        catch (...) { restore(begin); throw; }
        return {e->get_id()};
    }

    // The argument used to build over a node: itself when its argument view is current,
    // else its find, so a recorded rewrite's result becomes the new argument.
    expr* build_arg(node_id a) const {
        auto f = find(a);
        return get(view(a.index) == f ? a : f);
    }

    void replace_core(node_id from, node_id to, symbol const& rule, unsigned assertion) {
        from = find(from);
        to = find(to);
        if (from == to) return;
        if (get(from)->get_sort() != get(to)->get_sort())
            throw std::invalid_argument("rewrite arena replacement has a sort mismatch");
        SASSERT(!reaches(to, from));
        mutate([&] {
            ensure_version(from);
            ensure_version(to);
            invalidate_ancestors(from);
            count(&statistics::replacements);
            ++moves;
            record(proof_record::kind::replacement, from, to, rule, assertion);
            unsigned uses = st[from.index].query_count;
            if (uses) {
                adjust_query(to, uses, true);
                adjust_query(from, uses, false);
            }
            if (unsigned slots = st[from.index].root_slots) {
                save_field(to.index, field::root_slots);
                st[to.index].root_slots += slots;
            }
            // Relabel from's class, then splice it into to's circular member list.
            unsigned member = from.index;
            do {
                count(&statistics::class_updates);
                save_field(member, field::rep);
                st[member].rep = to.index;
                member = st[member].class_next;
            } while (member != from.index);
            save(splice_undo{from.index, to.index});
            std::swap(st[from.index].class_next, st[to.index].class_next);
            save_field(from.index, field::root);
            st[from.index].root = to;
        });
    }

    // Recount roots and reachable argument views without reading cached counts.
    bool check_query_state() const {
        std::unordered_map<unsigned, unsigned> counts, root_counts;
        vector<node_id> todo;
        auto visit = [&](node_id id) {
            if (!contains(id)) return false;
            id = view(id.index);
            if (!counts[id.index]++) todo.push_back(id);
            return true;
        };
        for (auto id : roots)
            if (id != node_id{}) {
                if (!visit(id)) return false;
                ++root_counts[view(id.index).index];
            }
        while (!todo.empty()) {
            auto id = todo.back();
            todo.pop_back();
            for (unsigned i = 0; i < arity(id); ++i)
                if (!visit({child(get(id), i)->get_id()})) return false;
        }
        for (unsigned i = 0; i < reachable.size(); ++i) {
            auto id = reachable[i];
            if (!contains(id) || !counts.count(id.index) || st[id.index].query_index != i) return false;
        }
        for (unsigned k = 0; k < t.size(); ++k) {
            node_id self = t.inserted(k);
            auto const& n = st[self.index];
            unsigned expected = counts.count(self.index) ? counts[self.index] : 0;
            if (expected != n.query_count) return false;
            bool is_moved = moved(self);
            if (expected) {
                if (is_moved || n.query_index >= reachable.size() || reachable[n.query_index] != self) return false;
            }
            else if (n.query_index != none) return false;
            if (is_moved) continue;
            unsigned slots = root_counts.count(self.index) ? root_counts[self.index] : 0;
            if (slots != n.root_slots) return false;
            if (n.proof_index >= proof_journal.size() || proof_journal[n.proof_index].node != self) return false;
            if (n.dirty) continue;
            auto const& version = proof_journal[n.proof_index];
            if (version.tag == proof_record::kind::replacement || version.child_count != arity(self)) return false;
            for (unsigned i = 0; i < version.child_count; ++i) {
                auto const& c = st[view_child(self, i).index];
                if (c.dirty || proof_children[version.child_begin + i] != c.proof_index) return false;
            }
        }
        return true;
    }

    bool check_invariant() const {
        if (!t.check_structure()) return false;
        if (proof_terms.size() != proof_journal.size()) return false;
        for (auto id : roots) if (id != node_id{} && !contains(id)) return false;
        unsigned previous_scope = 0;
        for (auto const& s : scopes) {
            if (s.limit < previous_scope || s.limit > journal.size()) return false;
            previous_scope = s.limit;
        }
        unsigned members = 0;
        for (unsigned k = 0; k < t.size(); ++k) {
            node_id self = t.inserted(k);
            auto const& n = st[self.index];
            if (!contains({n.rep}) || st[n.rep].rep != n.rep || moved({n.rep})) return false;
            if (moved(self) && (!contains(n.root) || st[n.root.index].rep != n.rep)) return false;
            if (n.recorded && (!n.root.valid() || !contains(n.root))) return false;
            if (n.origin >= proof_journal.size() || proof_journal[n.origin].tag != proof_record::kind::definition ||
                proof_journal[n.origin].node != self || proof_terms.get(n.origin) != get(self))
                return false;
            if (n.proof_index >= proof_journal.size() || proof_journal[n.proof_index].node != self) return false;
            if (n.rep == self.index) {
                unsigned member = self.index, steps = 0;
                do {
                    if (!contains({member}) || st[member].rep != self.index || ++steps > t.size()) return false;
                    member = st[member].class_next;
                } while (member != self.index);
                members += steps;
            }
        }
        if (members != t.size()) return false;
        for (unsigned i = 0; i < proof_journal.size(); ++i) {
            auto const& r = proof_journal[i];
            if (!contains(r.node) || r.child_begin + r.child_count > proof_children.size()) return false;
            for (unsigned j = 0; j < r.child_count; ++j)
                if (proof_children[r.child_begin + j] >= i) return false;
            switch (r.tag) {
            case proof_record::kind::definition:
                if (r.previous != proof_record::no_premise) return false;
                break;
            case proof_record::kind::replacement:
                if (!contains(r.target) || r.target_version >= i || proof_journal[r.target_version].node != r.target)
                    return false;
                [[fallthrough]];
            case proof_record::kind::congruence:
                if (r.previous >= i || proof_journal[r.previous].node != r.node) return false;
                break;
            }
        }
        // Unreplaced nodes do not reach themselves through argument views.
        if (t.size() <= 4096)
            for (unsigned k = 0; k < t.size(); ++k) {
                node_id self = t.inserted(k);
                if (replaced(self)) continue;
                for (unsigned i = 0; i < arity(self); ++i)
                    if (reaches(view_child(self, i), self)) return false;
            }
        return check_query_state();
    }
};

rewrite_arena::rewrite_arena(ast_manager& m): m_imp(alloc(imp, m)) {}
rewrite_arena::~rewrite_arena() = default;

ast_manager& rewrite_arena::manager() const { return m_imp->m; }

void rewrite_arena::attach(rewrite_arena_bridge* bridge) { m_imp->bridges.push_back(bridge); }

void rewrite_arena::detach(rewrite_arena_bridge* bridge) {
    auto& bs = m_imp->bridges;
    for (unsigned i = 0; i < bs.size(); ++i) {
        if (bs[i] != bridge) continue;
        bs[i] = bs.back();
        bs.pop_back();
        return;
    }
}
arena_table const& rewrite_arena::table() const { return m_imp->t; }

void rewrite_arena::push() { m_imp->scopes.push_back({m_imp->journal.size(), m_imp->fresh()}); }

void rewrite_arena::pop(unsigned count) {
    if (count > num_scopes()) throw std::invalid_argument("rewrite arena scope underflow");
    if (count == 0) return;
    unsigned level = num_scopes() - count;
    m_imp->restore(m_imp->scopes[level].limit);
    m_imp->scopes.shrink(level);
}

unsigned rewrite_arena::num_scopes() const { return m_imp->scopes.size(); }
rewrite_arena::checkpoint rewrite_arena::mark() const { return m_imp->mark(); }

bool rewrite_arena::is_valid(checkpoint const& c) const {
    try {
        m_imp->validate(c);
        return !m_imp->journal_suspended;
    }
    catch (std::invalid_argument const&) {
        return false;
    }
}

void rewrite_arena::rollback(checkpoint const& c) {
    m_imp->validate(c);
    m_imp->restore(c.m_position);
}

void rewrite_arena::forget_undo() {
    if (num_scopes() != 0) throw std::logic_error("rewrite arena undo cannot be dropped inside a scope");
    if (m_imp->journal.empty()) return;
    m_imp->base_serial = m_imp->fresh();
    m_imp->journal.reset();
}

void rewrite_arena::suspend_undo(bool suspend) {
    if (suspend == m_imp->journal_suspended) return;
    if (num_scopes() != 0) throw std::logic_error("rewrite arena undo cannot be suspended inside a scope");
    forget_undo();
    m_imp->journal_suspended = suspend;
    if (!suspend) m_imp->base_serial = m_imp->fresh();
}

rewrite_arena::node_id rewrite_arena::import_expr(expr* e) {
    if (!e) throw std::invalid_argument("invalid arena import");
    return m_imp->import(e);
}

expr* rewrite_arena::get_expr(node_id id) const { m_imp->check(id); return m_imp->get(id); }

expr_ref rewrite_arena::export_version(node_id id) const {
    return expr_ref(m_imp->version_term(proof_version(id), true), manager());
}

expr_ref rewrite_arena::export_term(node_id id) const {
    return expr_ref(m_imp->version_term(proof_version(find(id)), true), manager());
}

static void check_app(func_decl* decl, unsigned count, rewrite_arena::node_id const* args) {
    if (!decl || (count && !args) ||
        (decl->is_associative() ? count == 0 : count != decl->get_arity()))
        throw std::invalid_argument("invalid rewrite arena application");
}

rewrite_arena::node_id rewrite_arena::mk_app(func_decl* decl, unsigned count, node_id const* args) {
    check_app(decl, count, args);
    ptr_buffer<expr, 4> es;
    for (unsigned i = 0; i < count; ++i) {
        m_imp->check(args[i]);
        if (m_imp->get(args[i])->get_sort() != decl->get_domain(decl->is_associative() ? 0 : i))
            throw std::invalid_argument("rewrite arena argument sort mismatch");
        es.push_back(m_imp->build_arg(args[i]));
    }
    expr_ref e(manager().mk_app(decl, count, es.data()), manager());
    return m_imp->import(e, false);
}

rewrite_arena::node_id rewrite_arena::mk_var(unsigned index, sort* s) {
    if (!s) throw std::invalid_argument("invalid rewrite arena variable sort");
    expr_ref e(manager().mk_var(index, s), manager());
    return m_imp->import(e, false);
}

rewrite_arena::node_id rewrite_arena::mk_quantifier(quantifier* q, node_id body) {
    if (!q) throw std::invalid_argument("invalid rewrite arena quantifier");
    auto mark = this->mark();
    try {
        sbuffer<node_id, 3> args;
        args.push_back(body);
        for (unsigned i = 0; i < q->get_num_patterns(); ++i) args.push_back(import_expr(q->get_pattern(i)));
        for (unsigned i = 0; i < q->get_num_no_patterns(); ++i) args.push_back(import_expr(q->get_no_pattern(i)));
        return mk_quantifier(q, args.size(), args.data());
    }
    catch (...) { rollback(mark); throw; }
}

rewrite_arena::node_id rewrite_arena::mk_quantifier(quantifier* q, unsigned count, node_id const* args) {
    if (!q || !args || count != 1 + q->get_num_patterns() + q->get_num_no_patterns())
        throw std::invalid_argument("invalid rewrite arena quantifier arguments");
    ptr_buffer<expr, 4> es;
    for (unsigned i = 0; i < count; ++i) {
        m_imp->check(args[i]);
        es.push_back(m_imp->build_arg(args[i]));
    }
    if (es[0]->get_sort() != q->get_expr()->get_sort())
        throw std::invalid_argument("rewrite arena argument sort mismatch");
    unsigned np = q->get_num_patterns();
    expr_ref e(manager().update_quantifier(q, np, es.data() + 1, q->get_num_no_patterns(), es.data() + 1 + np, es[0]),
               manager());
    return m_imp->import(e, false);
}

rewrite_arena::node_id rewrite_arena::rebuild_quantifier(node_id source, unsigned count, node_id const* args,
        unsigned patterns, unsigned declarations, unsigned const* indices) {
    auto* q = get_quantifier_template(source);
    unsigned source_decls = q->get_num_decls();
    if (!count || !args || patterns >= count || declarations == 0 ||
        (declarations != ~0u && (!indices || declarations > source_decls)))
        throw std::invalid_argument("invalid arena binder metadata");
    if (declarations != ~0u)
        for (unsigned i = 0; i < declarations; ++i)
            if (indices[i] >= source_decls || (i && indices[i] <= indices[i - 1]) ||
                (is_lambda(q) && (declarations != source_decls || indices[i] != i)))
                throw std::invalid_argument("invalid arena binder declaration");
    ptr_buffer<expr, 4> es;
    for (unsigned i = 0; i < count; ++i) {
        m_imp->check(args[i]);
        es.push_back(m_imp->build_arg(args[i]));
    }
    if (es[0]->get_sort() != q->get_expr()->get_sort())
        throw std::invalid_argument("rewrite arena argument sort mismatch");
    ptr_buffer<sort, 3> sorts;
    sbuffer<symbol, 3> names;
    unsigned n = declarations == ~0u ? source_decls : declarations;
    for (unsigned i = 0; i < n; ++i) {
        unsigned j = declarations == ~0u ? i : indices[i];
        sorts.push_back(q->get_decl_sort(j));
        names.push_back(q->get_decl_name(j));
    }
    auto& m = manager();
    unsigned no_patterns = count - patterns - 1;
    expr_ref e(m.mk_quantifier(q->get_kind(), n, sorts.data(), names.data(), es[0], q->get_weight(),
                               q->get_qid(), q->get_skid(), patterns, es.data() + 1, no_patterns,
                               es.data() + 1 + patterns), m);
    return m_imp->import(e, false);
}

unsigned rewrite_arena::num_decls(node_id id) const { return get_quantifier_template(id)->get_num_decls(); }
unsigned rewrite_arena::decl_index(node_id id, unsigned i) const {
    if (i >= num_decls(id)) throw std::invalid_argument("invalid arena binder declaration");
    return i;
}
unsigned rewrite_arena::num_patterns(node_id id) const { return get_quantifier_template(id)->get_num_patterns(); }
bool rewrite_arena::same_binder(node_id x, node_id y) const {
    auto* a = get_quantifier_template(x);
    auto* b = get_quantifier_template(y);
    if (a->get_kind() != b->get_kind() || a->get_weight() != b->get_weight() || a->get_qid() != b->get_qid() ||
        a->get_skid() != b->get_skid() || a->get_num_decls() != b->get_num_decls() ||
        a->get_num_patterns() != b->get_num_patterns() || num_args(x) != num_args(y))
        return false;
    for (unsigned i = 0; i < a->get_num_decls(); ++i)
        if (a->get_decl_sort(i) != b->get_decl_sort(i) || a->get_decl_name(i) != b->get_decl_name(i)) return false;
    return true;
}

rewrite_arena::node_id rewrite_arena::find_app(func_decl* decl, unsigned count, node_id const* args) const {
    check_app(decl, count, args);
    ptr_buffer<expr, 4> es;
    for (unsigned i = 0; i < count; ++i) {
        m_imp->check(args[i]);
        if (m_imp->get(args[i])->get_sort() != decl->get_domain(decl->is_associative() ? 0 : i))
            throw std::invalid_argument("rewrite arena argument sort mismatch");
        es.push_back(m_imp->get(args[i]));
    }
    if (count) {
        // A live parent of the first argument's class whose argument views are the requested
        // classes: congruent to decl(args), even if it was built over since-replaced arguments.
        node_id hit;
        auto first = m_imp->view(args[0].index);
        m_imp->for_each_parent(first, [&](arena_table::use const& u) {
            if (hit.valid() || u.arg != 0) return;
            expr* e = m_imp->get({u.parent});
            if (!is_app(e) || to_app(e)->get_decl() != decl || to_app(e)->get_num_args() != count) return;
            for (unsigned i = 1; i < count; ++i)
                if (m_imp->view_child({u.parent}, i) != m_imp->view(args[i].index)) return;
            hit = {u.parent};
        });
        return hit;
    }
    m_imp->count(&statistics::lookup_allocations);
    expr_ref e(manager().mk_app(decl, count, es.data()), manager());
    return m_imp->t.contains(e.get()) ? node_id{e->get_id()} : node_id{};
}

rewrite_arena::node_id rewrite_arena::find_var(unsigned index, sort* s) const {
    if (!s) throw std::invalid_argument("invalid rewrite arena variable sort");
    m_imp->count(&statistics::lookup_allocations);
    expr_ref e(manager().mk_var(index, s), manager());
    return m_imp->t.contains(e.get()) ? node_id{e->get_id()} : node_id{};
}

rewrite_arena::node_id rewrite_arena::find_quantifier(quantifier* q, node_id body) const {
    if (!q) throw std::invalid_argument("invalid rewrite arena quantifier");
    m_imp->check(body);
    m_imp->count(&statistics::lookup_allocations);
    expr_ref e(manager().update_quantifier(q, m_imp->get(body)), manager());
    return m_imp->t.contains(e.get()) ? node_id{e->get_id()} : node_id{};
}

bool rewrite_arena::contains(node_id id) const { return m_imp->contains(id); }
rewrite_arena::node_id rewrite_arena::find(node_id id) const { return m_imp->find(id); }
bool rewrite_arena::is_replaced(node_id id) const { return find(id) != id; }
bool rewrite_arena::is_settled(node_id id) const {
    if (m_imp->moves) return false;
    m_imp->check(id);
    auto const& s = m_imp->st[id.index];
    return s.root.valid() && s.root == id;
}
rewrite_arena::node_id rewrite_arena::query_anchor(node_id id) const {
    m_imp->check(id);
    return m_imp->view(id.index);
}

ast_kind rewrite_arena::get_kind(node_id id) const { return m_imp->get(find(id))->get_kind(); }
sort* rewrite_arena::get_sort(node_id id) const { return m_imp->get(find(id))->get_sort(); }
func_decl* rewrite_arena::get_decl(node_id id) const {
    expr* e = m_imp->get(find(id));
    if (!is_app(e)) throw std::invalid_argument("rewrite arena node is not an application");
    return to_app(e)->get_decl();
}
func_decl* rewrite_arena::app_decl(node_id id) const {
    expr* e = m_imp->get(find(id));
    return is_app(e) ? to_app(e)->get_decl() : nullptr;
}
unsigned rewrite_arena::get_var_index(node_id id) const {
    expr* e = m_imp->get(find(id));
    if (!is_var(e)) throw std::invalid_argument("rewrite arena node is not a variable");
    return to_var(e)->get_idx();
}
quantifier* rewrite_arena::get_quantifier_template(node_id id) const {
    expr* e = m_imp->get(find(id));
    if (!is_quantifier(e)) throw std::invalid_argument("rewrite arena node is not a quantifier");
    return to_quantifier(e);
}
unsigned rewrite_arena::num_args(node_id id) const { return m_imp->arity(find(id)); }
unsigned rewrite_arena::depth(node_id id) const { return m_imp->st[find(id).index].depth; }
bool rewrite_arena::is_ground(node_id id) const { return m_imp->st[find(id).index].ground; }
bool rewrite_arena::has_binders(node_id id) const { return m_imp->st[find(id).index].binders; }
bool rewrite_arena::has_vars() const { return m_imp->ever_var; }

rewrite_arena::node_id rewrite_arena::arg(node_id id, unsigned index) const {
    id = find(id);
    if (index >= m_imp->arity(id)) throw std::out_of_range("rewrite arena argument index");
    return m_imp->view_child(id, index);
}

vector<rewrite_arena::node_id> rewrite_arena::parents(node_id id) const {
    vector<node_id> result;
    m_imp->for_each_parent(find(id), [&](arena_table::use const& u) { result.push_back({u.parent}); });
    return result;
}

bool rewrite_arena::has_ge_parents(node_id id, unsigned k) const {
    if (k == 0) return true;
    auto rep = find(id);
    unsigned member, cell;
    for (m_imp->first_live(rep.index, member, cell); cell != arena_table::null_cell;
         m_imp->next_live(rep.index, member, cell))
        if (--k == 0) return true;
    return false;
}

rewrite_arena::use rewrite_arena::use_iterator::operator*() const {
    auto const& u = m_arena->m_imp->t.cell(m_cell);
    return {{u.parent}, u.arg};
}

rewrite_arena::use_iterator& rewrite_arena::use_iterator::operator++() {
    m_arena->m_imp->next_live(m_start, m_member, m_cell);
    return *this;
}

rewrite_arena::use_range rewrite_arena::uses(node_id id) const {
    auto rep = find(id);
    unsigned member, cell;
    m_imp->first_live(rep.index, member, cell);
    return {use_iterator(this, rep.index, member, cell),
            use_iterator(this, rep.index, rep.index, arena_table::null_cell)};
}

unsigned rewrite_arena::add_root(node_id id) {
    find(id);
    unsigned index = m_imp->roots.size();
    m_imp->mutate([&] {
        m_imp->save(imp::root_undo{index, index, {}});
        m_imp->roots.push_back(id);
        auto rep = m_imp->view(id.index);
        m_imp->save_field(rep.index, imp::field::root_slots);
        ++m_imp->st[rep.index].root_slots;
        m_imp->adjust_query(rep, 1, true);
        m_imp->admit({imp::admission_event::kind::root, id, {}, index});
    });
    return index;
}

void rewrite_arena::remove_root(unsigned index) {
    if (index >= num_root_slots()) throw std::invalid_argument("invalid rewrite arena root slot");
    auto old = m_imp->roots[index];
    if (old == node_id{}) return;
    m_imp->mutate([&] {
        m_imp->save(imp::root_undo{num_root_slots(), index, old});
        m_imp->roots[index] = {};
        auto rep = m_imp->view(old.index);
        m_imp->save_field(rep.index, imp::field::root_slots);
        SASSERT(m_imp->st[rep.index].root_slots > 0);
        --m_imp->st[rep.index].root_slots;
        m_imp->adjust_query(rep, 1, false);
        m_imp->admit({imp::admission_event::kind::remove, old, {}, index});
    });
}

unsigned rewrite_arena::num_root_slots() const { return m_imp->roots.size(); }
rewrite_arena::node_id rewrite_arena::root_origin(unsigned index) const {
    if (index >= num_root_slots()) throw std::invalid_argument("invalid rewrite arena root slot");
    return m_imp->roots[index];
}
rewrite_arena::node_id rewrite_arena::root(unsigned index) const {
    auto id = root_origin(index);
    return id == node_id{} ? id : find(id);
}
unsigned rewrite_arena::query_uses(node_id id) const { return m_imp->st[find(id).index].query_count; }
bool rewrite_arena::is_root(node_id id) const { return m_imp->st[find(id).index].root_slots != 0; }
vector<rewrite_arena::node_id> const& rewrite_arena::query_nodes() const { return m_imp->reachable; }

void rewrite_arena::query_changes(checkpoint const& since, vector<node_id>& changes) const {
    m_imp->validate(since);
    changes.reset();
    for (unsigned i = since.m_position; i < m_imp->journal.size(); ++i) {
        m_imp->check_cancel();
        auto const& entry = m_imp->journal[i];
        if (entry.tag == imp::update_record::tag_t::query)
            changes.push_back({entry.query_value.node_index});
    }
}

void rewrite_arena::query_transitions(checkpoint const& since, vector<node_id>& born, vector<node_id>& died) const {
    m_imp->validate(since);
    born.reset();
    died.reset();
    std::unordered_set<unsigned> seen;
    for (unsigned i = since.m_position; i < m_imp->journal.size(); ++i) {
        auto const& entry = m_imp->journal[i];
        if (entry.tag != imp::update_record::tag_t::query) continue;
        auto const& u = entry.query_value;
        if (!seen.insert(u.node_index).second) continue;
        bool now = m_imp->st[u.node_index].query_count != 0;
        if (!u.count && now) born.push_back({u.node_index});
        else if (u.count && !now) died.push_back({u.node_index});
    }
}

void rewrite_arena::eliminate(node_id from, node_id to) {
    if (manager().proofs_enabled() || m_imp->admission_enabled)
        throw std::invalid_argument("arena elimination does not produce equality proofs");
    m_imp->replace_core(from, to, symbol("arena.elim-unconstrained"), proof_record::no_premise);
}

void rewrite_arena::replace(node_id from, node_id to, symbol const& rule) {
    m_imp->replace_core(from, to, rule, proof_record::no_premise);
}

void rewrite_arena::replace_asserted(node_id from, node_id to, unsigned assertion) {
    if (assertion == proof_record::no_premise) throw std::invalid_argument("invalid arena assertion justification");
    m_imp->replace_core(from, to, symbol::null, assertion);
}

bool rewrite_arena::is_processed(node_id id) const {
    m_imp->check(id);
    return m_imp->st[id.index].root.valid();
}

bool rewrite_arena::find_rewrite(node_id id, rewrite_record& r) const {
    if (!is_processed(id)) return false;
    auto const& s = m_imp->st[id.index];
    r = {s.root, s.rewrite_proof};
    return true;
}

bool rewrite_arena::record_rewrite(node_id id, rewrite_record const& r) {
    if (!m_imp->contains(id) || !m_imp->contains(r.result)) throw std::invalid_argument("invalid rewrite arena node");
    if (is_processed(id) || m_imp->replaced(r.result)) return false;
    if (r.result == id) {
        m_imp->save_field(id.index, imp::field::root);
        m_imp->save_field(id.index, imp::field::rewrite_proof);
        m_imp->st[id.index].root = id;
        m_imp->st[id.index].rewrite_proof = r.proof;
        return true;
    }
    if (get_sort(id) != get_sort(r.result)) return false;
    SASSERT(!m_imp->reaches(r.result, id));
    m_imp->save_field(id.index, imp::field::root);
    m_imp->save_field(id.index, imp::field::rewrite_proof);
    m_imp->st[id.index].root = r.result;
    m_imp->st[id.index].rewrite_proof = r.proof;
    m_imp->st[id.index].recorded = true;
    return true;
}

size_t rewrite_arena::num_nodes() const { return m_imp->t.size(); }
bool rewrite_arena::reaches(node_id from, node_id to) const { return m_imp->reaches(from, to); }
size_t rewrite_arena::num_undo_records() const { return m_imp->journal.size(); }
unsigned rewrite_arena::num_proof_records() const { return m_imp->proof_journal.size(); }
size_t rewrite_arena::num_undo_bytes() const { return m_imp->journal.size() * sizeof(imp::update_record); }
size_t rewrite_arena::num_history_bytes() const {
    return m_imp->proof_journal.size() * sizeof(proof_record) +
        m_imp->proof_children.size() * sizeof(unsigned) + m_imp->proof_terms.size() * sizeof(expr*);
}
void rewrite_arena::set_statistics(statistics* stats) { m_imp->stats = stats; }
void rewrite_arena::count(uint64_t statistics::* field) const { m_imp->count(field); }
size_t rewrite_arena::exchange_node_limit(size_t limit) { return std::exchange(m_imp->node_limit, limit); }
void rewrite_arena::set_memory_limit(size_t bytes) { m_imp->memory_limit = bytes; }

rewrite_arena::proof_record rewrite_arena::get_proof_record(unsigned index) const {
    if (index >= num_proof_records()) throw std::out_of_range("rewrite arena proof record index");
    auto result = m_imp->proof_journal[index];
    result.after = m_imp->version_term(index);
    result.before = result.tag == proof_record::kind::definition ? result.after : m_imp->version_term(result.previous);
    return result;
}

rewrite_arena::proof_record rewrite_arena::proof_metadata(unsigned index) const {
    if (index >= num_proof_records()) throw std::out_of_range("rewrite arena proof record index");
    return m_imp->proof_journal[index];
}

func_decl* rewrite_arena::proof_decl(unsigned index) const {
    auto r = proof_metadata(index);
    while (r.tag == proof_record::kind::replacement) r = proof_metadata(r.target_version);
    expr* e = m_imp->get(r.node);
    return is_app(e) ? to_app(e)->get_decl() : nullptr;
}

unsigned rewrite_arena::proof_child(unsigned record, unsigned index) const {
    if (record >= num_proof_records()) throw std::out_of_range("rewrite arena proof record index");
    auto const& r = m_imp->proof_journal[record];
    if (index >= r.child_count) throw std::out_of_range("rewrite arena proof child index");
    return m_imp->proof_children[r.child_begin + index];
}

unsigned rewrite_arena::proof_version(node_id id) const {
    if (!contains(id)) throw std::invalid_argument("invalid rewrite arena proof node");
    m_imp->mutate([&] { m_imp->ensure_version(id); });
    return m_imp->st[id.index].proof_index;
}

unsigned rewrite_arena::proof_origin(node_id id) const {
    if (!contains(id)) throw std::invalid_argument("invalid rewrite arena proof node");
    return m_imp->st[id.index].origin;
}

proof_ref rewrite_arena::extract_proof(node_id id) const { return rewrite_arena_proof_extractor(*this).extract(id); }
svector<symbol> rewrite_arena::explain(node_id id) const { return rewrite_arena_proof_extractor(*this).justifications(id); }
bool rewrite_arena::check_invariant() const { return m_imp->check_invariant(); }
bool rewrite_arena::check_query_state() const { return m_imp->check_query_state(); }

void rewrite_arena::enable_admission_log() {
    if (num_nodes() || num_root_slots()) throw std::invalid_argument("enable admission logging before construction");
    m_imp->admission_enabled = true;
}

void rewrite_arena::write_admission_log(std::ostream& out) const {
    if (!m_imp->admission_enabled) throw std::invalid_argument("arena admission logging is disabled");
    bv_util bv(manager());
    auto quote = [&](std::string const& text) {
        out << '"';
        for (unsigned char c : text) {
            if (c == '"' || c == '\\') out << '\\' << c;
            else if (c < 32) {
                char const* hex = "0123456789abcdef";
                out << "\\u00" << hex[c >> 4] << hex[c & 15];
            }
            else out << c;
        }
        out << '"';
    };
    auto birth = [&](node_id n) { return m_imp->admission_births.at(n.index); };
    out << "{\"format\":\"z3-arena-admission-v1\",\"events\":[";
    bool first = true;
    for (auto const& event : m_imp->admission) {
        if (!first) out << ',';
        first = false;
        auto n = event.node;
        switch (event.tag) {
        case imp::admission_event::kind::definition: {
            expr* e = m_imp->get(n);
            if (!is_app(e)) throw std::invalid_argument("admission exporter requires ground Bool/BV applications");
            auto* decl = to_app(e)->get_decl();
            auto* s = e->get_sort();
            out << "{\"kind\":\"define\",\"id\":" << birth(n) << ",\"sort\":";
            if (manager().is_bool(s)) out << "\"Bool\"";
            else if (bv.is_bv_sort(s)) out << bv.get_bv_size(s);
            else throw std::invalid_argument("unsupported admission sort");
            out << ",\"op\":";
            unsigned n_args = to_app(e)->get_num_args();
            if (decl->get_family_id() == null_family_id && !n_args) {
                out << "\"symbol\",\"name\":";
                quote(decl->get_name().str());
            }
            else if (is_decl_of(decl, bv.get_family_id(), OP_BV_NUM))
                out << "\"value\",\"value\":" << bv.norm(decl->get_parameter(0).get_rational(), bv.get_bv_size(s));
            else {
                if (decl->get_num_parameters()) throw std::invalid_argument("unsupported admission operator parameters");
                quote(decl->get_name().str());
            }
            out << ",\"args\":[";
            for (unsigned i = 0; i < n_args; ++i) {
                if (i) out << ',';
                out << birth(m_imp->admission_args[event.args + i]);
            }
            out << "]}";
            break;
        }
        case imp::admission_event::kind::replacement:
            if (event.assertion != proof_record::no_premise)
                throw std::invalid_argument("asserted replacements require reconstruction evidence");
            out << "{\"kind\":\"replace\",\"from\":" << birth(n) << ",\"to\":" << birth(event.target) << '}';
            break;
        case imp::admission_event::kind::root:
            out << "{\"kind\":\"root\",\"slot\":" << event.slot << ",\"node\":" << birth(n) << '}';
            break;
        case imp::admission_event::kind::remove:
            out << "{\"kind\":\"remove\",\"slot\":" << event.slot << '}';
            break;
        }
    }
    out << "],\"outputs\":[";
    first = true;
    for (unsigned i = 0; i < num_root_slots(); ++i) {
        auto n = root(i);
        if (n == node_id{}) continue;
        if (!first) out << ',';
        first = false;
        out << birth(n);
    }
    out << "]}\n";
}


void rewrite_arena_bridge::discard_removed() const {
    while (!m_originals.empty() && !m_arena.contains({m_originals.back()->get_id()})) {
        m_position[m_originals.back()->get_id()] = UINT_MAX;
        m_originals.pop_back();
    }
}

rewrite_arena::node_id rewrite_arena_bridge::import_original(expr* e, bool trusted) {
    if (!e || (!trusted && !m_arena.manager().contains(e))) throw std::invalid_argument("invalid rewrite arena import");
    discard_removed();
    auto id = m_arena.import_expr(e);
    if (position(e->get_id()) != UINT_MAX) return id;
    // Remember the subterms not yet imported through this bridge, children first.
    struct frame { expr* e; unsigned next; };
    sbuffer<frame, 32> todo;
    todo.push_back({e, 0});
    while (!todo.empty()) {
        auto& f = todo.back();
        if (f.next < num_children(f.e)) {
            expr* c = child(f.e, f.next++);
            if (position(c->get_id()) == UINT_MAX) todo.push_back({c, 0});
            continue;
        }
        expr* current = f.e;
        todo.pop_back();
        unsigned i = current->get_id();
        if (position(i) != UINT_MAX) continue;
        m_position.reserve(i + 1, UINT_MAX);
        m_position[i] = m_originals.size();
        m_originals.push_back(current);
    }
    return id;
}

rewrite_arena::node_id rewrite_arena_bridge::import_expr(expr* e, bool trusted) {
    return m_arena.find(import_original(e, trusted));
}

}
