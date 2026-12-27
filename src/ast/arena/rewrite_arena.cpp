/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    rewrite_arena.cpp

Abstract:

    Undoable, kind-tagged paged storage for transient rewrite terms.

    Admission logging is an opt-in, rollback-aware transcript, not a gate on
    native rewrites. It records definitions, replacements, and root-slot changes
    for independent replay by scripts\arena_admission.py. The exporter is limited
    to ground Bool/BV and does not support assertion-dependent replacements.

    The query is the DAG reachable from registered roots, not all allocated rows.
    A node's query count is the number of root slots resolving to it plus the
    number of incoming argument slots from reachable parents. Root changes and
    replacements call adjust_query to update these counts and the reachable
    list. A parent's outgoing slots contribute only once, so updates propagate
    to its children only when its count crosses zero. Rollback restores both
    the counts and the list.

--*/
#include "ast/arena/rewrite_arena.h"
#include "ast/arena/rewrite_arena_bridge.h"
#include "ast/arena/rewrite_arena_proof.h"
#include "ast/bv_decl_plugin.h"
#include "ast/rewriter/rewriter_types.h"
#include "util/uint_set.h"
#include "util/buffer.h"
#include "util/map.h"
#include <algorithm>
#include <array>
#include <limits>
#include <utility>
#include <stdexcept>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>

namespace arena {

namespace {
    using rewrite_ext = rewrite_row_ext;
    static_assert(rewrite_arena::proof_record::no_premise == ~0u);
}

struct rewrite_arena::imp : arena_table<rewrite_ext> {
    using table = arena_table<rewrite_ext>;
    using visited_set = std::array<uint_set, kind_count>;

    struct node_undo {
        unsigned index;
        node_id root;
        unsigned proof_index;
        unsigned rewrite_proof;
        unsigned root_slots;
        bool dirty;
        bool recorded;
    };
    // Also undoes the new row's definition proof record, which starts at `proof`.
    struct allocation_undo { node_kind kind; unsigned size; unsigned pins; unsigned proof; };
    struct proof_undo { unsigned size; unsigned pins; unsigned children; };
    struct root_undo { unsigned size; unsigned index; node_id old; };
    struct query_undo { unsigned node_index; unsigned count; unsigned index; unsigned size; };
    struct admission_undo { unsigned size; unsigned args; };
    struct edge_undo { use_id use; node_id old; };
    struct update_record {
        enum class tag_t { node, allocation, proof, root, query, admission, edge };
        uint64_t serial;
        tag_t tag;
        union {
            node_undo node_value;
            allocation_undo allocation_value;
            proof_undo proof_value;
            root_undo root_value;
            query_undo query_value;
            admission_undo admission_value;
            edge_undo edge_value;
        };
        update_record(uint64_t serial, node_undo const& u):
            serial(serial), tag(tag_t::node), node_value(u) {}
        update_record(uint64_t serial, allocation_undo const& u):
            serial(serial), tag(tag_t::allocation), allocation_value(u) {}
        update_record(uint64_t serial, proof_undo const& u):
            serial(serial), tag(tag_t::proof), proof_value(u) {}
        update_record(uint64_t serial, root_undo const& u):
            serial(serial), tag(tag_t::root), root_value(u) {}
        update_record(uint64_t serial, query_undo const& u):
            serial(serial), tag(tag_t::query), query_value(u) {}
        update_record(uint64_t serial, admission_undo const& u):
            serial(serial), tag(tag_t::admission), admission_value(u) {}
        update_record(uint64_t serial, edge_undo const& u):
            serial(serial), tag(tag_t::edge), edge_value(u) {}
    };
    static_assert(std::is_trivially_copyable_v<update_record>);

    struct scope {
        unsigned limit;
        uint64_t id;
    };

    ast_ref_vector pins;
    expr_ref_vector proof_terms;
    paged_log<proof_record> proof_journal;
    paged_log<unsigned> proof_children;
    paged_log<update_record> journal;
    svector<scope> scopes;
    // Serial a checkpoint at journal position 0 carries; forget_undo advances it so that
    // checkpoints taken before the journal was dropped no longer validate.
    uint64_t base_serial = 0;
    ptr_vector<rewrite_arena_bridge> bridges;
    uint64_t next_token = 1;
    statistics* stats = nullptr;
    vector<node_id> roots;
    vector<node_id> reachable;
    struct admission_event {
        enum class kind { definition, replacement, root, remove } tag;
        node_id node, target;
        unsigned slot = 0;
        unsigned assertion = proof_record::no_premise;
        // Definitions: offset of their construction arguments in admission_args.
        unsigned args = 0;
    };
    bool admission_enabled = false;
    vector<admission_event> admission;
    vector<node_id> admission_args;
    std::unordered_map<unsigned, uint64_t> admission_births;
    uint64_t next_birth = 1;
    void admit(admission_event const& e) {
        if (!admission_enabled) return;
        save(admission_undo{admission.size(), admission_args.size()});
        admission.push_back(e);
    }
    void admit_definition(node_id id, unsigned count, node_id const* args) {
        if (!admission_enabled) return;
        admit({admission_event::kind::definition, id, {}, 0, proof_record::no_premise, admission_args.size()});
        for (unsigned i = 0; i < count; ++i) admission_args.push_back(args[i]);
    }

    void count(uint64_t statistics::* field) const { if (stats) ++(stats->*field); }

    void adjust_query(node_id id, unsigned amount, bool increase) {
        struct entry { node_id id; unsigned amount; };
        sbuffer<entry, 16> todo;
        todo.push_back({id, amount});
        while (!todo.empty()) {
            if (!pins.get_manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto [current, delta] = todo.back();
            todo.pop_back();
            count(&statistics::query_visits);
            auto& n = state(current.index);
            if (increase && n.query_count > std::numeric_limits<unsigned>::max() - delta)
                throw std::overflow_error("rewrite arena query use count exhausted");
            SASSERT(increase || n.query_count >= delta);
            save(query_undo{current.index, n.query_count, n.query_index, reachable.size()});
            unsigned before = n.query_count;
            if (increase) n.query_count += delta;
            else n.query_count -= delta;
            if (before && n.query_count) continue;
            if (increase) {
                unsigned index = reachable.size();
                reachable.push_back(current);
                if (stats) stats->peak_query_nodes = std::max<uint64_t>(stats->peak_query_nodes, reachable.size());
                n.query_index = index;
            }
            else {
                unsigned index = n.query_index;
                auto last = reachable.back();
                if (last != current) {
                    state(last.index).query_index = index;
                    reachable[index] = last;
                }
                reachable.pop_back();
                n.query_index = ~0u;
            }
            // Only a reachability transition changes the contribution of outgoing edges.
            for (unsigned i = 0; i < arity(current.index); ++i)
                todo.push_back({slot({current.index, i}).child, 1});
        }
    }

    size_t node_limit = SIZE_MAX;

    explicit imp(ast_manager& m): pins(m), proof_terms(m) {}

    rewrite_ext& state(unsigned index) { return extension(index); }
    rewrite_ext const& state(unsigned index) const { return extension(index); }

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
        journal.push_back(update_record(fresh(), value));
        if (stats) stats->peak_undo_bytes = std::max<uint64_t>(stats->peak_undo_bytes, journal.size() * sizeof(update_record));
    }
    void save_node(unsigned i) {
        auto const& n = state(i);
        save(node_undo{i, n.root, n.proof_index, n.rewrite_proof, n.root_slots, n.dirty, n.recorded});
    }

    void restore(unsigned position) {
        bool changed = journal.size() > position;
        while (journal.size() > position) {
            auto const& record = journal.back();
            switch (record.tag) {
            case update_record::tag_t::admission:
                admission.shrink(record.admission_value.size);
                admission_args.shrink(record.admission_value.args);
                break;
            case update_record::tag_t::edge:
                set_child(record.edge_value.use, record.edge_value.old);
                break;
            case update_record::tag_t::node: {
                auto const& u = record.node_value;
                auto& n = state(u.index);
                n.root = u.root;
                n.rewrite_proof = u.rewrite_proof;
                n.proof_index = u.proof_index;
                n.root_slots = u.root_slots;
                n.dirty = u.dirty;
                n.recorded = u.recorded;
                break;
            }
            case update_record::tag_t::allocation: {
                auto const& u = record.allocation_value;
                // proof_terms has one entry per proof record.
                if (proof_journal.size() > u.proof) {
                    proof_children.shrink(proof_journal[u.proof].child_begin);
                    proof_journal.shrink(u.proof);
                    proof_terms.shrink(u.proof);
                }
                if (admission_enabled) admission_births.erase(encode(u.kind, u.size));
                // Also unlinks the removed row's uses and drops its signature.
                shrink(u.kind, u.size);
                pins.shrink(u.pins);
                break;
            }
            case update_record::tag_t::proof:
                proof_journal.shrink(record.proof_value.size);
                proof_terms.shrink(record.proof_value.pins);
                proof_children.shrink(record.proof_value.children);
                break;
            case update_record::tag_t::root: {
                auto const& u = record.root_value;
                if (u.index < u.size) roots[u.index] = u.old;
                roots.shrink(u.size);
                break;
            }
            case update_record::tag_t::query: {
                auto const& u = record.query_value;
                node_id id{u.node_index};
                if (reachable.size() < u.size) {
                    if (u.index < reachable.size()) {
                        auto last = reachable[u.index];
                        state(last.index).query_index = reachable.size();
                        reachable.push_back(last);
                        reachable[u.index] = id;
                    }
                    else reachable.push_back(id);
                }
                else reachable.shrink(u.size);
                state(id.index).query_count = u.count;
                state(id.index).query_index = u.index;
                break;
            }
            }
            journal.pop_back();
        }
        if (changed) {
            for (auto* bridge : bridges)
                bridge->discard_removed();
        }
    }

    template<typename F> void mutate(F&& f) {
        unsigned begin = journal.size();
        try {
            f();
        }
        catch (...) {
            restore(begin);
            throw;
        }
    }

    node_id find(node_id id) const {
        if (!contains(id))
            throw std::invalid_argument("invalid rewrite arena node");
        while (replaced(id)) {
            count(&statistics::representative_hops);
            id = state(id.index).root;
        }
        return id;
    }

    bool replaced(node_id id) const {
        auto root = state(id.index).root;
        return root.valid() && root != id;
    }

    // Every row's edges are in its children's use lists, and edges move off a child only
    // when it is replaced (rollback removes rows with their edges). So no row has a
    // construction signature over an unreplaced child without uses, and looking up an
    // application over such a child, typically one just built, must miss.
    bool has_unused_child(unsigned count, node_id const* args) const {
        for (unsigned i = 0; i < count; ++i)
            if (contains(args[i]) && !replaced(args[i]) && !first_use(args[i].index).valid())
                return true;
        return false;
    }

    // Current uses of a representative: its table uses whose owner is not replaced.
    // A replaced owner's edges are still redirected, but it is no longer a parent.
    use_id live(use_id u) const {
        while (u.valid() && replaced(owner(u))) u = slot(u).next;
        return u;
    }
    use_id first_live_use(node_id rep) const { return live(first_use(rep.index)); }
    use_id next_live_use(use_id u) const { return live(slot(u).next); }

    void retarget(use_id u, node_id to) {
        count(&statistics::edge_patches);
        save(edge_undo{u, slot(u).child});
        set_child(u, to);
    }

    bool reaches(node_id from, node_id to) const {
        vector<node_id> todo{from};
        visited_set seen;
        while (!todo.empty()) {
            node_id id = find(todo.back());
            todo.pop_back();
            if (id == to)
                return true;
            auto& visited = seen[static_cast<unsigned>(id.kind())];
            if (visited.contains(row(id.index)))
                continue;
            visited.insert(row(id.index));
            for (unsigned i = 0; i < arity(id.index); ++i)
                todo.push_back(slot({id.index, i}).child);
        }
        return false;
    }

    expr_ref binder_term(node_id id, expr* const* args) {
        auto const& row = quantifier_at(id.index);
        auto* q = row.q;
        auto& m = pins.get_manager();
        unsigned no_patterns = row.args.size() - row.patterns - 1;
        if (row.declarations.empty())
            return expr_ref(m.update_quantifier(q, row.patterns, args + 1, no_patterns,
                                               args + 1 + row.patterns, args[0]), m);
        ptr_buffer<sort, 3> sorts;
        sbuffer<symbol, 3> names;
        for (auto index : row.declarations) {
            sorts.push_back(q->get_decl_sort(index));
            names.push_back(q->get_decl_name(index));
        }
        return expr_ref(m.mk_quantifier(q->get_kind(), sorts.size(), sorts.data(), names.data(), args[0],
            q->get_weight(), q->get_qid(), q->get_skid(), row.patterns, args + 1,
            no_patterns, args + 1 + row.patterns), m);
    }

    expr* version_term(unsigned version, bool exporting = false) {
        if (!pins.get_manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        if (exporting) count(&statistics::export_visits);
        if (proof_terms.get(version)) return proof_terms.get(version);
        struct frame { unsigned version; unsigned child = 0; };
        vector<frame> todo;
        todo.push_back({version});
        ptr_buffer<expr, 3> args;
        ast_manager& m = pins.get_manager();
        while (!todo.empty()) {
            if (!m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            unsigned index = todo.back().version;
            if (proof_terms.get(index)) {
                todo.pop_back();
                continue;
            }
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
                    unsigned child = proof_children[record.child_begin + todo.back().child++];
                    if (!proof_terms.get(child)) todo.push_back({child});
                    continue;
                }
                args.reset();
                for (unsigned i = 0; i < record.child_count; ++i)
                    args.push_back(proof_terms.get(proof_children[record.child_begin + i]));
                node_id id = record.node;
                expr_ref result(m);
                switch (id.kind()) {
                case node_kind::var:
                    result = m.mk_var(variable_at(id.index).index, sort_of(id.index));
                    break;
                case node_kind::quantifier:
                    result = binder_term(id, args.data());
                    break;
                default:
                    result = m.mk_app(declaration(id.index), args.size(), args.data());
                    break;
                }
                proof_terms.set(index, result);
                count(exporting ? &statistics::export_visits : &statistics::materializations);
            }
            todo.pop_back();
        }
        return proof_terms.get(version);
    }

    unsigned record(proof_record::kind tag, node_id node, node_id target,
                    symbol const& rule = symbol::null, unsigned assertion = proof_record::no_premise) {
        save(proof_undo{proof_journal.size(), proof_terms.size(), proof_children.size()});
        save_node(node.index);
        return append_record(tag, node, target, rule, assertion);
    }

    // Appends a proof record without journaling it. The caller undoes it: record() does
    // so with proof and node entries, allocate() with the allocation entry, since a new
    // row's state is discarded with the row.
    unsigned append_record(proof_record::kind tag, node_id node, node_id target,
                           symbol const& rule = symbol::null, unsigned assertion = proof_record::no_premise) {
        proof_terms.push_back(nullptr);
        unsigned index = proof_journal.size();
        unsigned previous = state(node.index).proof_index;
        unsigned target_version = proof_record::no_premise;
        unsigned begin = proof_children.size();
        if (tag == proof_record::kind::replacement)
            target_version = state(target.index).proof_index;
        else
            for (unsigned i = 0; i < arity(node.index); ++i) {
                proof_children.push_back(state(slot({node.index, i}).child.index).proof_index);
                count(&statistics::child_version_entries);
            }
        proof_journal.push_back({tag, node, target, nullptr, nullptr, rule, previous,
                                 target_version, begin, proof_children.size() - begin, assertion});
        state(node.index).proof_index = index;
        state(node.index).dirty = false;
        count(&statistics::snapshots);
        if (tag == proof_record::kind::replacement)
            admit({admission_event::kind::replacement, node, target, 0, assertion});
        if (stats) stats->peak_history_bytes = std::max<uint64_t>(stats->peak_history_bytes,
            proof_journal.size() * sizeof(proof_record) + proof_children.size() * sizeof(unsigned) +
            proof_terms.size() * sizeof(expr*));
        return index;
    }

    void invalidate_ancestors(node_id id) {
        vector<node_id> todo;
        for (auto u = first_live_use(id); u.valid(); u = next_live_use(u))
            todo.push_back(owner(u));
        while (!todo.empty()) {
            auto current = todo.back();
            todo.pop_back();
            if (!pins.get_manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            if (state(current.index).dirty) continue;
            count(&statistics::ancestor_visits);
            save_node(current.index);
            state(current.index).dirty = true;
            for (auto u = first_live_use(current); u.valid(); u = next_live_use(u))
                todo.push_back(owner(u));
        }
    }

    void ensure_version(node_id root) {
        if (!state(root.index).dirty) return;
        struct frame { node_id id; unsigned next = 0; };
        vector<frame> todo;
        todo.push_back({root});
        while (!todo.empty()) {
            if (!pins.get_manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto& f = todo.back();
            if (f.next < arity(f.id.index)) {
                auto child = slot({f.id.index, f.next++}).child;
                if (state(child.index).dirty) todo.push_back({child});
                continue;
            }
            record(proof_record::kind::congruence, f.id, {});
            todo.pop_back();
        }
    }

    // Wraps arena_table construction with the undo journal, AST pins, admission births,
    // the definition proof record and statistics. The row is constructed (and hash-consed)
    // over the supplied arguments; edges to replaced arguments are then redirected to
    // their representatives.
    template<typename Construct>
    node_id allocate(node_kind k, ::ast* pin, unsigned count, node_id const* args, Construct&& construct) {
        if (node_limit != SIZE_MAX && num_nodes() >= node_limit) throw rewrite_arena::node_limit{};
        if (count && !args) throw std::invalid_argument("invalid rewrite arena arguments");
        sbuffer<node_id, 3> current;
        for (unsigned i = 0; i < count; ++i) current.push_back(find(args[i]));
        node_id id;
        mutate([&] {
            // Versions are recorded lazily: a row over a child whose structure changed since its
            // last version is itself dirty and is versioned when a replacement or proof_version
            // reads it. Forcing the child here re-versioned long dirty chains per allocation.
            bool stale = false;
            for (auto child : current) stale |= state(child.index).dirty;
            save(allocation_undo{k, size(k), pins.size(), proof_journal.size()});
            pins.push_back(pin);
            id = construct();
            for (unsigned i = 0; i < count; ++i)
                if (args[i] != current[i]) retarget({id.index, i}, current[i]);
            SASSERT(id.kind() == k);
            if (admission_enabled) {
                if (next_birth == UINT64_MAX) throw std::overflow_error("admission birth ID exhausted");
                admission_births.emplace(id.index, next_birth++);
            }
            append_record(proof_record::kind::definition, id, {});
            state(id.index).dirty = stale;
            admit_definition(id, count, args);
            this->count(&statistics::allocations);
            if (stats) stats->peak_nodes = std::max<uint64_t>(stats->peak_nodes, num_nodes());
        });
        return id;
    }

    bool check_query_state() const {
        std::array<vector<size_t>, kind_count> counts;
        for (unsigned k = 0; k < kind_count; ++k)
            counts[k].resize(size(static_cast<node_kind>(k)));
        auto resolve = [&](node_id id) {
            size_t steps = 0;
            while (contains(id)) {
                auto next = state(id.index).root;
                // Query counts move with replace() only, not along record_rewrite links.
                if (!next.valid() || next == id || state(id.index).recorded) return id;
                if (++steps > num_nodes()) break;
                id = next;
            }
            return node_id{};
        };
        vector<node_id> todo;
        auto visit = [&](node_id id) {
            id = resolve(id);
            if (id == node_id{}) return false;
            auto& count = counts[static_cast<unsigned>(id.kind())][row(id.index)];
            if (!count++) todo.push_back(id);
            return true;
        };
        for (auto id : roots)
            if (id != node_id{} && !visit(id)) return false;
        std::array<vector<unsigned>, kind_count> root_counts;
        for (unsigned k = 0; k < kind_count; ++k)
            root_counts[k].resize(size(static_cast<node_kind>(k)));
        for (auto id : roots)
            if (id != node_id{}) {
                id = resolve(id);
                ++root_counts[static_cast<unsigned>(id.kind())][row(id.index)];
            }
        // Discover reachable parents from roots, never from cached query_count.
        while (!todo.empty()) {
            auto id = todo.back();
            todo.pop_back();
            for (unsigned i = 0; i < arity(id.index); ++i)
                if (!visit(slot({id.index, i}).child)) return false;
        }
        for (unsigned i = 0; i < reachable.size(); ++i) {
            auto id = reachable[i];
            if (!contains(id) || !counts[static_cast<unsigned>(id.kind())][row(id.index)] ||
                state(id.index).query_index != i)
                return false;
        }
        for (unsigned k = 0; k < kind_count; ++k) {
            for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                node_id self{encode(static_cast<node_kind>(k), r)};
                auto const& n = state(self.index);
                if (counts[k][r] != n.query_count) return false;
                // A node linked by record_rewrite keeps its edges and query state.
                bool moved = replaced(self) && !n.recorded;
                if (counts[k][r]) {
                    if (moved || n.query_index >= reachable.size() ||
                        reachable[n.query_index] != self) return false;
                }
                else if (n.query_index != ~0u) return false;
                if (moved) continue;
                if (root_counts[k][r] != n.root_slots) return false;
                if (n.proof_index >= proof_journal.size()) return false;
                auto const& version = proof_journal[n.proof_index];
                if (version.node != self) return false;
                if (n.dirty) continue;
                if (version.tag == proof_record::kind::replacement ||
                    version.child_count != arity(self.index) ||
                    version.child_begin > proof_children.size() ||
                    version.child_count > proof_children.size() - version.child_begin)
                    return false;
                for (unsigned i = 0; i < version.child_count; ++i) {
                    auto child = resolve(slot({self.index, i}).child);
                    if (child == node_id{}) return false;
                    auto const& current = state(child.index);
                    if (current.dirty || current.proof_index >= proof_journal.size() ||
                        proof_children[version.child_begin + i] != current.proof_index)
                        return false;
                }
            }
        }
        return true;
    }

    bool check_invariant() const {
        for (auto id : roots) if (id != node_id{} && !contains(id)) return false;
        if (!check_structure()) return false;
        if (proof_terms.size() != proof_journal.size())
            return false;
        for (unsigned i = 0; i < proof_journal.size(); ++i) {
            auto const& record = proof_journal[i];
            if (!contains(record.node) || (!!record.before != !!record.after) ||
                (record.after && (record.before->get_sort() != record.after->get_sort() ||
                                  proof_terms.get(i) != record.after)))
                return false;
            switch (record.tag) {
            case proof_record::kind::definition:
                if (record.before != record.after || record.previous != proof_record::no_premise)
                    return false;
                break;
            case proof_record::kind::replacement:
                if (!contains(record.target) || record.target_version >= i ||
                    proof_journal[record.target_version].node != record.target ||
                    (record.after && proof_terms.get(record.target_version) != record.after))
                    return false;
                break;
            case proof_record::kind::congruence:
                if (record.previous >= i || proof_journal[record.previous].child_count != record.child_count)
                    return false;
                break;
            }
            if (record.tag != proof_record::kind::definition &&
                (record.previous >= i || proof_journal[record.previous].node != record.node ||
                 (record.before && proof_terms.get(record.previous) != record.before)))
                return false;
            if (record.child_begin + record.child_count > proof_children.size())
                return false;
            for (unsigned j = 0; j < record.child_count; ++j)
                if (proof_children[record.child_begin + j] >= i)
                    return false;
        }
        unsigned previous_scope = 0;
        for (auto const& scope : scopes) {
            if (scope.limit < previous_scope || scope.limit > journal.size())
                return false;
            previous_scope = scope.limit;
        }
        std::array<vector<size_t>, kind_count> query_counts;
        for (unsigned k = 0; k < kind_count; ++k)
            query_counts[k].resize(size(static_cast<node_kind>(k)));
        for (auto id : roots) {
            if (id == node_id{}) continue;
            id = find(id);
            ++query_counts[static_cast<unsigned>(id.kind())][row(id.index)];
        }
        for (unsigned i = 0; i < reachable.size(); ++i) {
            auto id = reachable[i];
            if (!contains(id) || !state(id.index).query_count || state(id.index).query_index != i)
                return false;
        }
        for (unsigned k = 0; k < kind_count; ++k) {
            for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                unsigned index = encode(static_cast<node_kind>(k), r);
                auto const& n = state(index);
                node_id self{index};
                if (n.query_count ? (replaced(self) || n.query_index >= reachable.size() ||
                                    reachable[n.query_index] != self) : n.query_index != ~0u)
                    return false;
                if (n.proof_index >= proof_journal.size() || proof_journal[n.proof_index].node != self)
                    return false;
                if (n.root.valid() && !contains(n.root))
                    return false;
                node_id root = self;
                size_t steps = 0;
                while (replaced(root)) {
                    root = state(root.index).root;
                    if (!contains(root) || ++steps > num_nodes())
                        return false;
                }
                // Edge sorts and use-list consistency are checked by check_structure().
                for (unsigned i = 0; i < arity(index); ++i) {
                    auto child = slot({index, i}).child;
                    if (replaced(child)) return false;
                    if (n.query_count)
                        ++query_counts[static_cast<unsigned>(child.kind())][row(child.index)];
                }
            }
        }
        for (unsigned k = 0; k < kind_count; ++k) {
            for (unsigned r = 0; r < size(static_cast<node_kind>(k)); ++r) {
                unsigned index = encode(static_cast<node_kind>(k), r);
                auto const& n = state(index);
                node_id self{index};
                if (n.query_count != query_counts[k][r]) return false;
                if (!replaced(self))
                    for (unsigned i = 0; i < arity(index); ++i)
                        if (reaches(slot({index, i}).child, self))
                            return false;
            }
        }
        return true;
    }
};

rewrite_arena::rewrite_arena(ast_manager& m): m_imp(alloc(imp, m)) { m_table = m_imp.get(); }
rewrite_arena::~rewrite_arena() = default;

ast_manager& rewrite_arena::manager() const { return m_imp->pins.get_manager(); }
size_t rewrite_arena::exchange_node_limit(size_t limit) { return std::exchange(m_imp->node_limit, limit); }
void rewrite_arena::attach(rewrite_arena_bridge* bridge) { m_imp->bridges.push_back(bridge); }
void rewrite_arena::detach(rewrite_arena_bridge* bridge) {
    for (unsigned i = 0; i < m_imp->bridges.size(); ++i) {
        if (m_imp->bridges[i] != bridge)
            continue;
        m_imp->bridges[i] = m_imp->bridges.back();
        m_imp->bridges.pop_back();
        return;
    }
    UNREACHABLE();
}

void rewrite_arena::push() { m_imp->scopes.push_back({m_imp->journal.size(), m_imp->fresh()}); }

void rewrite_arena::pop(unsigned count) {
    if (count > num_scopes())
        throw std::invalid_argument("rewrite arena scope underflow");
    if (count == 0)
        return;
    unsigned level = num_scopes() - count;
    m_imp->restore(m_imp->scopes[level].limit);
    m_imp->scopes.shrink(level);
}

unsigned rewrite_arena::num_scopes() const { return m_imp->scopes.size(); }

rewrite_arena::checkpoint rewrite_arena::mark() const { return m_imp->mark(); }

void rewrite_arena::rollback(checkpoint const& c) {
    m_imp->validate(c);
    m_imp->restore(c.m_position);
}

void rewrite_arena::forget_undo() {
    if (num_scopes() != 0)
        throw std::logic_error("rewrite arena undo cannot be dropped inside a scope");
    if (m_imp->journal.empty())
        return;
    m_imp->base_serial = m_imp->fresh();
    m_imp->journal.shrink(0);
}
rewrite_arena::node_id rewrite_arena::mk_app(func_decl* decl, unsigned count, node_id const* args) {
    imp::check_app(decl, count, args);
    return m_imp->allocate(imp::app_kind(count), decl, count, args, [&] {
        return m_imp->table::mk_app(decl, count, args);
    });
}

rewrite_arena::node_id rewrite_arena::mk_var(unsigned index, sort* s) {
    if (!s)
        throw std::invalid_argument("invalid rewrite arena variable sort");
    return m_imp->allocate(node_kind::var, s, 0, nullptr, [&] {
        return m_imp->table::mk_var(index, s);
    });
}

rewrite_arena::node_id rewrite_arena::mk_quantifier(quantifier* q, node_id body) {
    if (!q)
        throw std::invalid_argument("invalid rewrite arena quantifier");
    auto mark = this->mark();
    try {
        rewrite_arena_bridge bridge(*this);
        sbuffer<node_id, 3> args;
        args.push_back(body);
        for (unsigned i = 0; i < q->get_num_patterns(); ++i) args.push_back(bridge.import_expr(q->get_pattern(i)));
        for (unsigned i = 0; i < q->get_num_no_patterns(); ++i) args.push_back(bridge.import_expr(q->get_no_pattern(i)));
        return mk_quantifier(q, args.size(), args.data());
    }
    catch (...) { rollback(mark); throw; }
}

rewrite_arena::node_id rewrite_arena::mk_quantifier(quantifier* q, unsigned count, node_id const* args) {
    if (!q || !args)
        throw std::invalid_argument("invalid rewrite arena quantifier arguments");
    return m_imp->allocate(node_kind::quantifier, q, count, args, [&] {
        return m_imp->table::mk_quantifier(q, count, args);
    });
}

rewrite_arena::node_id rewrite_arena::rebuild_quantifier(node_id source, unsigned count, node_id const* args,
        unsigned patterns, unsigned declarations, unsigned const* indices) {
    source = find(source);
    auto* q = get_quantifier_template(source);
    return m_imp->allocate(node_kind::quantifier, q, count, args, [&] {
        return m_imp->table::rebuild_quantifier(source, count, args, patterns, declarations, indices);
    });
}

unsigned rewrite_arena::num_decls(node_id id) const { return m_imp->table::num_decls(find(id)); }
unsigned rewrite_arena::decl_index(node_id id, unsigned i) const { return m_imp->table::decl_index(find(id), i); }
unsigned rewrite_arena::num_patterns(node_id id) const { return m_imp->table::num_patterns(find(id)); }
bool rewrite_arena::same_binder(node_id x, node_id y) const { return m_imp->table::same_binder(find(x), find(y)); }

expr_ref rewrite_arena::export_term(node_id id) const {
    return expr_ref(m_imp->version_term(proof_version(find(id)), true), manager());
}

// Lookups match construction arguments, so a hit's proof origin is the requested term.
rewrite_arena::node_id rewrite_arena::find_app(func_decl* decl, unsigned count, node_id const* args) const {
    return m_imp->table::find_app(decl, count, args, [&] { m_imp->count(&statistics::signature_visits); });
}

rewrite_arena::node_id rewrite_arena::find_var(unsigned index, sort* s) const {
    return m_imp->table::find_var(index, s, [&] { m_imp->count(&statistics::signature_visits); });
}

rewrite_arena::node_id rewrite_arena::find_quantifier(quantifier* q, node_id body) const {
    return m_imp->table::find_quantifier(q, body, [&] { m_imp->count(&statistics::signature_visits); });
}

rewrite_arena::node_id rewrite_arena::mk_shared_app(func_decl* decl, unsigned count, node_id const* args) {
    if (m_imp->has_unused_child(count, args))
        return mk_app(decl, count, args);
    auto visit = [&] { m_imp->count(&statistics::signature_visits); };
    uint32_t hash = 0;
    auto id = m_imp->table::find_app(decl, count, args, visit, &hash);
    if (id != node_id{}) {
        m_imp->count(&statistics::shared_hits);
        return id;
    }
    id = mk_app(decl, count, args);
    m_imp->index_new_row(id, hash, visit);
    return id;
}

rewrite_arena::node_id rewrite_arena::mk_shared_var(unsigned index, sort* s) {
    auto id = find_var(index, s);
    if (id != node_id{}) m_imp->count(&statistics::shared_hits);
    return id == node_id{} ? mk_var(index, s) : id;
}

rewrite_arena::node_id rewrite_arena::mk_shared_quantifier(quantifier* q, node_id body) {
    auto id = find_quantifier(q, body);
    if (id != node_id{}) m_imp->count(&statistics::shared_hits);
    return id == node_id{} ? mk_quantifier(q, body) : id;
}

// A stale signature match (replaced, or with redirected edges) is superseded by the new
// row, so later requests for the same term share it.
rewrite_arena::node_id rewrite_arena::mk_current_app(func_decl* decl, unsigned count, node_id const* args) {
    if (m_imp->has_unused_child(count, args))
        return mk_app(decl, count, args);
    auto visit = [&] { m_imp->count(&statistics::signature_visits); };
    uint32_t hash = 0;
    auto id = m_imp->table::find_app(decl, count, args, visit, &hash);
    auto current = [&] {
        if (id == node_id{} || is_replaced(id)) return false;
        for (unsigned i = 0; i < count; ++i)
            if (arg(id, i) != args[i]) return false;
        return true;
    };
    if (current()) {
        m_imp->count(&statistics::shared_hits);
        return id;
    }
    auto stale = id != node_id{};
    id = mk_app(decl, count, args);
    if (stale) m_imp->prefer_signature(id, visit);
    else m_imp->index_new_row(id, hash, visit);
    return id;
}

rewrite_arena::node_id rewrite_arena::mk_current_var(unsigned index, sort* s) {
    auto id = find_var(index, s);
    if (id != node_id{} && !is_replaced(id)) {
        m_imp->count(&statistics::shared_hits);
        return id;
    }
    auto stale = id != node_id{};
    id = mk_var(index, s);
    if (stale) m_imp->prefer_signature(id, [&] { m_imp->count(&statistics::signature_visits); });
    return id;
}

bool rewrite_arena::contains(node_id id) const { return m_imp->contains(id); }
bool rewrite_arena::is_replaced(node_id id) const { return find(id) != id; }

bool rewrite_arena::is_processed(node_id id) const {
    if (!m_imp->contains(id)) throw std::invalid_argument("invalid rewrite arena node");
    return m_imp->state(id.index).root.valid();
}

bool rewrite_arena::find_rewrite(node_id id, rewrite_record& r) const {
    if (!is_processed(id)) return false;
    auto const& s = m_imp->state(id.index);
    r = {s.root, s.rewrite_proof};
    return true;
}

bool rewrite_arena::record_rewrite(node_id id, rewrite_record const& r) {
    if (!m_imp->contains(id) || !m_imp->contains(r.result)) throw std::invalid_argument("invalid rewrite arena node");
    if (is_processed(id) || m_imp->replaced(r.result)) return false;
    if (r.result == id) {
        m_imp->save_node(id.index);
        m_imp->state(id.index).root = id;
        m_imp->state(id.index).rewrite_proof = r.proof;
        return true;
    }
    if (get_sort(id) != get_sort(r.result)) return false;
    SASSERT(!m_imp->reaches(r.result, id));
    m_imp->save_node(id.index);
    m_imp->state(id.index).root = r.result;
    m_imp->state(id.index).rewrite_proof = r.proof;
    m_imp->state(id.index).recorded = true;
    return true;
}

unsigned rewrite_arena::get_var_index(node_id id) const { return m_imp->table::get_var_index(find(id)); }
quantifier* rewrite_arena::get_quantifier_template(node_id id) const {
    return m_imp->table::get_quantifier_template(find(id));
}
vector<rewrite_arena::node_id> rewrite_arena::parents(node_id id) const {
    vector<node_id> result;
    for (auto u = m_imp->first_live_use(find(id)); u.valid(); u = m_imp->next_live_use(u))
        result.push_back(imp::owner(u));
    return result;
}
bool rewrite_arena::has_ge_parents(node_id id, unsigned k) const {
    if (k == 0) return true;
    for (auto u = m_imp->first_live_use(find(id)); u.valid(); u = m_imp->next_live_use(u))
        if (--k == 0) return true;
    return false;
}

rewrite_arena::use_iterator& rewrite_arena::use_iterator::operator++() {
    auto u = m_arena->m_imp->next_live_use({m_use.parent.index, m_use.index});
    m_use = {{u.node_index}, u.argument_index};
    return *this;
}

rewrite_arena::use_range rewrite_arena::uses(node_id id) const {
    auto u = m_imp->first_live_use(find(id));
    return {use_iterator(this, {{u.node_index}, u.argument_index}), use_iterator(this, {{}, 0})};
}

unsigned rewrite_arena::add_root(node_id id) {
    find(id);
    unsigned index = m_imp->roots.size();
    m_imp->mutate([&] {
        m_imp->save(imp::root_undo{index, index, {}});
        m_imp->roots.push_back(id);
        auto rep = find(id);
        m_imp->save_node(rep.index);
        ++m_imp->state(rep.index).root_slots;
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
        auto rep = find(old);
        m_imp->save_node(rep.index);
        SASSERT(m_imp->state(rep.index).root_slots > 0);
        --m_imp->state(rep.index).root_slots;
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
unsigned rewrite_arena::query_uses(node_id id) const {
    id = find(id);
    return m_imp->state(id.index).query_count;
}
bool rewrite_arena::is_root(node_id id) const {
    return m_imp->state(find(id).index).root_slots != 0;
}
vector<rewrite_arena::node_id> const& rewrite_arena::query_nodes() const {
    return m_imp->reachable;
}

void rewrite_arena::query_changes(checkpoint const& since, vector<node_id>& changes) const {
    m_imp->validate(since);
    changes.reset();
    for (unsigned i = since.m_position; i < m_imp->journal.size(); ++i) {
        if (!manager().inc()) throw rewriter_exception(Z3_CANCELED_MSG);
        auto const& entry = m_imp->journal[i];
        if (entry.tag == imp::update_record::tag_t::query)
            changes.push_back({entry.query_value.node_index});
    }
}

void rewrite_arena::query_transitions(checkpoint const& since, vector<node_id>& born, vector<node_id>& died) const {
    m_imp->validate(since);
    born.reset();
    died.reset();
    // The first record of a row in the suffix holds its count at the checkpoint.
    std::unordered_set<unsigned> seen;
    for (unsigned i = since.m_position; i < m_imp->journal.size(); ++i) {
        auto const& entry = m_imp->journal[i];
        if (entry.tag != imp::update_record::tag_t::query) continue;
        auto const& u = entry.query_value;
        if (!seen.insert(u.node_index).second) continue;
        bool now = m_imp->state(u.node_index).query_count != 0;
        if (!u.count && now) born.push_back({u.node_index});
        else if (u.count && !now) died.push_back({u.node_index});
    }
}

void rewrite_arena::eliminate(node_id from, node_id to) {
    if (manager().proofs_enabled() || m_imp->admission_enabled)
        throw std::invalid_argument("arena elimination does not produce equality proofs");
    replace_core(from, to, symbol("arena.elim-unconstrained"), proof_record::no_premise);
}

void rewrite_arena::replace(node_id from, node_id to, symbol const& rule) {
    replace_core(from, to, rule, proof_record::no_premise);
}

void rewrite_arena::replace_asserted(node_id from, node_id to, unsigned assertion) {
    if (assertion == proof_record::no_premise)
        throw std::invalid_argument("invalid arena assertion justification");
    replace_core(from, to, symbol::null, assertion);
}

void rewrite_arena::replace_core(node_id from, node_id to, symbol const& rule, unsigned assertion) {
    from = find(from);
    to = find(to);
    if (from == to)
        return;
    if (get_sort(from) != get_sort(to))
        throw std::invalid_argument("rewrite arena replacement has a sort mismatch");
    // Reductions are required not to replace a node by a term containing it.
    SASSERT(!m_imp->reaches(to, from));
    m_imp->mutate([&] {
        m_imp->ensure_version(from);
        m_imp->ensure_version(to);
        m_imp->invalidate_ancestors(from);
        m_imp->count(&statistics::replacements);
        m_imp->record(proof_record::kind::replacement, from, to, rule, assertion);
        unsigned uses = m_imp->state(from.index).query_count;
        if (uses) {
            m_imp->adjust_query(to, uses, true);
            m_imp->adjust_query(from, uses, false);
        }
        if (unsigned slots = m_imp->state(from.index).root_slots) {
            m_imp->save_node(to.index);
            m_imp->state(to.index).root_slots += slots;
        }
        // Redirect every edge into from, including those of replaced owners.
        while (m_imp->first_use(from.index).valid())
            m_imp->retarget(m_imp->first_use(from.index), to);
        m_imp->save_node(from.index);
        m_imp->state(from.index).root = to;
    });
}

size_t rewrite_arena::num_nodes() const { return m_imp->num_nodes(); }
size_t rewrite_arena::num_undo_records() const { return m_imp->journal.size(); }
unsigned rewrite_arena::num_proof_records() const { return m_imp->proof_journal.size(); }
size_t rewrite_arena::num_undo_bytes() const { return m_imp->journal.size() * sizeof(imp::update_record); }
size_t rewrite_arena::num_history_bytes() const {
    return m_imp->proof_journal.size() * sizeof(proof_record) +
        m_imp->proof_children.size() * sizeof(unsigned) + m_imp->proof_terms.size() * sizeof(expr*);
}
void rewrite_arena::set_statistics(statistics* stats) { m_imp->stats = stats; m_stats = stats; }
void rewrite_arena::count(uint64_t statistics::* field) const { m_imp->count(field); }
rewrite_arena::proof_record rewrite_arena::get_proof_record(unsigned index) const {
    if (index >= num_proof_records())
        throw std::out_of_range("rewrite arena proof record index");
    auto result = m_imp->proof_journal[index];
    result.after = m_imp->version_term(index);
    result.before = result.tag == proof_record::kind::definition ? result.after :
        m_imp->version_term(result.previous);
    return result;
}
rewrite_arena::proof_record rewrite_arena::proof_metadata(unsigned index) const {
    if (index >= num_proof_records())
        throw std::out_of_range("rewrite arena proof record index");
    return m_imp->proof_journal[index];
}

func_decl* rewrite_arena::proof_decl(unsigned index) const {
    auto r = proof_metadata(index);
    while (r.tag == proof_record::kind::replacement) r = proof_metadata(r.target_version);
    return r.node.kind() == node_kind::var || r.node.kind() == node_kind::quantifier ?
        nullptr : m_imp->declaration(r.node.index);
}

void rewrite_arena::remember_import(node_id id, expr* original, node_id const* args) {
    auto version = proof_origin(id);
    auto const record = m_imp->proof_journal[version];
    bool changed = false;
    for (unsigned i = 0; i < record.child_count; ++i) {
        unsigned origin = proof_origin(args[i]);
        changed |= origin != m_imp->proof_children[record.child_begin + i];
        m_imp->proof_children[record.child_begin + i] = origin;
    }
    m_imp->proof_terms.set(version, original);
    // A dirty row is versioned from its current children when it is next read.
    if (changed && !m_imp->state(id.index).dirty)
        m_imp->record(proof_record::kind::congruence, id, {});
}
proof_ref rewrite_arena::extract_proof(node_id id) const {
    return rewrite_arena_proof_extractor(*this).extract(id);
}
svector<symbol> rewrite_arena::explain(node_id id) const {
    return rewrite_arena_proof_extractor(*this).justifications(id);
}
unsigned rewrite_arena::proof_version(node_id id) const {
    if (!contains(id))
        throw std::invalid_argument("invalid rewrite arena proof node");
    m_imp->mutate([&] { m_imp->ensure_version(id); });
    return m_imp->state(id.index).proof_index;
}
unsigned rewrite_arena::proof_origin(node_id id) const {
    if (!contains(id)) throw std::invalid_argument("invalid rewrite arena proof node");
    unsigned version = m_imp->state(id.index).proof_index;
    while (m_imp->proof_journal[version].previous != proof_record::no_premise)
        version = m_imp->proof_journal[version].previous;
    return version;
}
unsigned rewrite_arena::proof_child(unsigned record, unsigned index) const {
    if (record >= num_proof_records())
        throw std::out_of_range("rewrite arena proof record index");
    auto const& r = m_imp->proof_journal[record];
    if (index >= r.child_count)
        throw std::out_of_range("rewrite arena proof child index");
    return m_imp->proof_children[r.child_begin + index];
}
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
            if (n.kind() == node_kind::var || n.kind() == node_kind::quantifier)
                throw std::invalid_argument("admission exporter requires ground Bool/BV applications");
            auto* decl = m_imp->declaration(n.index);
            auto* s = m_imp->sort_of(n.index);
            out << "{\"kind\":\"define\",\"id\":" << birth(n) << ",\"sort\":";
            if (manager().is_bool(s)) out << "\"Bool\"";
            else if (bv.is_bv_sort(s)) out << bv.get_bv_size(s);
            else throw std::invalid_argument("unsupported admission sort");
            out << ",\"op\":";
            if (decl->get_family_id() == null_family_id && !m_imp->arity(n.index)) {
                out << "\"symbol\",\"name\":";
                quote(decl->get_name().str());
            }
            else if (is_decl_of(decl, bv.get_family_id(), OP_BV_NUM)) {
                out << "\"value\",\"value\":" << bv.norm(decl->get_parameter(0).get_rational(), bv.get_bv_size(s));
            }
            else {
                if (decl->get_num_parameters()) throw std::invalid_argument("unsupported admission operator parameters");
                quote(decl->get_name().str());
            }
            out << ",\"args\":[";
            for (unsigned i = 0; i < m_imp->arity(n.index); ++i) {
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

}
