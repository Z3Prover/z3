/*++
Copyright (c) 2026 Microsoft Corporation

--*/
#include "ast/arena/arena_session.h"
#include "ast/ast_util.h"
#include "ast/array_decl_plugin.h"
#include "util/map.h"
#include "ast/arena/arena_node_set.h"
#include <algorithm>
#include <map>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace arena {

namespace {
class trial {
    rewrite_arena& a;
    rewrite_arena::checkpoint mark;
    bool open = true;
public:
    explicit trial(rewrite_arena& a): a(a), mark(a.mark()) {}
    ~trial() { if (open) a.rollback(mark); }
    void commit() { open = false; }
    // Undoes the changes so far and keeps the trial open.
    void restart() { a.rollback(mark); mark = a.mark(); }
};

// The structural classes of the query (equal keys [decl, child classes]) and the number of
// references each class receives from root slots and from the keys of other classes. The
// query cost counts each class reachable from a root once; classes form a DAG, so a class is
// reachable exactly while its count is positive. A sharing trial changes only the replaced
// lists and their ancestors, so its cost follows from reclassifying those nodes and
// propagating the count changes, instead of measuring the whole query (ARENA2_PLAN.md N9.1).
class query_classes {
    using node_id = rewrite_arena::node_id;
    using cost = rewrite_session::cost;
    struct key { unsigned offset, size; };
    struct key_hash {
        unsigned_vector const& buffer;
        size_t operator()(key const& k) const {
            unsigned h = 0;
            for (unsigned i = 0; i < k.size; ++i) h = combine_hash(h, hash_u(buffer[k.offset + i]));
            return h;
        }
    };
    struct key_eq {
        unsigned_vector const& buffer;
        bool operator()(key const& x, key const& y) const {
            if (x.size != y.size) return false;
            for (unsigned i = 0; i < x.size; ++i)
                if (buffer[x.offset + i] != buffer[y.offset + i]) return false;
            return true;
        }
    };
    struct info { unsigned offset, size; uint64_t gates; };
    rewrite_arena const& a;
    rewrite_builder& b;
    unsigned_vector buffer;
    std::unordered_map<key, unsigned, key_hash, key_eq> canonical;
    vector<info> classes;
    unsigned_vector refs;
    vector<int> delta;
    unsigned_vector touched;
    node_index_map<unsigned> base;      // node index -> class
    node_index_map<unsigned> position;  // node index -> postorder position
    vector<unsigned_vector> parents;    // by position: positions of the parents
    unsigned_vector root_classes;       // by slot; UINT_MAX for an empty slot
    unsigned_vector stamp;              // by position: dirty in the current trial
    unsigned epoch = 0, base_classes = 0, base_buffer = 0;
    node_index_map<unsigned> memo;
    cost total;
    bool saturated = false;

    static bool add_to(cost& c, info const& i) {
        auto add = query_cost::add;
        c.nodes = add(c.nodes, 1);
        c.edges = add(c.edges, i.size - 1);
        c.bv_gates = add(c.bv_gates, i.gates);
        return c.nodes != UINT64_MAX && c.edges != UINT64_MAX && c.bv_gates != UINT64_MAX;
    }
    // Interns the key at buffer[offset..]: returns its class, adding a class if it is new.
    unsigned intern(unsigned offset, func_decl* decl, bool& fresh) {
        unsigned size = buffer.size() - offset;
        auto [it, added] = canonical.emplace(key{offset, size}, classes.size());
        fresh = added;
        if (!added) { buffer.shrink(offset); return it->second; }
        classes.push_back({offset, size, query_cost::weight(b, decl, size - 1, true)});
        refs.push_back(0);
        delta.push_back(0);
        return it->second;
    }
    bool clean(node_id n, unsigned& c) const {
        unsigned p;
        return position.find(n.index, p) && stamp[p] != epoch && base.find(n.index, c);
    }
    unsigned classify(node_id x) {
        unsigned c;
        if (clean(x, c) || memo.find(x.index, c)) return c;
        struct frame { node_id n; unsigned next; };
        vector<frame> todo;
        todo.push_back({x, 0});
        while (!todo.empty()) {
            if (!b.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            node_id n = todo.back().n;
            if (todo.back().next < a.num_args(n)) {
                node_id child = a.arg(n, todo.back().next++);
                if (!clean(child, c) && !memo.contains(child.index)) todo.push_back({child, 0});
                continue;
            }
            todo.pop_back();
            if (memo.contains(n.index)) continue;
            unsigned offset = buffer.size();
            buffer.push_back(a.get_decl(n)->get_id());
            for (unsigned i = 0; i < a.num_args(n); ++i) {
                node_id child = a.arg(n, i);
                buffer.push_back(clean(child, c) ? c : memo.find(child.index));
            }
            bool fresh;
            memo.insert(n.index, intern(offset, a.get_decl(n), fresh));
        }
        return memo.find(x.index);
    }
    void touch(unsigned c) { if (delta[c] == 0) touched.push_back(c); }
public:
    query_classes(rewrite_arena const& a, rewrite_builder& b, vector<node_id> const& nodes):
        a(a), b(b), canonical(64, key_hash{buffer}, key_eq{buffer}) {
        parents.resize(nodes.size());
        stamp.resize(nodes.size(), 0);
        for (unsigned p = 0; p < nodes.size(); ++p) position.insert(nodes[p].index, p);
        for (unsigned p = 0; p < nodes.size(); ++p) {
            node_id n = nodes[p];
            unsigned offset = buffer.size();
            buffer.push_back(a.get_decl(n)->get_id());
            for (unsigned i = 0; i < a.num_args(n); ++i) {
                node_id child = a.arg(n, i);
                buffer.push_back(base.find(child.index));
                parents[position.find(child.index)].push_back(p);
            }
            bool fresh;
            unsigned c = intern(offset, a.get_decl(n), fresh);
            base.insert(n.index, c);
            if (!fresh) continue;
            info const& i = classes[c];
            for (unsigned k = 1; k < i.size; ++k) ++refs[buffer[i.offset + k]];
            saturated |= !add_to(total, i);
        }
        for (unsigned i = 0; i < a.num_root_slots(); ++i) {
            node_id r = a.root(i);
            if (r == node_id{}) { root_classes.push_back(UINT_MAX); continue; }
            unsigned c = base.find(r.index);
            ++refs[c];
            root_classes.push_back(c);
        }
        base_classes = classes.size();
        base_buffer = buffer.size();
    }
    cost const& base_cost() const { return total; }
    // The cost after the current trial replaced the lists in changed (nodes of the base
    // query); false if a sum saturates, which the caller measures directly.
    bool trial_cost(vector<node_id> const& changed, cost& result) {
        if (saturated) return false;
        ++epoch;
        unsigned_vector todo;
        for (node_id n : changed) {
            unsigned p = position.find(n.index);
            if (stamp[p] != epoch) { stamp[p] = epoch; todo.push_back(p); }
        }
        while (!todo.empty()) {
            unsigned p = todo.back();
            todo.pop_back();
            for (unsigned q : parents[p])
                if (stamp[q] != epoch) { stamp[q] = epoch; todo.push_back(q); }
        }
        memo.reset();
        unsigned_vector incs, decs;
        for (unsigned i = 0; i < root_classes.size(); ++i) {
            if (root_classes[i] == UINT_MAX) continue;
            unsigned c = classify(a.root(i));
            if (c != root_classes[i]) { incs.push_back(c); decs.push_back(root_classes[i]); }
        }
        cost added, removed;
        bool ok = true;
        // Increments first: on a DAG a count that then reaches zero is truly unreachable.
        while (!incs.empty()) {
            unsigned c = incs.back();
            incs.pop_back();
            touch(c);
            if (static_cast<int64_t>(refs[c]) + ++delta[c] != 1 || c < base_classes) continue;
            info const& i = classes[c];
            ok &= add_to(added, i);
            for (unsigned k = 1; k < i.size; ++k) incs.push_back(buffer[i.offset + k]);
        }
        while (!decs.empty()) {
            unsigned c = decs.back();
            decs.pop_back();
            touch(c);
            if (static_cast<int64_t>(refs[c]) + --delta[c] != 0) continue;
            info const& i = classes[c];
            add_to(removed, i);
            for (unsigned k = 1; k < i.size; ++k) decs.push_back(buffer[i.offset + k]);
        }
        auto add = query_cost::add;
        result.nodes = add(total.nodes, added.nodes);
        result.edges = add(total.edges, added.edges);
        result.bv_gates = add(total.bv_gates, added.bv_gates);
        ok &= result.nodes != UINT64_MAX && result.edges != UINT64_MAX && result.bv_gates != UINT64_MAX;
        result.nodes -= removed.nodes;
        result.edges -= removed.edges;
        result.bv_gates -= removed.bv_gates;
        for (unsigned c : touched) delta[c] = 0;
        touched.reset();
        for (unsigned c = base_classes; c < classes.size(); ++c)
            canonical.erase(key{classes[c].offset, classes[c].size});
        classes.shrink(base_classes);
        refs.shrink(base_classes);
        delta.shrink(base_classes);
        buffer.shrink(base_buffer);
        return ok;
    }
};
}

rewrite_session::rewrite_session(ast_manager& m, params_ref const& p):
    m_owned_arena(alloc(rewrite_arena, m)), m_arena(*m_owned_arena), m_builder(m_arena, p),
    m_bridge(m_arena), m_inputs(m), m_rewriter(m_arena, p), m_params(p), m_arena_params(m_params) {
    m_arena.set_statistics(&m_statistics);
}

rewrite_session::rewrite_session(rewrite_arena& arena, params_ref const& p):
    m_arena(arena), m_builder(arena, p), m_bridge(arena), m_inputs(m_builder.m),
    m_rewriter(arena, p), m_params(p), m_arena_params(m_params) {}

unsigned rewrite_session::add_root(expr* term) {
    if (!term || !is_ground(term) || has_quantifiers(term))
        throw std::invalid_argument("arena sessions require ground, quantifier-free terms");
    m_rewriter.check_state();
    trial scope(m_arena);
    auto id = m_bridge.import_expr(term);
    auto root = m_arena.add_root(id);
    m_rewriter.check_state();
    m_inputs.push_back(term);
    scope.commit();
    return root;
}

proof_ref rewrite_session::proof(unsigned slot) {
    auto result = m_arena.extract_proof(m_arena.root_origin(slot));
    auto* before = to_app(m_builder.m.get_fact(result))->get_arg(0);
    if (before == m_inputs.get(slot)) return result;
    // Re-import can reuse terms already rewritten unconditionally in this session.
    proof_ref imported(m_builder.m.mk_rewrite(m_inputs.get(slot), before, symbol("arena.import")), m_builder.m);
    return proof_ref(m_builder.m.mk_transitivity(imported, result), m_builder.m);
}

void rewrite_session::step() {
    if (m_steps >= m_arena_params.max_steps())
        throw rewriter_exception(Z3_MAX_STEPS_MSG);
    ++m_steps;
}

template<typename Visit>
void rewrite_session::for_each_postorder(Visit&& visit) const {
    struct frame { node_id id; unsigned next; };
    vector<frame> todo;
    node_set seen;
    for (unsigned i = 0; i < m_arena.num_root_slots(); ++i) {
        auto root = m_arena.root(i);
        if (root == node_id{} || seen.contains(root)) continue;
        todo.push_back({root, 0});
        while (!todo.empty()) {
            if (!m_builder.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
            auto& top = todo.back();
            if (top.next < m_arena.num_args(top.id)) {
                auto child = m_arena.arg(top.id, top.next++);
                if (!seen.contains(child)) todo.push_back({child, 0});
            }
            else {
                seen.insert(top.id);
                visit(top.id);
                todo.pop_back();
            }
        }
    }
}

vector<node_id> rewrite_session::postorder() const {
    vector<node_id> result;
    for_each_postorder([&](node_id n) { result.push_back(n); });
    return result;
}

void rewrite_session::rewrite() {
    trial session(m_arena);
    m_rewriter.prepare_plugins();
    m_steps = 0;
    m_rewriter.normalize_query([&] { step(); }, [&](node_id n) {
        return m_arena_params.private_store() && private_store(n);
    });
    session.commit();
}

bool rewrite_session::cost::operator<(cost const& other) const {
    return std::tie(bv_gates, nodes, edges) < std::tie(other.bv_gates, other.nodes, other.edges);
}

rewrite_session::cost rewrite_session::measure() const {
    node_index_map<unsigned> ids;
    return measure(ids);
}

rewrite_session::cost rewrite_session::measure(node_index_map<unsigned>& ids) const {
    auto add = query_cost::add;
    // Keys are slices of one flat buffer, [decl, child ids...], so measuring allocates no
    // per-node vectors; compress_bv measures the whole query for every sharing trial.
    unsigned_vector buffer;
    struct key { unsigned offset, size; };
    struct key_hash {
        unsigned_vector const& buffer;
        size_t operator()(key const& k) const {
            unsigned h = 0;
            for (unsigned i = 0; i < k.size; ++i) h = combine_hash(h, hash_u(buffer[k.offset + i]));
            return h;
        }
    };
    struct key_eq {
        unsigned_vector const& buffer;
        bool operator()(key const& x, key const& y) const {
            if (x.size != y.size) return false;
            for (unsigned i = 0; i < x.size; ++i)
                if (buffer[x.offset + i] != buffer[y.offset + i]) return false;
            return true;
        }
    };
    // Ids follow insertion order, so hashed containers give the same cost as ordered ones.
    std::unordered_map<key, unsigned, key_hash, key_eq> canonical(64, key_hash{buffer}, key_eq{buffer});
    ids.reset();
    cost result;
    for_each_postorder([&](node_id n) {
        unsigned offset = buffer.size();
        buffer.push_back(m_arena.get_decl(n)->get_id());
        for (unsigned i = 0; i < m_arena.num_args(n); ++i)
            buffer.push_back(ids.find(m_arena.arg(n, i).index));
        auto [it, fresh] = canonical.emplace(key{offset, buffer.size() - offset}, static_cast<unsigned>(canonical.size()));
        ids.insert(n.index, it->second);
        if (!fresh) { buffer.shrink(offset); return; }
        ++result.nodes;
        unsigned arity = m_arena.num_args(n);
        result.edges = add(result.edges, arity);
        result.bv_gates = add(result.bv_gates, query_cost::weight(m_builder, m_arena.get_decl(n), arity, true));
    });
    return result;
}

bool rewrite_session::private_store(node_id n) {
    if (m_arena.is_replaced(n) || !m_arena.query_uses(n)) return false;
    array_util arrays(m_builder.m);
    if (!m_builder.is(n, arrays.get_family_id(), OP_SELECT)) return false;
    if (m_arena.num_args(n) != 2) return false;
    auto store = m_arena.arg(n, 0);
    if (!m_builder.is(store, m_arena.get_decl(n)->get_family_id(), OP_STORE) ||
        m_arena.num_args(store) != 3 || m_arena.query_uses(store) != 1) return false;
    trial candidate(m_arena);
    auto stored_index = m_arena.arg(store, 1), index = m_arena.arg(n, 1);
    auto condition = m_builder.mk_basic(OP_EQ, {stored_index, index});
    auto fallback = m_builder.mk_app(m_arena.get_decl(n), {m_arena.arg(store, 0), index});
    auto result = m_builder.mk_basic(OP_ITE, {condition, m_arena.arg(store, 2), fallback});
    step();
    m_arena.replace(n, result, symbol("arena.array.private-store"));
    candidate.commit();
    return true;
}

rewrite_session::compression_status rewrite_session::compress_bv() {
    m_rewriter.check_state();
    trial session(m_arena);
    m_steps = m_trials = m_skipped_measures = 0;
    struct pair { node_id x, y; func_decl* decl; };
    unsigned max_trials = m_arena_params.max_trials();
    auto status = compression_status::trial_limit;
    while (m_trials < max_trials) {
        auto nodes = postorder();
        // The n-ary sums and products, in postorder. A trial replaces only these, and a
        // replacement redirects only the replaced node, so no other node can become one
        // during a trial: scanning them instead of the whole query is exact.
        vector<node_id> lists;
        for (auto n : nodes)
            if (m_arena.num_args(n) >= 3 && (m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL)))
                lists.push_back(n);
        if (lists.empty()) {
            // No pair can rewrite an operand list, so every trial of this round would leave
            // the query unchanged: count the trials the round would run and stop.
            uint64_t pairs = 0;
            for (auto n : nodes)
                if (m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL)) {
                    uint64_t k = m_arena.num_args(n);
                    pairs += k * (k - 1) / 2;
                }
            unsigned left = max_trials - m_trials;
            m_trials += static_cast<unsigned>(std::min<uint64_t>(pairs, left));
            status = pairs > left ? compression_status::trial_limit : compression_status::complete;
            break;
        }
        node_index_map<unsigned> ids;
        cost best_cost = measure(ids);
        pair best{};
        // Built on the first trial that needs measuring: most trials change no list or are
        // decided without measuring.
        scoped_ptr<query_classes> classes;
        // Structural ids of the binary add/mul nodes in the query before any trial. A trial
        // only replaces operand lists, so a node whose cone it changes contains the shared
        // pair and is too large to equal it: the pair is structurally new exactly when its
        // key is absent here.
        struct binary_key {
            unsigned decl, x, y;
            bool operator==(binary_key const&) const = default;
        };
        struct binary_hash {
            size_t operator()(binary_key const& k) const { return combine_hash(hash_u_u(k.decl, k.x), hash_u(k.y)); }
        };
        std::unordered_set<binary_key, binary_hash> binary;
        for (auto n : nodes)
            if (m_arena.num_args(n) == 2 && (m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL)))
                binary.insert({m_arena.get_decl(n)->get_id(), ids.find(m_arena.find(m_arena.arg(n, 0)).index),
                               ids.find(m_arena.find(m_arena.arg(n, 1)).index)});
        // Operand index: for each (decl, operand class) the positions in lists of the lists
        // with that operand, with its multiplicity, in increasing position. Classes are the
        // structural ids of measure, which agree with builder equality on query nodes. A
        // trial cannot change whether a list has operands equal to the pair: a replacement
        // changes only operands that contain the pair's operands strictly, before and after.
        // So the lists a pair rewrites are those whose base operands contain both classes.
        struct posting { unsigned position, count; };
        vector<posting> postings;
        std::unordered_map<uint64_t, std::pair<unsigned, unsigned>> posting_ranges;
        {
            struct entry { uint64_t key; unsigned position; };
            vector<entry> entries;
            unsigned_vector classes_of;
            for (unsigned k = 0; k < lists.size(); ++k) {
                auto n = lists[k];
                uint64_t decl = m_arena.get_decl(n)->get_id();
                classes_of.reset();
                for (unsigned i = 0; i < m_arena.num_args(n); ++i)
                    classes_of.push_back(ids.find(m_arena.arg(n, i).index));
                for (auto c : classes_of) entries.push_back({(decl << 32) | c, k});
            }
            std::sort(entries.begin(), entries.end(), [](entry const& a, entry const& b) {
                return a.key != b.key ? a.key < b.key : a.position < b.position;
            });
            for (unsigned i = 0; i < entries.size();) {
                unsigned start = postings.size();
                auto key = entries[i].key;
                while (i < entries.size() && entries[i].key == key) {
                    unsigned j = i;
                    while (j < entries.size() && entries[j].key == key && entries[j].position == entries[i].position) ++j;
                    postings.push_back({entries[i].position, j - i});
                    i = j;
                }
                posting_ranges.emplace(key, std::make_pair(start, postings.size()));
            }
        }
        // Positions in lists of the lists that contain both operands of p, increasing.
        unsigned_vector matching;
        auto match = [&](pair const& p) {
            matching.reset();
            uint64_t decl = p.decl->get_id();
            unsigned cx = ids.find(m_arena.find(p.x).index), cy = ids.find(m_arena.find(p.y).index);
            auto rx = posting_ranges.find((decl << 32) | cx);
            auto ry = posting_ranges.find((decl << 32) | cy);
            if (rx == posting_ranges.end() || ry == posting_ranges.end()) return;
            if (cx == cy) {
                for (unsigned i = rx->second.first; i < rx->second.second; ++i)
                    if (postings[i].count >= 2) matching.push_back(postings[i].position);
                return;
            }
            unsigned i = rx->second.first, j = ry->second.first;
            while (i < rx->second.second && j < ry->second.second) {
                if (postings[i].position < postings[j].position) ++i;
                else if (postings[j].position < postings[i].position) ++j;
                else { matching.push_back(postings[i].position); ++i; ++j; }
            }
        };
        // Returns the number of rewritten operand lists; fresh reports whether the shared
        // pair is a new row with no structurally equal binary node in the query. With
        // skip_single, a fresh pair shared by a single list returns 1 without rewriting it.
        vector<node_id> changed_lists;
        auto apply = [&](pair const& p, bool& fresh, bool skip_single) {
            changed_lists.reset();
            fresh = false;
            match(p);
            if (matching.empty()) return 0u;
            size_t before = m_arena.num_nodes();
            auto shared = m_builder.mk_app(p.decl, {p.x, p.y});
            fresh = m_arena.num_nodes() > before &&
                !binary.contains({p.decl->get_id(), ids.find(m_arena.find(p.x).index), ids.find(m_arena.find(p.y).index)});
            if (skip_single && fresh && matching.size() == 1) return 1u;
            unsigned changed = 0;
#ifdef ARENA_VERIFY_SHARING_INDEX
            unsigned_vector scanned;
            for (unsigned position = 0; position < lists.size(); ++position) {
                auto list = lists[position];
#else
            for (auto position : matching) {
                auto list = lists[position];
#endif
                if (!m_builder.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                auto n = m_arena.find(list);
                if (m_arena.get_decl(n) != p.decl) continue;
                if (m_arena.num_args(n) < 3) continue;
                auto args = m_builder.args_view(n);
                unsigned x = args.size(), y = args.size();
                for (unsigned i = 0; i < args.size(); ++i) {
                    if (x == args.size() && m_builder.equal(args[i], p.x)) x = i;
                    else if (y == args.size() && m_builder.equal(args[i], p.y)) y = i;
                }
                if (x == args.size() || y == args.size()) continue;
                vector<node_id> next{shared};
                for (unsigned i = 0; i < args.size(); ++i) if (i != x && i != y) next.push_back(args[i]);
                auto replacement = m_builder.mk_app(p.decl, next);
                m_arena.replace(n, replacement, symbol("arena.bv.share"));
                changed_lists.push_back(list);
#ifdef ARENA_VERIFY_SHARING_INDEX
                scanned.push_back(position);
#endif
                ++changed;
            }
#ifdef ARENA_VERIFY_SHARING_INDEX
            VERIFY(scanned == matching);
#endif
            return changed;
        };
        bool exhausted = false;
        for (auto n : nodes) {
            if (!(m_builder.is_bv(n, OP_BADD) || m_builder.is_bv(n, OP_BMUL))) continue;
            auto args = m_builder.copy_args(n);
            for (unsigned i = 0; i < args.size() && !exhausted; ++i) {
                for (unsigned j = i + 1; j < args.size(); ++j) {
                    if (m_trials == max_trials) { exhausted = true; break; }
                    if (!m_builder.m.inc()) throw rewriter_exception(Z3_CANCELED_MSG);
                    ++m_trials;
                    trial candidate(m_arena);
                    pair p{args[i], args[j], m_arena.get_decl(n)};
                    bool fresh;
                    unsigned changed = apply(p, fresh, true);
                    // A new pair node shared by a single operand list adds a node and an edge
                    // and keeps the gate weight (w + w(k-2) = w(k-1)), so it cannot improve
                    // the cost; skip measuring the whole query.
                    if (changed == 1 && fresh) { ++m_skipped_measures; continue; }
                    if (changed) {
                        cost c;
                        if (!classes) {
                            // The classes describe the query before the trial: undo it,
                            // build them, and apply the pair again (deterministically).
                            candidate.restart();
                            classes = alloc(query_classes, m_arena, m_builder, nodes);
                            SASSERT(classes->base_cost() == best_cost);
                            VERIFY(apply(p, fresh, false) == changed);
                        }
                        if (!classes->trial_cost(changed_lists, c)) c = measure();
                        SASSERT(c == measure());
                        if (c < best_cost) { best_cost = c; best = p; }
                    }
                }
            }
            if (exhausted) break;
        }
        m_rewriter.check_state();
        if (!best.decl) {
            status = exhausted ? compression_status::trial_limit : compression_status::complete;
            break;
        }
        step();
        trial candidate(m_arena);
        bool fresh;
        if (!apply(best, fresh, false) || !(measure() == best_cost))
            throw std::logic_error("arena candidate changed during replay");
        m_rewriter.check_state();
        candidate.commit();
    }
    session.commit();
    return status;
}

}
