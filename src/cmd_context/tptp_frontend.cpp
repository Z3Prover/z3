#include <cctype>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "util/error_codes.h"
#include "util/rational.h"
#include "util/timeout.h"
#include "util/z3_exception.h"
#include "ast/arith_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "ast/decl_collector.h"
#include "ast/expr_abstract.h"
#include "ast/for_each_expr.h"
#include "ast/used_vars.h"
#include "ast/has_free_vars.h"
#include "ast/occurs.h"
#include "ast/ast_util.h"
#include "ast/polymorphism_util.h"
#include "ast/well_sorted.h"
#include "ast/rewriter/expr_safe_replace.h"
#include "ast/rewriter/rewriter_def.h"
#include "ast/rewriter/var_subst.h"
#include "ast/simplifiers/then_simplifier.h"
#include "ast/simplifiers/rewriter_simplifier.h"
#include "ast/simplifiers/lambda_simplifier.h"
#include "ast/simplifiers/leibniz_simplifier.h"
#include "ast/substitution/unifier.h"
#include "solver/solver.h"
#include "cmd_context/cmd_context.h"
#include "cmd_context/tptp_frontend.h"
#include "params/tptp.hpp"

namespace {
// Constants of the parsed input and of its conjecture, for preprocessing
// passes that start from the goal.
struct tptp_goal_info {
    obj_hashtable<func_decl> m_input, m_goal;
    func_decl_ref_vector m_pinned;
    tptp_goal_info(ast_manager& m) : m_pinned(m) {}
    void add(expr* f, bool goal) {
        for (expr* t : subterms::all(expr_ref(f, m_pinned.m())))
            if (is_uninterp_const(t)) {
                func_decl* d = to_app(t)->get_decl();
                m_pinned.push_back(d);
                m_input.insert(d);
                if (goal)
                    m_goal.insert(d);
            }
    }
    // A constant of the conjecture, or one introduced by preprocessing, such
    // as a Skolem constant of the negated conjecture.
    bool about_goal(func_decl* d) const { return m_goal.contains(d) || !m_input.contains(d); }
};
}



bool g_display_statistics = false;
bool g_display_model = false;

static void on_timeout() {
    std::cout << "% SZS status Timeout\n";
    std::cout.flush();
    _Exit(0);
}

namespace {

enum class token_kind {
    eof_tok,
    id,
    str,
    lparen,
    rparen,
    lbrack,
    rbrack,
    comma,
    dot,
    colon,
    and_tok,
    or_tok,
    not_tok,
    forall_tok,
    exists_tok,
    type_forall_tok,  // !>
    type_exists_tok,  // ?*
    equal_tok,
    neq_tok,
    iff_tok,
    implies_tok,
    implied_tok,
    xor_tok,
    nor_tok,
    nand_tok,
    gt_tok,
    lt_tok,
    star_tok,
    slash_tok,
    minus_tok,
    at_tok,
    lambda_tok,
    modal_tok
};

struct parse_error : public std::exception {
    std::string m_msg;
    parse_error(std::string const& msg): m_msg(msg) {}
    char const* what() const noexcept override { return m_msg.c_str(); }
};

class scoped_regular_stream {
    cmd_context& m_ctx;
    std::string m_prev;
public:
    scoped_regular_stream(cmd_context& ctx, std::ostream& out): m_ctx(ctx), m_prev(ctx.get_regular_stream_name()) { m_ctx.set_regular_stream(out); }
    ~scoped_regular_stream() { m_ctx.set_regular_stream(m_prev.c_str()); }
};

struct token {
    token_kind kind = token_kind::eof_tok;
    std::string text;
    unsigned line = 1;
    unsigned col = 1;
    bool dquote = false;   // true for double-quoted strings ("..."): TPTP distinct objects
};

class lexer {
    std::string const& m_input;
    size_t m_pos = 0;
    unsigned m_line = 1;
    unsigned m_col = 1;

    bool eof() const { return m_pos >= m_input.size(); }
    char peek(unsigned k = 0) const { return m_pos + k < m_input.size() ? m_input[m_pos + k] : '\0'; }
    char get() {
        char c = peek();
        if (!eof()) {
            ++m_pos;
            if (c == '\n') {
                ++m_line;
                m_col = 1;
            }
            else {
                ++m_col;
            }
        }
        return c;
    }

    static bool is_symbol_start(char c) {
        return std::isalnum(static_cast<unsigned char>(c)) || c == '$' || c == '_';
    }

    static bool is_id_char(char c) {
        return std::isalnum(static_cast<unsigned char>(c)) || c == '$' || c == '_' || c == '\'' || c == '-';
    }

    void skip_ws_comments() {
        while (!eof()) {
            if (std::isspace(static_cast<unsigned char>(peek()))) {
                get();
                continue;
            }
            if (peek() == '%') {
                while (!eof() && get() != '\n') {}
                continue;
            }
            if (peek() == '/' && peek(1) == '*') {
                get();
                get();
                while (!eof()) {
                    if (peek() == '*' && peek(1) == '/') {
                        get();
                        get();
                        break;
                    }
                    get();
                }
                continue;
            }
            break;
        }
    }

public:
    lexer(std::string const& input): m_input(input) {}

    token next() {
        skip_ws_comments();
        token t;
        t.line = m_line;
        t.col = m_col;
        if (eof()) {
            t.kind = token_kind::eof_tok;
            return t;
        }

        if (peek() == '\'' || peek() == '"') {
            char q = get();
            t.kind = token_kind::str;
            t.dquote = (q == '"');
            while (!eof()) {
                char c = get();
                if (c == '\\' && !eof()) {
                    t.text.push_back(c);
                    t.text.push_back(get());
                    continue;
                }
                if (c == q) return t;
                t.text.push_back(c);
            }
            throw parse_error("unterminated string literal");
        }

        if (peek() == '<' && peek(1) == '=' && peek(2) == '>') {
            get(); get(); get();
            t.kind = token_kind::iff_tok;
            t.text = "<=>";
            return t;
        }
        if (peek() == '<' && peek(1) == '~' && peek(2) == '>') {
            get(); get(); get();
            t.kind = token_kind::xor_tok;
            t.text = "<~>";
            return t;
        }
        if (peek() == '=' && peek(1) == '>') {
            get(); get();
            t.kind = token_kind::implies_tok;
            t.text = "=>";
            return t;
        }
        if (peek() == '<' && peek(1) == '=') {
            get(); get();
            t.kind = token_kind::implied_tok;
            t.text = "<=";
            return t;
        }
        if (peek() == '~' && peek(1) == '|') {
            get(); get();
            t.kind = token_kind::nor_tok;
            t.text = "~|";
            return t;
        }
        if (peek() == '~' && peek(1) == '&') {
            get(); get();
            t.kind = token_kind::nand_tok;
            t.text = "~&";
            return t;
        }
        if (peek() == '!' && peek(1) == '=') {
            get(); get();
            t.kind = token_kind::neq_tok;
            t.text = "!=";
            return t;
        }

        char c = get();
        switch (c) {
        case '(': t.kind = token_kind::lparen; return t;
        case ')': t.kind = token_kind::rparen; return t;
        case '[': t.kind = token_kind::lbrack; return t;
        case ']': t.kind = token_kind::rbrack; return t;
        case ',': t.kind = token_kind::comma; return t;
        case '.': t.kind = token_kind::dot; return t;
        case ':': t.kind = token_kind::colon; return t;
        case '&': t.kind = token_kind::and_tok; return t;
        case '|': t.kind = token_kind::or_tok; return t;
        case '~': t.kind = token_kind::not_tok; return t;
        case '!':
            if (peek() == '>') { get(); t.kind = token_kind::type_forall_tok; return t; }
            if (peek() == '!') { get(); t.kind = token_kind::id; t.text = "!!"; return t; }
            t.kind = token_kind::forall_tok; return t;
        case '?':
            if (peek() == '*') { get(); t.kind = token_kind::type_exists_tok; return t; }
            if (peek() == '?') { get(); t.kind = token_kind::id; t.text = "??"; return t; }
            t.kind = token_kind::exists_tok; return t;
        case '=': t.kind = token_kind::equal_tok; return t;
        case '>': t.kind = token_kind::gt_tok; return t;
        case '<': t.kind = token_kind::lt_tok; return t;
        case '*': t.kind = token_kind::star_tok; return t;
        case '/': t.kind = token_kind::slash_tok; return t;
        case '-': t.kind = token_kind::minus_tok; return t;
        case '@':
            if (peek() == '+') { get(); t.kind = token_kind::id; t.text = "@+"; return t; }
            if (peek() == '-') { get(); t.kind = token_kind::id; t.text = "@-"; return t; }
            t.kind = token_kind::at_tok; return t;
        case '^': t.kind = token_kind::lambda_tok; return t;
        case '{':
            // Modal operators: {$box}, {$dia}, etc. — lex as identifier including braces
            t.kind = token_kind::modal_tok;            
            t.text.push_back(c);
            while (!eof() && peek() != '}')
                t.text.push_back(get());
            if (!eof()) t.text.push_back(get()); // consume '}'
            return t;
        default:
            break;
        }

        if (is_symbol_start(c)) {
            t.kind = token_kind::id;
            t.text.push_back(c);
            while (!eof() && is_id_char(peek()))
                t.text.push_back(get());
            return t;
        }

        std::ostringstream out;
        out << "unexpected character '" << c << "' at " << t.line << ":" << t.col;
        throw parse_error(out.str());
    }
};

struct parsed_type {
    ptr_vector<sort> domain;
    sort* range = nullptr;
    parsed_type(sort* s): range(s) {}
    parsed_type(ptr_vector<sort> const& d, sort* r): domain(d), range(r) {}
};

class tptp_parser {
    cmd_context& m_cmd;
    ast_manager& m;
    arith_util m_arith;
    array_util m_array;
    sort* m_univ;
    bool m_has_conjecture = false;
    std::shared_ptr<tptp_goal_info> m_goal_info = std::make_shared<tptp_goal_info>(m);
    unsigned m_dropped_formulas = 0;      // axioms/definitions skipped due to encoding errors
    bool m_has_dependent_type = false;    // a "T > $tType" (value-indexed type family) was declared
    bool m_has_type_quantifier = false;   // a value-level "![A: $tType] : ..." or "!>[A: $tType] : ..."
                                           // quantifier was parsed; theory_polymorphism only instantiates
                                           // such axioms on demand for types seen during search, which is
                                           // incomplete over the space of all types and can make a
                                           // sat/unsat verdict unsound (see report_szs_status downgrade).
    bool m_last_name_quoted = false;
    bool m_last_name_dquoted = false;     // last parsed name was a double-quoted distinct object
    // Distinct objects: TPTP double-quoted strings ("...") denote pairwise distinct
    // domain elements. Collected here (deduplicated by name) so a single global
    // (distinct ...) constraint can be asserted before solving.
    std::unordered_map<std::string, expr*> m_distinct_objects;
    std::string m_expected_status;        // SZS status from the input annotation, if any
    std::unordered_map<std::string, sort*> m_sorts;
    sort_ref_vector m_pinned_sorts;       // prevents cached sorts from being freed
    std::unordered_map<std::string, func_decl*> m_decls;
    func_decl_ref_vector m_pinned_decls;  // prevents cached func_decls from being freed
    expr_ref_vector m_pinned_exprs;       // prevents bound variable apps from being freed
    std::unordered_map<std::string, std::pair<ptr_vector<sort>, sort*>> m_typed_decls;
    // Polymorphic (TF1/TH1) declarations: a symbol declared with !>[T:$tType] : ...
    // keeps genuine type variables (ast_manager::mk_type_var) in its signature rather
    // than monomorphizing them onto the universe sort U. m_decl_tvars records, per
    // declared symbol name, the ordered list of type-variable sorts introduced by its
    // !> binder (used to consume explicit type arguments at THF @-application sites and
    // to instantiate the polymorphic declaration). m_poly_decl_arity records the value
    // arity (number of non-type arguments) of such a declaration.
    std::unordered_map<std::string, ptr_vector<sort>> m_decl_tvars;
    std::unordered_map<std::string, unsigned> m_poly_decl_arity;
    // Parametric type constructors declared as "c : ($tType * .. * $tType) > $tType"
    // (e.g. list: $tType > $tType, fun: ($tType*$tType) > $tType). Maps the constructor
    // name to its type-argument arity. A use "list(A)" / "fun(A,B)" is built as a genuine
    // parametric uninterpreted sort (ast_manager::mk_uninterpreted_sort with sort
    // parameters), so distinct instantiations stay distinct and can be matched and
    // instantiated by the polymorphism substitution engine, instead of collapsing onto U.
    std::unordered_map<std::string, unsigned> m_sort_ctors;
    // Canonical polymorphic root func_decls for each polymorphic symbol. Every concrete
    // (or type-variable) use is created as an instance of the shared root via
    // ast_manager::instantiate_polymorphic, so that z3's polymorphism engine links the
    // instances (e.g. FINITE@real and the axiom's FINITE@A) to one root and instantiates
    // type-variable axioms at the concrete types used elsewhere. m_poly_root_ho holds the
    // curried-array (THF @-application) shape; m_poly_root_fo the first-order function shape.
    std::unordered_map<std::string, func_decl*> m_poly_root_ho;
    std::unordered_map<std::string, func_decl*> m_poly_root_fo;
    // Type variables introduced by the !> binder while parsing a declaration's type.
    // An insertion-ordered list of (name, mk_type_var sort): order matters because
    // explicit THF type arguments (f @ T1 @ T2 @ ..) are consumed positionally and
    // matched tvars[i] := targs[i]. A std::unordered_map would scramble that order.
    std::vector<std::pair<std::string, sort*>> m_type_vars;
    std::vector<std::unordered_map<std::string, app*>> m_bound;
    bool m_in_at_arg = false;  // true when parsing inside @ argument (lambda body stops consuming @)
    unsigned m_tvar_counter = 0;  // generates fresh, collision-proof polymorphic type-variable names
    unsigned m_rec_depth = 0;
    char* m_stack_base = nullptr;  // approximate stack anchor captured at the outermost parse frame
    // Recursive-descent stack guard. The THF fragment of TPTP admits pathologically
    // deep nested applications (some ITP problems contain single formulas nested
    // hundreds of levels deep). Each recursive parser frame is large (and frame size
    // varies widely by construct), so such formulas can exhaust the process stack.
    // A fixed recursion-depth cap is fragile: files with large frames overflow at a
    // much smaller depth than files with small frames. Instead we measure the actual
    // stack consumed (distance of the current frame from an anchor captured at the
    // outermost parse frame) and bail out before the OS stack (/STACK:8MB) is
    // exhausted. This adapts automatically to the real per-frame size. On overflow we
    // raise a parse_error; the enclosing per-formula handler then drops that formula
    // (and counts it, downgrading any later "sat" to GaveUp).
    // Budget is well below the 8MB stack, leaving margin for un-guarded helper frames.
    static const size_t STACK_BUDGET = 6 * 1024 * 1024;
    // Hard depth cap as a backstop against genuine non-terminating recursion (parser
    // bugs) independent of stack measurement; far higher than any real TPTP nesting.
    static const unsigned RECURSION_LIMIT = 100000;
    struct rec_guard {
        tptp_parser& p;
        rec_guard(tptp_parser& p): p(p) {
            char local;
            char* cur = &local;
            if (!p.m_stack_base)
                p.m_stack_base = cur;
            else {
                size_t used = (p.m_stack_base > cur)
                    ? static_cast<size_t>(p.m_stack_base - cur)
                    : static_cast<size_t>(cur - p.m_stack_base);
                if (used > STACK_BUDGET)
                    throw parse_error("nesting too deep");
            }
            if (++p.m_rec_depth > RECURSION_LIMIT)
                throw parse_error("nesting too deep");
        }
        ~rec_guard() {
            if (--p.m_rec_depth == 0)
                p.m_stack_base = nullptr;  // re-anchor for the next top-level formula
        }
    };
    struct implicit_var_scope {
        std::unordered_map<std::string, app*> vars;
        ptr_vector<app> order;
    };
    implicit_var_scope* m_implicit_scope = nullptr;
    using name_set = std::unordered_set<std::string>;
    name_set m_active_files;
    std::unordered_map<std::string, std::vector<std::optional<name_set>>> m_completed_files;

    // Table-driven operator dispatch
    using op_builder = std::function<expr_ref(expr_ref_vector const&)>;
    struct op_entry {
        bool        is_infix;
        unsigned    precedence; // only meaningful for infix; higher = tighter binding
        bool        right_assoc;
        op_builder  builder;
    };
    std::unordered_map<std::string, op_entry> m_ops;

    // Infix precedence levels:
    static constexpr unsigned PREC_IFF     = 1; // <=> <~>
    static constexpr unsigned PREC_IMPLIES = 2; // => <=
    static constexpr unsigned PREC_OR      = 3; // | ~|
    static constexpr unsigned PREC_AND     = 4; // & ~&
    static constexpr unsigned PREC_EQ      = 5; // = !=

    std::string m_input;
    std::unique_ptr<lexer> m_lex;
    token m_curr;

    // Helper: check arity for arithmetic operators
    void check_arith_arity(expr_ref_vector const& args, unsigned expected, char const* name) {
        if (args.size() != expected) {
            std::ostringstream out;
            out << "'" << name << "' expects arity " << expected;
            throw parse_error(out.str());
        }
    }

    // Helper: coerce two arithmetic args to same sort (promote int to real if needed)
    std::pair<expr_ref, expr_ref> coerce_arith2(expr_ref_vector const& args) {
        expr_ref a(args[0], m), b(args[1], m);
        // Coerce U-sorted args to Int (from HO encoding / $let bindings)
        if (!m_arith.is_int_real(a) && !m_arith.is_int_real(b)) {
            a = coerce_arg(a, m_arith.mk_int());
            b = coerce_arg(b, m_arith.mk_int());
        } else if (!m_arith.is_int_real(a)) {
            a = coerce_arg(a, b->get_sort());
        } else if (!m_arith.is_int_real(b)) {
            b = coerce_arg(b, a->get_sort());
        }
        if (m_arith.is_real(a) || m_arith.is_real(b)) {
            if (m_arith.is_int(a)) a = expr_ref(m_arith.mk_to_real(a), m);
            if (m_arith.is_int(b)) b = expr_ref(m_arith.mk_to_real(b), m);
        }
        return { a, b };
    }

    // Helper: quotient dispatch (integer division for int/int, real division otherwise)
    expr_ref mk_quotient(expr_ref_vector const& args) {
        expr_ref a(args[0], m), b(args[1], m);
        if (m_arith.is_int(a) && m_arith.is_int(b))
            return expr_ref(m_arith.mk_idiv(a, b), m);
        if (m_arith.is_int(a)) a = expr_ref(m_arith.mk_to_real(a), m);
        if (m_arith.is_int(b)) b = expr_ref(m_arith.mk_to_real(b), m);
        return expr_ref(m_arith.mk_div(a, b), m);
    }

    // Map infix token to operator name (returns nullptr if not an infix op token)
    char const* token_to_op_name() const {
        switch (m_curr.kind) {
        case token_kind::iff_tok:     return "<=>";
        case token_kind::xor_tok:     return "<~>";
        case token_kind::implies_tok: return "=>";
        case token_kind::implied_tok: return "<=";
        case token_kind::or_tok:      return "|";
        case token_kind::nor_tok:     return "~|";
        case token_kind::and_tok:     return "&";
        case token_kind::nand_tok:    return "~&";
        case token_kind::equal_tok:   return "=";
        case token_kind::neq_tok:     return "!=";
        default:                      return nullptr;
        }
    }
    static std::string to_lower(std::string s) {
        for (char& c : s) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
        return s;
    }

    static bool is_var_name(std::string const& s) {
        if (s.empty()) return false;
        unsigned char c = static_cast<unsigned char>(s[0]);
        return std::isupper(c) || s[0] == '_';
    }

    std::string loc() const {
        std::ostringstream out;
        out << m_curr.line << ":" << m_curr.col;
        return out.str();
    }

    void next() { m_curr = m_lex->next(); }

    bool is(token_kind k) const { return m_curr.kind == k; }

    bool accept(token_kind k) {
        if (is(k)) {
            next();
            return true;
        }
        return false;
    }

    void expect(token_kind k, char const* msg) {
        if (!accept(k)) {
            std::ostringstream out;
            out << "expected " << msg << " at " << loc();
            throw parse_error(out.str());
        }
    }

    // Grammar: <name>           ::= <atomic_word> | <integer>
    //          <atomic_word>    ::= <lower_word> | <single_quoted>
    //          Used universally for parsing identifiers, keywords, and quoted names.
    std::string parse_name() {
        if (is(token_kind::id) || is(token_kind::str)) {
            m_last_name_quoted = is(token_kind::str);
            m_last_name_dquoted = is(token_kind::str) && m_curr.dquote;
            std::string r = m_curr.text;
            next();
            return r;
        }
        std::ostringstream out;
        out << "expected identifier at " << loc();
        throw parse_error(out.str());
    }

    sort* get_sort(std::string const& n) {
        if (n == "$i") return m_univ;
        if (n == "$o") return m.mk_bool_sort();
        if (n == "$int") return m_arith.mk_int();
        if (n == "$rat" || n == "$real") return m_arith.mk_real();
        auto it = m_sorts.find(n);
        if (it != m_sorts.end()) return it->second;
        sort* s = m.mk_uninterpreted_sort(symbol(n));
        m_sorts.emplace(n, s);
        m_pinned_sorts.push_back(s);
        return s;
    }

    // Factory for parametric type-constructor sorts: builds (or reuses) the sort
    // "name(targs..)" as a genuine uninterpreted sort carrying its type arguments as
    // sort parameters. ast_manager::mk_uninterpreted_sort registers the constructor
    // name once (assigning it a stable, non-null user-sort family_id / decl_kind) and
    // interns instances, so the same name used at different instantiations yields the
    // same constructor with distinct parameters — matchable/substitutable by the
    // polymorphism engine (polymorphism::substitution recurses through sort parameters).
    sort* mk_type_ctor(std::string const& name, ptr_vector<sort> const& targs) {
        vector<parameter> ps;
        for (sort* a : targs)
            ps.push_back(parameter(static_cast<ast*>(a ? a : m_univ)));
        sort* s = m.mk_uninterpreted_sort(symbol(name), ps.size(), ps.data());
        m_pinned_sorts.push_back(s);
        return s;
    }

    // For higher-order types like ($i > $o), create an uninterpreted sort
    // Function type A > B is represented as Array(A, B).
    // Multi-argument A * B > C is represented as Array(A, Array(B, C)) (curried).
    sort* get_ho_sort(ptr_vector<sort> const& domain, sort* range) {
        sort* s = range;
        for (unsigned i = domain.size(); i-- > 0; ) 
            s = m_array.mk_array_sort(domain[i], s);        
        m_pinned_sorts.push_back(s);
        return s;
    }

    // Parse a single explicit type argument following @ at a THF polymorphic
    // application site (TH1). Parses exactly one atomic type (a type name or a
    // parenthesized mapping type) without consuming the trailing @-application chain,
    // which belongs to the value arguments.
    sort* parse_type_at_arg() {
        if (accept(token_kind::lparen)) {
            parsed_type t = parse_type_expr();
            expect(token_kind::rparen, "')'");
            sort* s = t.domain.empty() ? t.range : get_ho_sort(t.domain, t.range);
            return s ? s : m_univ;
        }
        std::string tn = parse_name();
        // Applied type constructor in explicit type-argument position: list(A), fun(A,B).
        // Registered parametric constructors only; others monomorphize onto U.
        if (accept(token_kind::lparen)) {
            ptr_vector<sort> targs;
            if (!accept(token_kind::rparen)) {
                do {
                    parsed_type t = parse_type_expr();
                    targs.push_back(t.domain.empty() ? t.range : get_ho_sort(t.domain, t.range));
                } while (accept(token_kind::comma));
                expect(token_kind::rparen, "')'");
            }
            if (m_sort_ctors.find(tn) != m_sort_ctors.end())
                return mk_type_ctor(tn, targs);
            return m_univ;
        }
        return get_sort(tn);
    }

    // Parse a single operand within a type-level @-application chain (c @ A @ B).
    // Type application is LEFT-associative: c @ A @ B parses as (c @ A) @ B, i.e.
    // the constructor c applied to the arguments A and B. Each operand must be
    // parsed WITHOUT greedily consuming the trailing @-chain; a nested application
    // used as an operand is parenthesized (e.g. list @ ( product_prod @ A @ B )).
    // Calling the full parse_type_atom here instead would let the first operand
    // swallow the rest of the chain (A @ B), collapsing product_prod @ A @ B into a
    // single-argument product_prod(A@B) and desynchronizing the constructor arity.
    sort* parse_type_app_operand() {
        if (accept(token_kind::lparen)) {
            parsed_type t = parse_type_expr();
            expect(token_kind::rparen, "')'");
            sort* s = t.domain.empty() ? t.range : get_ho_sort(t.domain, t.range);
            return s ? s : m_univ;
        }
        std::string n = parse_name();
        if (accept(token_kind::lparen)) {
            ptr_vector<sort> targs;
            if (!accept(token_kind::rparen)) {
                do {
                    parsed_type t = parse_type_expr();
                    targs.push_back(t.domain.empty() ? t.range : get_ho_sort(t.domain, t.range));
                } while (accept(token_kind::comma));
                expect(token_kind::rparen, "')'");
            }
            if (m_sort_ctors.find(n) != m_sort_ctors.end())
                return mk_type_ctor(n, targs);
            return m_univ;
        }
        return get_sort(n);
    }

    // Substitute the polymorphic type variables tvars := targs throughout a template
    // signature (domain/range), producing a concrete instance signature.
    void instantiate_sig(ptr_vector<sort> const& tvars, ptr_vector<sort> const& targs,
                         ptr_vector<sort> const& dom_in, sort* rng_in,
                         ptr_vector<sort>& dom_out, sort_ref& rng_out) {
        polymorphism::substitution sub(m);
        for (unsigned i = 0; i < tvars.size() && i < targs.size(); ++i)
            if (tvars[i] != targs[i]) // never insert a self-map: it makes substitution recurse forever
                sub.insert(tvars[i], targs[i]);
        for (sort* d : dom_in) {
            sort_ref s = sub(d);
            m_pinned_sorts.push_back(s);
            dom_out.push_back(s.get());
        }
        rng_out = sub(rng_in);
        m_pinned_sorts.push_back(rng_out);
    }

    static bool is_ttype(sort* s) {
        return s->get_name() == symbol("$tType");
    }

    // True if the current token names a type (a builtin type keyword, a declared
    // $tType sort, or an in-scope type variable). Used to detect TF1 explicit type
    // arguments, which appear as type names in first-order application position.
    bool current_is_type_name() const {
        if (!is(token_kind::id)) return false;
        std::string const& t = m_curr.text;
        if (t == "$i" || t == "$o" || t == "$int" || t == "$rat" || t == "$real")
            return true;
        auto it = m_sorts.find(t);
        if (it != m_sorts.end() && it->second != nullptr)
            return true;
        return m_sort_ctors.find(t) != m_sort_ctors.end();
    }

    // Canonical polymorphic root for the THF curried-array (@-application) shape.
    func_decl* poly_root_ho(std::string const& n, ptr_vector<sort> const& tdom, sort* trng) {
        auto it = m_poly_root_ho.find(n);
        if (it != m_poly_root_ho.end()) return it->second;
        func_decl* root = m.mk_func_decl(symbol(n), 0, static_cast<sort**>(nullptr), get_ho_sort(tdom, trng));
        m_pinned_decls.push_back(root);
        m_poly_root_ho[n] = root;
        return root;
    }

    // Canonical polymorphic root for the first-order function shape.
    func_decl* poly_root_fo(std::string const& n, ptr_vector<sort> const& tdom, sort* trng) {
        auto it = m_poly_root_fo.find(n);
        if (it != m_poly_root_fo.end()) return it->second;
        func_decl* root = m.mk_func_decl(symbol(n), tdom.size(), tdom.data(), trng);
        m_pinned_decls.push_back(root);
        m_poly_root_fo[n] = root;
        return root;
    }

    // Instantiate the polymorphic root `root` at a concrete (or type-variable) signature.
    // When the root actually carries type variables it is a genuine polymorphic root and
    // the instance is registered against it (m_poly_roots) so z3 links the instances;
    // otherwise a plain declaration suffices.
    func_decl* mk_poly_instance(func_decl* root, unsigned arity, sort* const* dom, sort* rng) {
        func_decl* f = root->is_polymorphic()
                     ? m.instantiate_polymorphic(root, arity, dom, rng)
                     : m.mk_func_decl(root->get_name(), arity, dom, rng);
        m_pinned_decls.push_back(f);
        return f;
    }

    // Attempt to build an application of a polymorphic (TF1/TH1) declaration `n`.
    // Handles three surface forms:
    //   * TF1 first-order explicit type application  f(T.., v..)  (fo_targs non-empty)
    //   * TH1 @-application                          f @ T.. @ v..  (args empty, @ ahead)
    //   * first-order type inference from arguments  f(v..) with args.size()==value-arity
    // On success sets `out` and returns true; otherwise returns false (out untouched).
    bool try_poly_application(std::string const& n, expr_ref_vector& args,
                              ptr_vector<sort> const& fo_targs, expr_ref& out) {
        auto tvit = m_decl_tvars.find(n);
        if (tvit == m_decl_tvars.end()) return false;
        ptr_vector<sort> const& tvars = tvit->second;
        unsigned varity = m_poly_decl_arity[n];
        auto sigit = m_typed_decls.find(mk_typed_key(n, varity));
        if (sigit == m_typed_decls.end()) return false;
        ptr_vector<sort> const& tdom = sigit->second.first;
        sort* trng = sigit->second.second;

        if (!fo_targs.empty()) {
            ptr_vector<sort> cdom; sort_ref crng(m);
            instantiate_sig(tvars, fo_targs, tdom, trng, cdom, crng);
            func_decl* f = mk_poly_instance(poly_root_fo(n, tdom, trng), cdom.size(), cdom.data(), crng.get());
            coerce_args(f, args);
            out = expr_ref(m.mk_app(f, args.size(), args.data()), m);
            return true;
        }

        if (args.empty() && is(token_kind::at_tok)) {
            ptr_vector<sort> targs;
            for (unsigned j = 0; j < tvars.size() && is(token_kind::at_tok); ++j) {
                next(); // consume @
                targs.push_back(parse_type_at_arg());
            }
            ptr_vector<sort> cdom; sort_ref crng(m);
            instantiate_sig(tvars, targs, tdom, trng, cdom, crng);
            sort* ho = get_ho_sort(cdom, crng.get());
            func_decl* f = mk_poly_instance(poly_root_ho(n, tdom, trng), 0, static_cast<sort**>(nullptr), ho);
            out = expr_ref(m.mk_app(f, 0, static_cast<expr**>(nullptr)), m);
            return true;
        }

        if (!args.empty() && args.size() == varity) {
            polymorphism::substitution sub(m);
            bool ok = true;
            for (unsigned i = 0; i < varity; ++i)
                if (!sub.match(tdom[i], args.get(i)->get_sort())) { ok = false; break; }
            if (ok) {
                ptr_vector<sort> cdom;
                for (sort* d : tdom) { sort_ref s = sub(d); m_pinned_sorts.push_back(s); cdom.push_back(s.get()); }
                sort_ref crng = sub(trng); m_pinned_sorts.push_back(crng);
                func_decl* f = mk_poly_instance(poly_root_fo(n, tdom, trng), varity, cdom.data(), crng.get());
                coerce_args(f, args);
                out = expr_ref(m.mk_app(f, args.size(), args.data()), m);
                return true;
            }
        }
        return false;
    }

    static bool is_nonempty_digit_string(std::string const& s) {
        if (s.empty()) return false;
        for (char c : s) {
            if (!std::isdigit(static_cast<unsigned char>(c)))
                return false;
        }
        return true;
    }

    // Grammar: <number>  ::= <integer> | <rational> | <real>
    //          <integer> ::= <signed_integer> | <unsigned_integer>
    //          <rational>::= <signed_integer>/<positive_integer>
    //          <real>    ::= <signed_integer><dot_decimal> | ...
    //          Parses integer, rational (N/D), and real (N.D or N.DeE) numeric literals.
    expr_ref parse_numeral_from_name(std::string const& n) {
        SASSERT(is_nonempty_digit_string(n));
        rational num(n.c_str());
        if (accept(token_kind::dot)) {
            std::string frac = parse_name();
            if (!is_nonempty_digit_string(frac))
                throw parse_error("fractional part of decimal literal must be a sequence of digits");
            rational den(1);
            for (unsigned i = 0; i < frac.size(); ++i) {
                den *= rational(10);
            }
            rational frac_num(frac.c_str());
            return expr_ref(m_arith.mk_numeral(num + frac_num / den, false), m);
        }
        if (accept(token_kind::slash_tok)) {
            std::string d = parse_name();
            if (!is_nonempty_digit_string(d))
                throw parse_error("denominator of rational literal must be a sequence of digits");
            rational den(d.c_str());
            if (den.is_zero())
                throw parse_error("denominator of rational literal cannot be zero");
            return expr_ref(m_arith.mk_numeral(num / den, false), m);
        }
        return expr_ref(m_arith.mk_numeral(num, true), m);
    }

    static std::string mk_decl_key(std::string const& name, unsigned arity, char tag) {
        return std::to_string(name.size()) + ":" + name + "\x1f" + std::to_string(arity) + "\x1f" + tag;
    }

    static std::string mk_typed_key(std::string const& name, unsigned arity) {
        return mk_decl_key(name, arity, 't');
    }

    func_decl* mk_decl(std::string const& name, unsigned arity, bool pred) {
        auto itt = m_typed_decls.find(mk_typed_key(name, arity));
        if (itt != m_typed_decls.end()) {
            std::string typed_decl_key = mk_decl_key(name, arity, 'd');
            auto itd = m_decls.find(typed_decl_key);
            if (itd != m_decls.end())
                return itd->second;
            auto const& sig = itt->second;
            func_decl* f = m.mk_func_decl(symbol(name), sig.first.size(), sig.first.data(), sig.second);
            m_pinned_decls.push_back(f);
            m_decls.emplace(typed_decl_key, f);
            return f;
        }

        std::string key = mk_decl_key(name, arity, pred ? 'p' : 'f');
        auto itd = m_decls.find(key);
        if (itd != m_decls.end()) return itd->second;

        ptr_vector<sort> dom(arity, m_univ);
        func_decl* f = m.mk_func_decl(symbol(name), arity, dom.data(), pred ? m.mk_bool_sort() : m_univ);
        m_pinned_decls.push_back(f);
        m_decls.emplace(key, f);
        return f;
    }

    // Create a modal operator declaration: Bool → Bool
    func_decl* mk_modal_op(std::string const& name) {
        std::string key = mk_decl_key(name, 1, 'm');
        auto it = m_decls.find(key);
        if (it != m_decls.end()) return it->second;
        sort* bool_sort = m.mk_bool_sort();
        func_decl* f = m.mk_func_decl(symbol(name), 1, &bool_sort, bool_sort);
        m_pinned_decls.push_back(f);
        m_decls.emplace(key, f);
        return f;
    }

    // When a symbol is used with 0 args but has a typed decl with arity > 0,
    // create a 0-arity constant with the function type sort (for THF function-as-value).
    func_decl* mk_decl_or_ho_const(std::string const& name, unsigned arity, bool pred) {
        if (arity == 0) {
            // Check if there's a typed decl at any arity > 0 for this name
            for (unsigned try_arity = 1; try_arity <= 30; ++try_arity) {
                auto itt = m_typed_decls.find(mk_typed_key(name, try_arity));
                if (itt != m_typed_decls.end()) {
                    auto const& sig = itt->second;
                    sort* ho = get_ho_sort(sig.first, sig.second);
                    std::string dkey = mk_decl_key(name, 0, 'h');
                    auto itd = m_decls.find(dkey);
                    if (itd != m_decls.end()) return itd->second;
                    func_decl* f = m.mk_func_decl(symbol(name), 0, static_cast<sort**>(nullptr), ho);
                    m_pinned_decls.push_back(f);
                    m_decls.emplace(dkey, f);
                    return f;
                }
            }
        }
        return mk_decl(name, arity, pred);
    }

    // Coerce an expression to a target sort using boxing/unboxing functions
    expr_ref coerce_arg(expr_ref const& e, sort* target) {
        sort* actual = e->get_sort();
        if (actual == target) return e;
        // Int <-> Real conversions must use the arithmetic semantics (to_real /
        // to_int), never an uninterpreted boxing function: an uninterpreted box
        // severs the numeric link between the two sides and lets the solver build
        // spurious models (e.g. it would make floor/ceiling identities sat).
        if (m_arith.is_int(actual) && m_arith.is_real(target))
            return expr_ref(m_arith.mk_to_real(e), m);
        if (m_arith.is_real(actual) && m_arith.is_int(target))
            return expr_ref(m_arith.mk_to_int(e), m);
        // Create a boxing function from actual sort to target sort
        std::string box_name = std::string("$box_") + actual->get_name().str() + "_to_" + target->get_name().str();
        std::string key = mk_decl_key(box_name, 1, 'f');
        auto it = m_decls.find(key);
        func_decl* f;
        if (it != m_decls.end()) {
            f = it->second;
        } else {
            f = m.mk_func_decl(symbol(box_name), 1, &actual, target);
            m_pinned_decls.push_back(f);
            m_decls.emplace(key, f);
        }
        return expr_ref(m.mk_app(f, e.get()), m);
    }

    // Coerce expression to Bool sort — if U-sorted, wrap with an uninterpreted predicate
    expr_ref ensure_bool(expr* e) {
        if (m.is_bool(e->get_sort())) return expr_ref(e, m);
        return coerce_arg(expr_ref(e, m), m.mk_bool_sort());
    }

    // Coerce arguments of a function application to match declared sorts
    void coerce_args(func_decl* f, expr_ref_vector& args) {
        for (unsigned i = 0; i < args.size() && i < f->get_arity(); ++i) {
            sort* expected = f->get_domain(i);
            sort* actual = args.get(i)->get_sort();
            if (expected != actual) {
                args[i] = coerce_arg(expr_ref(args.get(i), m), expected);
            }
        }
    }

    // Coerce result to expected sort if needed  
    expr_ref coerce_result(expr_ref const& e, sort* expected) {
        if (!expected || e->get_sort() == expected) return e;
        return coerce_arg(e, expected);
    }

    bool find_bound(std::string const& n, expr_ref& e) const {
        for (auto it = m_bound.rbegin(); it != m_bound.rend(); ++it) {
            auto jt = it->find(n);
            if (jt != it->end()) {
                e = jt->second;
                return true;
            }
        }
        return false;
    }

    bool is_bound_var(app* a) const {
        std::string name = a->get_decl()->get_name().str();
        for (auto it = m_bound.rbegin(); it != m_bound.rend(); ++it) {
            auto jt = it->find(name);
            if (jt != it->end() && jt->second == a)
                return true;
        }
        return false;
    }

    bool should_create_implicit_var(std::string const& n) const {
        return is_var_name(n) && m_implicit_scope;
    }

    app* get_or_create_implicit_var(std::string const& n) {
        if (!m_implicit_scope)
            throw parse_error("unexpected parser state: missing implicit variable scope");
        auto it = m_implicit_scope->vars.find(n);
        if (it != m_implicit_scope->vars.end()) return it->second;
        app* c = m.mk_const(symbol(n), m_univ);
        m_pinned_exprs.push_back(c);
        m_implicit_scope->vars.emplace(n, c);
        m_implicit_scope->order.push_back(c);
        return c;
    }

    class scoped_implicit_vars {
        tptp_parser& m_p;
        implicit_var_scope* m_prev_scope;
    public:
        scoped_implicit_vars(tptp_parser& p, implicit_var_scope& scope):
            m_p(p),
            m_prev_scope(p.m_implicit_scope) {
            m_p.m_implicit_scope = &scope;
        }
        scoped_implicit_vars(scoped_implicit_vars const&) = delete;
        scoped_implicit_vars& operator=(scoped_implicit_vars const&) = delete;
        scoped_implicit_vars(scoped_implicit_vars&&) = delete;
        scoped_implicit_vars& operator=(scoped_implicit_vars&&) = delete;
        ~scoped_implicit_vars() {
            m_p.m_implicit_scope = m_prev_scope;
        }
    };

    // TPTP quantifiers are created with weight 1 (rather than the default 0)
    // so that E-matching / ho_matching treats them uniformly.
    expr_ref with_weight1(expr_ref q) {
        if (is_quantifier(q) && !is_lambda(q))
            q = expr_ref(m.update_quantifier_weight(to_quantifier(q), 1), m);
        return q;
    }

    expr_ref mk_quantifier(bool is_forall, ptr_vector<app> const& bound, expr_ref const& body) {
        SASSERT(body);
        if (bound.empty()) return body;
        expr_ref b = ensure_bool(body);
        expr_ref q = is_forall ? ::mk_forall(m, bound.size(), bound.data(), b.get()) : ::mk_exists(m, bound.size(), bound.data(), b.get());
        return with_weight1(q);
    }

    // $is_rat(x) ≡ exists a:Int, b:Int. b != 0 && x = a/b
    expr_ref mk_is_rat(expr_ref const& x) {
        sort* int_sort = m_arith.mk_int();
        app* a = m.mk_fresh_const("a", int_sort);
        app* b = m.mk_fresh_const("b", int_sort);
        expr_ref ar(m_arith.mk_to_real(a), m);
        expr_ref br(m_arith.mk_to_real(b), m);
        expr_ref xr(x);
        if (m_arith.is_int(x))
            xr = expr_ref(m_arith.mk_to_real(x), m);
        expr_ref b_ne_zero(m.mk_not(m.mk_eq(b, m_arith.mk_int(0))), m);
        expr_ref x_eq_div(m.mk_eq(xr, m_arith.mk_div(ar, br)), m);
        expr_ref body(m.mk_and(b_ne_zero, x_eq_div), m);
        ptr_vector<app> bound;
        bound.push_back(a);
        bound.push_back(b);
        return with_weight1(expr_ref(::mk_exists(m, bound.size(), bound.data(), body.get()), m));
    }

    // Grammar: <thf_atomic_type>   ::= <type_constant> | <defined_type> | <variable> |
    //                                   <thf_mapping_type> | (<thf_binary_type>)
    //          <tff_atomic_type>   ::= <type_constant> | <defined_type> | <variable> |
    //                                   <type_functor>(<tff_type_arguments>)
    //          <defined_type>      ::= $oType | $o | $iType | $i | $tType | $real | $rat | $int
    parsed_type parse_type_atom() {
        rec_guard g(*this);
        if (accept(token_kind::lparen)) {
            ptr_vector<sort> prod = parse_type_product_raw();
            if (accept(token_kind::gt_tok)) {
                // Full function type inside parens: (A * B > C) or (A > B > C)
                parsed_type rhs = parse_type_expr();
                ptr_vector<sort> full_domain = prod;
                if (!rhs.domain.empty()) {
                    // Nested higher-order: (A > B > C) → flatten
                    full_domain.append(rhs.domain);
                }
                expect(token_kind::rparen, "')'");
                // Return with domain/range preserved for proper flattening
                return parsed_type(full_domain, rhs.range);
            }
            expect(token_kind::rparen, "')'");
            if (prod.size() == 1)
                return parsed_type(prod[0]);
            // Parenthesized product: (A * B) — used as domain in outer context
            return parsed_type(prod, nullptr);
        }
        std::string n = parse_name();
        // Parameterized type constructor applied with parentheses: fun(A, B), list(A), ...
        // Only names registered as genuine parametric type constructors (all type
        // arguments) are built as parametric sorts; a value-indexed family such as
        // fin: nat > $tType is NOT a type constructor — its "argument" is a value, so it
        // is monomorphized onto U (and already flagged as a dependent type at declaration).
        if (accept(token_kind::lparen)) {
            ptr_vector<sort> targs;
            if (!accept(token_kind::rparen)) {
                do {
                    parsed_type t = parse_type_expr();
                    targs.push_back(t.domain.empty() ? t.range : get_ho_sort(t.domain, t.range));
                } while (accept(token_kind::comma));
                expect(token_kind::rparen, "')'");
            }
            if (m_sort_ctors.find(n) != m_sort_ctors.end())
                return parsed_type(mk_type_ctor(n, targs));
            return parsed_type(m_univ);
        }
        // Type-level application with @: list @ nat, pair @ A @ B, etc. Build the same
        // parametric sort constructor from the @-separated type arguments (registered
        // constructors only; otherwise monomorphize onto U).
        if (is(token_kind::at_tok)) {
            ptr_vector<sort> targs;
            while (accept(token_kind::at_tok)) {
                targs.push_back(parse_type_app_operand());
            }
            if (m_sort_ctors.find(n) != m_sort_ctors.end())
                return parsed_type(mk_type_ctor(n, targs));
            return parsed_type(m_univ);
        }
        sort* s = get_sort(n);
        return parsed_type(s);
    }

    // Grammar: <thf_xprod_type>    ::= <thf_unitary_type> * <thf_unitary_type>
    //                                 | <thf_xprod_type> * <thf_unitary_type>
    //          Product types form the domain in mapping types: (A * B) > C
    ptr_vector<sort> parse_type_product_raw() {
        rec_guard g(*this);
        parsed_type first = parse_type_atom();
        if (!first.domain.empty() && first.range == nullptr) {
            // Already a parenthesized product from nested parens
            ptr_vector<sort> args = first.domain;
            while (accept(token_kind::star_tok)) {
                parsed_type t = parse_type_atom();
                if (!t.domain.empty()) {
                    args.append(t.domain);
                } else {
                    args.push_back(t.range);
                }
            }
            return args;
        }
        if (!first.domain.empty()) {
            // Function type as first element of product — use ho_sort
            sort* ho = get_ho_sort(first.domain, first.range);
            ptr_vector<sort> args;
            args.push_back(ho);
            while (accept(token_kind::star_tok)) {
                parsed_type t = parse_type_atom();
                if (!t.domain.empty() && t.range != nullptr) {
                    args.push_back(get_ho_sort(t.domain, t.range));
                } else if (!t.domain.empty()) {
                    args.append(t.domain);
                } else {
                    args.push_back(t.range);
                }
            }
            return args;
        }
        ptr_vector<sort> args;
        args.push_back(first.range);
        while (accept(token_kind::star_tok)) {
            parsed_type t = parse_type_atom();
            if (!t.domain.empty() && t.range != nullptr) {
                args.push_back(get_ho_sort(t.domain, t.range));
            } else if (!t.domain.empty()) {
                args.append(t.domain);
            } else {
                args.push_back(t.range);
            }
        }
        return args;
    }

    // Grammar: <tff_top_level_type> ::= <tff_atomic_type> | <tff_mapping_type> | <tf1_quantified_type>
    //          <tff_mapping_type>   ::= <tff_unitary_type> > <tff_atomic_type>
    //          <thf_binary_type>    ::= <thf_mapping_type> | <thf_xprod_type>
    //          <thf_mapping_type>   ::= <thf_unitary_type> > <thf_unitary_type>
    parsed_type parse_type_product() {
        rec_guard g(*this);
        parsed_type first = parse_type_atom();
        // If atom returned a function type and no '*' follows, return it directly
        if (!first.domain.empty() && first.range != nullptr && !is(token_kind::star_tok)) {
            return first;
        }
        // Build product vector
        ptr_vector<sort> args;
        if (!first.domain.empty() && first.range != nullptr) {
            // Function type used as element in a product
            args.push_back(get_ho_sort(first.domain, first.range));
        } else if (!first.domain.empty() && first.range == nullptr) {
            // Parenthesized product: flatten
            args = first.domain;
        } else {
            args.push_back(first.range);
        }
        while (accept(token_kind::star_tok)) {
            parsed_type t = parse_type_atom();
            if (!t.domain.empty() && t.range != nullptr) {
                args.push_back(get_ho_sort(t.domain, t.range));
            } else if (!t.domain.empty()) {
                args.append(t.domain);
            } else {
                args.push_back(t.range);
            }
        }
        return parsed_type(args, nullptr);
    }

    // Grammar: <tff_top_level_type>  ::= <tff_atomic_type> | <tff_mapping_type> | <tf1_quantified_type>
    //          <thf_binary_type>     ::= <thf_mapping_type> | <thf_xprod_type>
    //          <tf1_quantified_type> ::= !> [<tff_variable_list>] : <tff_monotype>
    //          Parses: atom, atom > atom, (A * B) > C, !>[X:$tType] : T
    parsed_type parse_type_expr() {
        rec_guard g(*this);
        // Handle type quantification at the expression level for proper domain/range preservation
        if (is(token_kind::type_forall_tok) || is(token_kind::type_exists_tok)) {
            next();
            expect(token_kind::lbrack, "'['");
            if (!accept(token_kind::rbrack)) {
                do {
                    std::string tv = parse_name();
                    if (accept(token_kind::colon))
                        parse_type_expr(); // consume $tType annotation
                    // Genuine polymorphic type variable (ast_manager::mk_type_var) rather
                    // than a monomorphizing collapse onto the universe sort U. This keeps
                    // distinct type parameters distinct and makes the declaration a proper
                    // polymorphic root, so uses can be instantiated per concrete type.
                    //
                    // mk_type_var interns by name, so the name must be globally unique:
                    // TPTP reuses generic binder names (A, B, ...) across unrelated
                    // declarations and in formula-level type quantifiers. If a declaration
                    // binder shared a name with a use-site type variable, they would alias
                    // to the same sort and instantiate_sig would build a self-substitution
                    // A := A, which makes polymorphism::substitution recurse forever. A
                    // '!'-prefixed counter cannot collide with any TPTP identifier.
                    std::string fresh = "!" + std::to_string(m_tvar_counter++) + "_" + tv;
                    sort* tvs = m.mk_type_var(symbol(fresh));
                    m_pinned_sorts.push_back(tvs);
                    m_sorts.insert_or_assign(tv, tvs);
                    m_type_vars.emplace_back(tv, tvs);
                } while (accept(token_kind::comma));
                expect(token_kind::rbrack, "']'");
            }
            expect(token_kind::colon, "':'");
            // Type variables are type parameters, not value arguments: do NOT prepend
            // them to the domain. The inner mapping type references them directly.
            return parse_type_expr();
        }
        parsed_type prod = parse_type_product();
        if (accept(token_kind::gt_tok)) {
            parsed_type rhs = parse_type_expr();
            // prod is either a product (domain non-empty, range==nullptr) or a single sort (domain empty)
            ptr_vector<sort> domain;
            if (!prod.domain.empty() && prod.range == nullptr) {
                domain = prod.domain;
            } else if (!prod.domain.empty() && prod.range != nullptr) {
                // A function type as domain element — wrap it
                domain.push_back(get_ho_sort(prod.domain, prod.range));
            } else {
                domain.push_back(prod.range);
            }
            if (!rhs.domain.empty()) {
                // Higher-order result type: A > (B > C) flattened to (A, B) > C
                domain.append(rhs.domain);
                return parsed_type(domain, rhs.range);
            }
            return parsed_type(domain, rhs.range);
        }
        // No '>' follows — must be a single type or a function type from parens
        if (!prod.domain.empty() && prod.range != nullptr) {
            // Function type from parenthesized expression
            return prod;
        }
        if (!prod.domain.empty() && prod.range == nullptr) {
            if (prod.domain.size() != 1)
                throw parse_error("type product must be followed by '>'");
            return parsed_type(prod.domain[0]);
        }
        return parsed_type(prod.range);
    }

    void skip_annotations_until_rparen() {
        int depth = 0;
        while (!is(token_kind::eof_tok)) {
            if (accept(token_kind::lparen) || accept(token_kind::lbrack)) {
                ++depth;
                continue;
            }
            if (is(token_kind::rparen) || is(token_kind::rbrack)) {
                if (depth == 0) return;
                --depth;
                next();
                continue;
            }
            next();
        }
    }

    // Grammar: <tff_plain_atomic>  ::= <functor> | <functor>(<tff_arguments>)
    //          <tff_arguments>     ::= <tff_term> | <tff_term>,<tff_arguments>
    //          <defined_term>      ::= <defined_atom> | <defined_functor>(<tff_arguments>)
    //          <defined_functor>   ::= $uminus | $sum | $difference | $product | ...
    //          <tff_conditional>   ::= $ite(<tff_logic_formula>,<tff_term>,<tff_term>)
    //          Handles: numerals, bound variables, let-bound names, defined functors,
    //          plain function/constant symbols, parenthesized formulas.
    expr_ref parse_term();

    // Grammar: (same as parse_term, primary productions)
    expr_ref parse_term_primary() {
        rec_guard g(*this);
        if (accept(token_kind::lparen)) {
            expr_ref e = parse_formula(false);
            expect(token_kind::rparen, "')'");
            return e;
        }
        if (accept(token_kind::lambda_tok)) {
            return parse_lambda_expr();
        }
        if (accept(token_kind::minus_tok)) {
            expr_ref e = parse_term_primary();
            if (!m_arith.is_int_real(e))
                throw parse_error("unary '-' expects arithmetic term");
            return expr_ref(m_arith.mk_uminus(e), m);
        }
        std::string n = parse_name();
        if (n == "$true") return expr_ref(m.mk_true(), m);
        if (n == "$false") return expr_ref(m.mk_false(), m);

        if (!m_last_name_quoted && is_nonempty_digit_string(n)) {
            return parse_numeral_from_name(n);
        }

        bool dq_name = m_last_name_dquoted;
        expr_ref b(m);
        // Check bound variables: uppercase (quantifier vars) AND lowercase (let-bound names)
        if (!m_last_name_quoted && find_bound(n, b)) {
            // For let-bound names followed by '(', apply via array select (function-style let)
            if (is(token_kind::lparen)) {
                next();
                expr_ref_vector fargs(m);
                if (!accept(token_kind::rparen)) {
                    do { fargs.push_back(parse_term()); } while (accept(token_kind::comma));
                    expect(token_kind::rparen, "')'");
                }
                expr_ref result = b;
                for (unsigned i = 0; i < fargs.size(); ++i)
                    result = expr_ref(m_array.mk_select(result, fargs.get(i)), m);
                return result;
            }
            return b;
        }
        if (!m_last_name_quoted && should_create_implicit_var(n))
            return expr_ref(get_or_create_implicit_var(n), m);

        expr_ref_vector args(m);
        ptr_vector<sort> fo_targs; // TF1 explicit leading type arguments, if any
        // $ite needs special parsing: first arg is formula, rest are formulas (branches can be equalities)
        if (n == "$ite") {
            expect(token_kind::lparen, "'('");
            args.push_back(parse_formula(true));
            expect(token_kind::comma, "','");
            args.push_back(parse_formula(false));
            expect(token_kind::comma, "','");
            args.push_back(parse_formula(false));
            expect(token_kind::rparen, "')'");
        }
        else if (n == "$let") {
            return parse_let_expr();
        }
        else if (accept(token_kind::lparen)) {
            if (!accept(token_kind::rparen)) {
                // TF1 explicit polymorphic type application: a first-order call to a
                // polymorphic symbol supplies its k type arguments first, as type
                // names, e.g. mixture(beverage, coffee, S). Parse those k leading
                // arguments as sorts rather than terms; the remainder are values.
                auto tvit = m_decl_tvars.find(n);
                if (tvit != m_decl_tvars.end() && !tvit->second.empty() && current_is_type_name()) {
                    unsigned ntv = tvit->second.size();
                    for (unsigned j = 0; j < ntv; ++j) {
                        fo_targs.push_back(parse_type_at_arg());
                        if (j + 1 < ntv) expect(token_kind::comma, "','");
                    }
                    if (accept(token_kind::comma))
                        do { args.push_back(parse_term()); } while (accept(token_kind::comma));
                }
                else {
                    do { args.push_back(parse_term()); } while (accept(token_kind::comma));
                }
                expect(token_kind::rparen, "')'");
            }
        }

        // Table-driven prefix operator dispatch
        auto op_it = m_ops.find(n);
        if (op_it != m_ops.end() && !op_it->second.is_infix) {
            if (args.empty()) {
                while (accept(token_kind::at_tok))
                    args.push_back(parse_at_arg());
            }
            return op_it->second.builder(args);
        }

        // Polymorphic declaration (declared with !>[T:$tType] : ...): instantiate the
        // declaration to the concrete type(s) at the use site rather than boxing onto U.
        if (expr_ref pe(m); try_poly_application(n, args, fo_targs, pe))
            return pe;

        func_decl* f = mk_decl_or_ho_const(n, args.size(), false);
        coerce_args(f, args);
        expr_ref term(args.empty() ? m.mk_const(f) : m.mk_app(f, args.size(), args.data()), m);
        if (dq_name && args.empty())
            register_distinct_object(n, term);
        return term;
    }

    // Grammar: <tff_logic_formula>   ::= <tff_unitary_formula> | <tff_binary_formula>
    //          <thf_logic_formula>   ::= <thf_unitary_formula> | <thf_binary_formula>
    //          Entry point for formula parsing (wraps parse_expr with default precedence).
    expr_ref parse_formula(bool is_boolean);

    // Grammar: <thf_apply_formula> ::= <thf_unitary_formula> @ <thf_unitary_formula>
    //                               | <thf_apply_formula> @ <thf_unitary_formula>
    //          @ is THF function application, encoded via array select.
    expr_ref apply_at(expr_ref e) {
        rec_guard g(*this);
        if (!is(token_kind::at_tok)) return e;
        
        // @ corresponds to array select (function application)
        while (accept(token_kind::at_tok)) {
            expr_ref arg = parse_at_arg();
            sort* e_sort = e->get_sort();
            if (!m_array.is_array(e_sort)) {
                sort* arg_sort = arg->get_sort();
                sort* result_sort = m.is_bool(arg_sort) ? m.mk_bool_sort() : m_univ;
                sort* arr_sort = m_array.mk_array_sort(arg_sort, result_sort);
                m_pinned_sorts.push_back(arr_sort);
                e = coerce_arg(e, arr_sort);
            } else {
                // Array but domain may not match arg sort — coerce arg
                sort* dom = get_array_domain(e_sort, 0);
                if (dom != arg->get_sort())
                    arg = coerce_arg(arg, dom);
            }
            e = expr_ref(m_array.mk_select(e, arg), m);
        }
        return e;
    }

    // Grammar: Argument to @ (THF application); may be an atom, negation, quantified formula,
    //          parenthesized formula, or lambda. Handles the right-operand of <thf_apply_formula>.
    // Parse an argument to @ — can be a term, a formula (negation, quantifier, parens with connectives), or a lambda
    expr_ref parse_at_arg() {
        rec_guard g(*this);
        if (accept(token_kind::not_tok)) {
            expr_ref e = parse_at_arg();
            return expr_ref(m.mk_not(ensure_bool(e)), m);
        }
        if (accept(token_kind::lambda_tok)) {
            return parse_lambda_expr();
        }
        if (is(token_kind::lparen))
            return parse_atomic_formula(false);
        if (is(token_kind::forall_tok) || is(token_kind::exists_tok)) {
            bool is_forall = is(token_kind::forall_tok);
            next();
            expect(token_kind::lbrack, "'['");
            ptr_vector<app> vars;
            std::unordered_map<std::string, app*> scope;
            if (!accept(token_kind::rbrack)) {
                do {
                    std::string v = parse_name();
                    sort* s = m_univ;
                    if (accept(token_kind::colon)) {
                        parsed_type t = parse_type_expr();
                        if (!t.domain.empty()) s = get_ho_sort(t.domain, t.range);
                        else s = t.range;
                    }
                    app* c = m.mk_const(symbol(v), s);
                    m_pinned_exprs.push_back(c);
                    vars.push_back(c);
                    scope.emplace(v, c);
                } while (accept(token_kind::comma));
                expect(token_kind::rbrack, "']'");
            }
            expect(token_kind::colon, "':'");
            m_bound.push_back(scope);
            // Quantifier body in @-arg should NOT consume @ — those belong to enclosing application
            bool save_in_at_arg = m_in_at_arg;
            m_in_at_arg = true;
            expr_ref body = parse_formula(false);
            m_in_at_arg = save_in_at_arg;
            m_bound.pop_back();
            return mk_quantifier(is_forall, vars, body);
        }
        // Simple term (name with optional function args) — no @ consumption here
        return parse_term_primary();
    }

    func_decl* mk_zero_arity_decl(symbol const& name, sort* range) {
        std::string name_str = name.str();
        if (range == m_univ)
            return mk_decl_or_ho_const(name_str, 0, false);
        if (m.is_bool(range))
            return mk_decl_or_ho_const(name_str, 0, true);
        std::string key = mk_decl_key(name_str, 0, 'c') + "\x1f" + std::to_string(range->get_id());
        auto it = m_decls.find(key);
        if (it != m_decls.end()) return it->second;
        func_decl* f = m.mk_const_decl(name, range);
        m_pinned_decls.push_back(f);
        m_decls.emplace(key, f);
        return f;
    }

    expr_ref coerce_zero_arity(app* a, sort* range) {
        return expr_ref(m.mk_const(mk_zero_arity_decl(a->get_decl()->get_name(), range)), m);
    }

    // Coerce an expression from Bool sort to m_univ by rebuilding with a function decl.
    // Works for both 0-arity constants and function applications.
    expr_ref coerce_to_univ(expr_ref const& e) {
        if (!is_app(e) || e->get_sort() == m_univ)
            return e;
        app* a = to_app(e);
        if (a->get_num_args() == 0)
            return coerce_zero_arity(a, m_univ);
        // Rebuild with a function (non-predicate) declaration
        func_decl* f = mk_decl(a->get_decl()->get_name().str(), a->get_num_args(), false);
        expr_ref_vector args(m);
        for (unsigned i = 0; i < a->get_num_args(); ++i)
            args.push_back(a->get_arg(i));
        coerce_args(f, args);
        return expr_ref(m.mk_app(f, args.size(), args.data()), m);
    }

    // Coerce two expressions to have the same sort for equality.
    // In TPTP, = is term equality and m_univ is the default sort.
    // If sorts already match, returns lhs unchanged; otherwise applies minimal
    // arithmetic/box coercions so both sides of an equality share a sort.
    expr_ref coerce_eq(expr_ref lhs, expr_ref& rhs) {
        // No coercion is needed when both sides already share a sort. In particular
        // `=` between two Boolean ($o) operands is logical equivalence (iff): keep
        // them Boolean instead of forcing one into the term universe U.
        if (lhs->get_sort() == rhs->get_sort())
            return lhs;
        if (m_arith.is_int_real(lhs) && m_arith.is_int_real(rhs))
            return lhs;
        // Coerce 0-arity constants to match the other side's sort
        if (is_app(lhs) && to_app(lhs)->get_num_args() == 0) {
            return coerce_zero_arity(to_app(lhs), rhs->get_sort());
        }
        if (is_app(rhs) && to_app(rhs)->get_num_args() == 0) {
            rhs = coerce_zero_arity(to_app(rhs), lhs->get_sort());
            return lhs;
        }
        // Last resort: coerce both sides to have the same sort
        // Prefer coercing to rhs sort, falling back to m_univ
        sort* target = rhs->get_sort();
        lhs = coerce_arg(lhs, target);
        
        return lhs;
    }

    // Grammar: <txf_let_defn>  ::= <txf_let_LHS> := <tff_term>
    //          <txf_let_LHS>  ::= <tff_plain_atomic> | <txf_tuple>
    //          <thf_let_defn> ::= <thf_logic_formula> := <thf_logic_formula>
    // Parse a single let definition: name := value or name(X,Y,...) := value.
    // For function-style definitions, wraps value in lambdas over the parameter variables.
    std::pair<std::string, expr_ref> parse_single_let_defn() {
        std::string name = parse_name();
        ptr_vector<app> param_vars;
        std::unordered_map<std::string, app*> param_scope;
        if (accept(token_kind::lparen)) {
            if (!accept(token_kind::rparen)) {
                do {
                    std::string v = parse_name();
                    app* c = m.mk_const(symbol(v), m_univ);
                    m_pinned_exprs.push_back(c);
                    param_vars.push_back(c);
                    param_scope.emplace(v, c);
                } while (accept(token_kind::comma));
                expect(token_kind::rparen, "')'");
            }
        }
        // Parse ':='
        expect(token_kind::colon, "':'");
        expect(token_kind::equal_tok, "'='");
        // Bind parameter variables for parsing the RHS
        if (!param_scope.empty())
            m_bound.push_back(param_scope);
        expr_ref value = parse_formula(false);
        if (!param_scope.empty())
            m_bound.pop_back();
        // For function-style definitions, wrap value in lambdas
        if (!param_vars.empty()) {
            expr_ref result = value;
            for (unsigned i = param_vars.size(); i-- > 0; ) {
                expr_ref abs_body(m);
                expr_abstract(m, 0, 1, (expr* const*)&param_vars[i], result, abs_body);
                sort* s = param_vars[i]->get_sort();
                symbol nm = param_vars[i]->get_decl()->get_name();
                result = expr_ref(m.mk_lambda(1, &s, &nm, abs_body), m);
            }
            value = result;
        }
        return {name, std::move(value)};
    }

    // Parse $let(types, defns, body)
    // Grammar:
    //   thf_let  ::= $let(thf_let_types, thf_let_defns, thf_logic_formula)
    //   txf_let  ::= $let(txf_let_types, txf_let_defns, tff_term)
    //   let_types ::= atom_typing | [atom_typing_list]
    //   let_defns ::= let_defn | [let_defn_list]
    //   let_defn  ::= LHS := RHS
    expr_ref parse_let_expr() {
        expect(token_kind::lparen, "'('");

        // --- Part 1: Parse type declarations ---
        std::vector<std::string> let_names;
        ptr_vector<sort> let_sorts;

        auto parse_one_typing = [&]() {
            std::string name = parse_name();
            if (accept(token_kind::lparen)) {
                if (!accept(token_kind::rparen)) {
                    do { parse_type_expr(); } while (accept(token_kind::comma));
                    expect(token_kind::rparen, "')'");
                }
            }
            expect(token_kind::colon, "':'");
            parsed_type t = parse_type_expr();
            sort* s = t.domain.empty() ? t.range : get_ho_sort(t.domain, t.range);
            let_names.push_back(name);
            let_sorts.push_back(s);
        };

        if (is(token_kind::lbrack)) {
            next();
            if (!accept(token_kind::rbrack)) {
                do { parse_one_typing(); } while (accept(token_kind::comma));
                expect(token_kind::rbrack, "']'");
            }
        } else {
            parse_one_typing();
        }

        expect(token_kind::comma, "','");

        // --- Create bound constants for all let-bound names ---
        std::unordered_map<std::string, app*> scope;
        for (unsigned i = 0; i < let_names.size(); ++i) {
            app* c = m.mk_const(symbol(let_names[i]), let_sorts[i]);
            m_pinned_exprs.push_back(c);
            scope.emplace(let_names[i], c);
        }

        // --- Part 2: Parse definitions ---
        // Let-bound names are NOT in scope during RHS parsing (non-recursive semantics).
        // Each definition has its own ':=' operator.
        std::vector<std::pair<std::string, expr_ref>> defns;

        if (is(token_kind::lbrack)) {
            next();
            if (!accept(token_kind::rbrack)) {
                do {
                    defns.push_back(parse_single_let_defn());
                } while (accept(token_kind::comma));
                expect(token_kind::rbrack, "']'");
            }
        } else {
            defns.push_back(parse_single_let_defn());
        }

        expect(token_kind::comma, "','");

        // --- Part 3: Parse body with let-bound names in scope ---
        m_bound.push_back(scope);
        expr_ref body = parse_formula(false);
        m_bound.pop_back();
        expect(token_kind::rparen, "')'");

        // --- Substitute all let bindings in the body ---
        expr_safe_replace replacer(m);
        for (auto& [defn_name, defn_value] : defns) {
            auto it = scope.find(defn_name);
            if (it != scope.end())
                replacer.insert(it->second, defn_value.get());
        }
        expr_ref result(m);
        replacer(body, result);
        return result;
    }

    // Grammar: <tff_atomic_formula> ::= <tff_plain_atomic_formula> | <tff_defined_atomic_formula>
    //                                | <tff_system_atomic_formula>
    //          <tff_plain_atomic_formula> ::= <tff_plain_atomic>
    //          <tff_defined_atomic_formula> ::= <tff_defined_plain_formula> | <tff_defined_infix_formula>
    //          <tff_defined_plain_formula> ::= $true | $false | <defined_pred>(<tff_arguments>)
    //          <defined_pred>     ::= $less | $lesseq | $greater | $greatereq | $is_int | $is_rat | ...
    //          <defined_infix_pred> ::= = | !=
    //          Also handles: let-bound name resolution, implicit variable creation.
    expr_ref parse_atomic_formula(bool is_boolean) {
        rec_guard g(*this);
        if (accept(token_kind::lparen)) {
            // Check for parenthesized connective used as higher-order term: (~), (&), (|), etc.
            if (is(token_kind::not_tok) || is(token_kind::and_tok) || is(token_kind::or_tok) ||
                is(token_kind::implies_tok) || is(token_kind::iff_tok) || is(token_kind::xor_tok)) {
                std::string op_text;
                unsigned arity = 2;
                switch (m_curr.kind) {
                case token_kind::not_tok: op_text = "~"; arity = 1; break;
                case token_kind::and_tok: op_text = "&"; break;
                case token_kind::or_tok: op_text = "|"; break;
                case token_kind::implies_tok: op_text = "=>"; break;
                case token_kind::iff_tok: op_text = "<=>"; break;
                case token_kind::xor_tok: op_text = "<~>"; break;
                default: break;
                }
                token saved = m_curr;
                next();
                if (accept(token_kind::rparen)) {
                    // A parenthesized connective used as a higher-order term, e.g.
                    // "(~) @ p" or "(|) @ p @ q". Encode it as a genuine lambda over Bool
                    // carrying the real logical semantics, so that application beta-reduces
                    // to the actual connective (e.g. "(~) @ p" ==> "not p"). Encoding it as
                    // an uninterpreted array constant instead would sever it from Boolean
                    // logic and make valid higher-order theorems spuriously
                    // CounterSatisfiable (the (~)/(|) applications would be unrelated to the
                    // truth values of their operands).
                    (void)op_text;
                    sort* bool_sort = m.mk_bool_sort();
                    symbol xn("X"), yn("Y");
                    if (arity == 1) {
                        // (~)  ==>  ^[X:$o] : ~X
                        expr_ref body(m.mk_not(m.mk_var(0, bool_sort)), m);
                        return expr_ref(m.mk_lambda(1, &bool_sort, &xn, body), m);
                    }
                    // binary connective  ==>  ^[X:$o] : ^[Y:$o] : (X <op> Y)
                    // de Bruijn: X is var(1) (outer binder), Y is var(0) (inner binder).
                    expr* vx = m.mk_var(1, bool_sort);
                    expr* vy = m.mk_var(0, bool_sort);
                    expr_ref opbody(m);
                    switch (saved.kind) {
                    case token_kind::and_tok:     opbody = m.mk_and(vx, vy); break;
                    case token_kind::or_tok:      opbody = m.mk_or(vx, vy); break;
                    case token_kind::implies_tok: opbody = m.mk_implies(vx, vy); break;
                    case token_kind::iff_tok:     opbody = m.mk_eq(vx, vy); break;
                    case token_kind::xor_tok:     opbody = m.mk_xor(vx, vy); break;
                    default:                      opbody = m.mk_eq(vx, vy); break;
                    }
                    expr_ref inner(m.mk_lambda(1, &bool_sort, &yn, opbody), m);
                    return expr_ref(m.mk_lambda(1, &bool_sort, &xn, inner), m);
                }
                // Not a parenthesized connective — lparen was consumed and connective was consumed
                // but ')' didn't follow. Parse as formula with the connective already consumed.
                expr_ref inner(m);
                if (saved.kind == token_kind::not_tok) {
                    // "( ~ <formula> )": the '~' is a unary connective binding only the
                    // next unary unit; ordinary binary connectives then apply at their
                    // own precedence (e.g. "( ~ p | q )" is "(~p) | q", NOT "~(p | q)").
                    // We have already consumed '(' and '~', so negate the next unit and
                    // resume precedence-climbing parsing from that negated left operand.
                    expr_ref operand = parse_unary_formula(true);
                    expr_ref neg(m.mk_not(ensure_bool(operand)), m);
                    inner = parse_binary_rest(neg, PREC_IFF, true);
                } else {
                    // Binary connective at start of parens — shouldn't happen in valid TPTP
                    throw parse_error("unexpected connective after '(' at " + loc());
                }
                expect(token_kind::rparen, "')'");
                return inner;
            }
            // Parentheses create a new scope for @ consumption
            bool save_in_at_arg = m_in_at_arg;
            m_in_at_arg = false;
            expr_ref e = parse_formula(is_boolean);
            expect(token_kind::rparen, "')'");
            m_in_at_arg = save_in_at_arg;
            return e;
        }

        if (accept(token_kind::modal_tok))
            throw parse_error("modal operators not supported in TPTP input at " + loc());

        // Handle negative numerals in formula position: -2 = $uminus(2)
        if (accept(token_kind::minus_tok)) {
            expr_ref t = parse_term();
            return expr_ref(m_arith.mk_uminus(t), m);
        }

        // Tuple/list in formula position: [t1, t2, ...] — return first element for simplicity
        if (accept(token_kind::lbrack)) {
            if (accept(token_kind::rbrack))
                return expr_ref(m.mk_const(symbol("$nil"), m_univ), m);
            expr_ref first = parse_formula(is_boolean);
            while (accept(token_kind::comma))
                parse_formula(is_boolean); // consume remaining elements
            expect(token_kind::rbrack, "']'");
            return first;
        }

        std::string n = parse_name();
        if (n == "$true") return expr_ref(m.mk_true(), m);
        if (n == "$false") return expr_ref(m.mk_false(), m);

        if (!m_last_name_quoted && is_nonempty_digit_string(n)) {
            return parse_numeral_from_name(n);
        }

        bool dq_name = m_last_name_dquoted;
        // Check if name is let-bound (works for both uppercase vars and lowercase let-bound names)
        {
            expr_ref b(m);
            if (!m_last_name_quoted && find_bound(n, b)) {
                // If followed by '(' args, apply via array select (function-style let)
                if (is(token_kind::lparen)) {
                    next();
                    expr_ref_vector fargs(m);
                    if (!accept(token_kind::rparen)) {
                        do { fargs.push_back(parse_term()); } while (accept(token_kind::comma));
                        expect(token_kind::rparen, "')'");
                    }
                    expr_ref result = b;
                    for (unsigned i = 0; i < fargs.size(); ++i)
                        result = expr_ref(m_array.mk_select(result, fargs.get(i)), m);
                    return result;
                }
                return b;
            }
        }

        // Choice operators @+ and @- with quantifier-like syntax: @+[X: T] : body
        if ((n == "@+" || n == "@-") && is(token_kind::lbrack)) {
            expect(token_kind::lbrack, "'['");
            ptr_vector<app> vars;
            std::unordered_map<std::string, app*> scope;
            if (!accept(token_kind::rbrack)) {
                do {
                    std::string v = parse_name();
                    sort* s = m_univ;
                    if (accept(token_kind::colon)) {
                        parsed_type t = parse_type_expr();
                        if (!t.domain.empty()) s = get_ho_sort(t.domain, t.range);
                        else s = t.range;
                    }
                    app* c = m.mk_const(symbol(v), s);
                    m_pinned_exprs.push_back(c);
                    vars.push_back(c);
                    scope.emplace(v, c);
                } while (accept(token_kind::comma));
                expect(token_kind::rbrack, "']'");
            }
            expect(token_kind::colon, "':'");
            m_bound.push_back(scope);
            expr_ref body = parse_formula(is_boolean);
            m_bound.pop_back();
            // Choice/description operator. @+ is Hilbert's choice (indefinite
            // description) and @- is definite description. Both denote an ELEMENT of
            // the bound sort T — a witness selected from those satisfying the predicate
            // — NOT a Boolean. Encode as Z3's array OP_CHOICE applied to the predicate
            // lambda (λX:T. body), which yields a term of sort T (cf. smt2parser).
            if (vars.empty())
                return body;
            expr_ref pred = ensure_bool(body);
            // OP_CHOICE is single-arity. With several binders choose over the first
            // variable and existentially bind the remainder inside the predicate.
            if (vars.size() > 1) {
                ptr_vector<app> rest;
                for (unsigned i = 1; i < vars.size(); ++i) rest.push_back(vars[i]);
                pred = with_weight1(expr_ref(::mk_exists(m, rest.size(), rest.data(), pred.get()), m));
            }
            app* xvar = vars[0];
            expr_ref abs_body(m);
            expr_abstract(m, 0, 1, (expr* const*)&xvar, pred, abs_body);
            sort* xs = xvar->get_sort();
            symbol xnm = xvar->get_decl()->get_name();
            expr_ref lam(m.mk_lambda(1, &xs, &xnm, abs_body), m);
            return expr_ref(m_array.mk_choice(lam), m);
        }

        // Universal (!!) and existential (??) quantifier combinators (TPTP THF):
        //   !! : !>[A] : ((A > $o) > $o)   !! @ A @ P  ==  ! [X:A] : (P @ X)
        //   ?? : !>[A] : ((A > $o) > $o)   ?? @ A @ P  ==  ? [X:A] : (P @ X)
        // These are the quantifier-as-operator forms (the files typically also carry
        // a defining axiom of exactly this shape). A TH1 use supplies the domain type
        // A explicitly first (!! @ A @ P); a TH0 use omits it and A is recovered from
        // the predicate's array sort. The predicate P has sort (A > $o), encoded as
        // Array(A, $o); it is applied to the fresh bound variable by array select,
        // and the whole term is a Boolean quantifier (no boxing coercion).
        if ((n == "!!" || n == "??") && is(token_kind::at_tok)) {
            bool is_forall = (n == "!!");
            accept(token_kind::at_tok);
            sort* dom = nullptr;
            if (current_is_type_name()) {
                dom = parse_type_at_arg();
                expect(token_kind::at_tok, "'@'");
            }
            expr_ref pred = parse_at_arg();
            sort* ps = pred->get_sort();
            if (!dom)
                dom = m_array.is_array(ps) ? get_array_domain(ps, 0) : m_univ;
            app* c = m.mk_const(symbol(("!q" + std::to_string(m_tvar_counter++)).c_str()), dom);
            m_pinned_exprs.push_back(c);
            expr_ref body = ensure_bool(expr_ref(m_array.mk_select(pred.get(), c), m));
            app* cs[1] = { c };
            expr_ref q = is_forall ? ::mk_forall(m, 1, cs, body.get())
                                   : ::mk_exists(m, 1, cs, body.get());
            return with_weight1(q);
        }

        expr_ref_vector args(m);
        ptr_vector<sort> fo_targs; // TF1 explicit leading type arguments, if any
        // $ite needs special parsing: first arg is formula, rest are formulas (branches can be equalities)
        if (n == "$ite") {
            expect(token_kind::lparen, "'('");
            args.push_back(parse_formula(true));
            expect(token_kind::comma, "','");
            args.push_back(parse_formula(is_boolean));
            expect(token_kind::comma, "','");
            args.push_back(parse_formula(is_boolean));
            expect(token_kind::rparen, "')'");
        }
        else if (n == "$let") {
            return parse_let_expr();
        }
        else if (accept(token_kind::lparen)) {
            if (!accept(token_kind::rparen)) {
                // TF1 explicit polymorphic type application: a first-order call to a
                // polymorphic symbol supplies its k type arguments first, as type
                // names, e.g. mixture(beverage, coffee, S). Parse those k leading
                // arguments as sorts rather than terms; the remainder are values.
                auto tvit = m_decl_tvars.find(n);
                if (tvit != m_decl_tvars.end() && !tvit->second.empty() && current_is_type_name()) {
                    unsigned ntv = tvit->second.size();
                    for (unsigned j = 0; j < ntv; ++j) {
                        fo_targs.push_back(parse_type_at_arg());
                        if (j + 1 < ntv) expect(token_kind::comma, "','");
                    }
                    if (accept(token_kind::comma))
                        do { args.push_back(parse_term()); } while (accept(token_kind::comma));
                }
                else {
                    do { args.push_back(parse_term()); } while (accept(token_kind::comma));
                }
                expect(token_kind::rparen, "')'");
            }
        }

        // Table-driven prefix operator dispatch
        auto op_it = m_ops.find(n);
        if (op_it != m_ops.end() && !op_it->second.is_infix) {
            if (args.empty()) {
                while (accept(token_kind::at_tok))
                    args.push_back(parse_at_arg());
            }
            return op_it->second.builder(args);
        }

        expr_ref lhs(m);
        bool has_lhs = false;
        if (args.empty()) {
            if (!m_last_name_quoted && should_create_implicit_var(n)) {
                lhs = expr_ref(get_or_create_implicit_var(n), m);
                has_lhs = true;
            }
        }

        if (has_lhs)
            return lhs;

        // Polymorphic declaration (declared with !>[T:$tType] : ...). Instead of the
        // monomorphizing box coercions that collapse every type parameter onto U, we
        // instantiate the declaration to the concrete type(s) at each use.
        if (expr_ref pe(m); try_poly_application(n, args, fo_targs, pe))
            return pe;

        auto typed = m_typed_decls.find(mk_typed_key(n, args.size()));
        if (typed != m_typed_decls.end()) {
            func_decl* f = args.empty() ? mk_decl_or_ho_const(n, 0, false) : mk_decl(n, args.size(), false);
            coerce_args(f, args);
            return expr_ref(m.mk_app(f, args.size(), args.data()), m);
        }

        is_boolean = is_boolean && !is(token_kind::equal_tok) && !is(token_kind::neq_tok);


        func_decl* pred = mk_decl_or_ho_const(n, args.size(), is_boolean);
        coerce_args(pred, args);
        expr_ref atom(m.mk_app(pred, args.size(), args.data()), m);
        if (dq_name && args.empty() && !m.is_bool(atom))
            register_distinct_object(n, atom);
        return atom;
    }

    // Grammar: <thf_abstraction> ::= ^ [<thf_variable_list>] : <thf_unitary_formula>
    //          <thf_variable_list> ::= <thf_variable> | <thf_variable>,<thf_variable_list>
    //          <thf_variable>      ::= <thf_typed_variable> | <variable>
    //          Produces Z3 lambda terms (array-valued).
    // Parse THF lambda expression: ^ [X: T, ...] : body
    // Uses Z3's native lambda construct, which produces array terms.
    expr_ref parse_lambda_expr() {
        expect(token_kind::lbrack, "'['");
        ptr_vector<app> vars;
        std::unordered_map<std::string, app*> scope;
        if (!accept(token_kind::rbrack)) {
            do {
                std::string v = parse_name();
                sort* s = m_univ;
                if (accept(token_kind::colon)) {
                    parsed_type t = parse_type_expr();
                    if (!t.domain.empty()) {
                        s = get_ho_sort(t.domain, t.range);
                    } else if (t.range) {
                        s = t.range;
                    }
                }
                app* c = m.mk_const(symbol(v), s);
                m_pinned_exprs.push_back(c);
                vars.push_back(c);
                scope.emplace(v, c);
            } while (accept(token_kind::comma));
            expect(token_kind::rbrack, "']'");
        }
        expect(token_kind::colon, "':'");
        m_bound.push_back(scope);
        // Lambda body does NOT consume @ — @ belongs to the enclosing application
        bool save_in_at_arg = m_in_at_arg;
        m_in_at_arg = true;
        expr_ref body = parse_formula(false);
        m_in_at_arg = save_in_at_arg;
        m_bound.pop_back();
        if (vars.empty())
            return body;
        // Create nested single-variable lambdas (curried) to match our curried array encoding.
        // ^[X:A, Y:B] : body  becomes  ^[X:A] : (^[Y:B] : body)  with sort Array(A, Array(B, body_sort))
        expr_ref result = body;
        for (unsigned i = vars.size(); i-- > 0; ) {
            expr_ref abs_body(m);
            expr_abstract(m, 0, 1, (expr* const*)&vars[i], result, abs_body);
            sort* s = vars[i]->get_sort();
            symbol nm = vars[i]->get_decl()->get_name();
            result = expr_ref(m.mk_lambda(1, &s, &nm, abs_body), m);
        }
        return result;
    }

    // Grammar: <tff_unary_formula>   ::= <tff_prefix_unary> | <tff_infix_unary>
    //          <tff_prefix_unary>   ::= <unary_connective> <tff_preunit_formula>
    //          <unary_connective>   ::= ~
    //          <tff_quantified_formula> ::= <fof_quantifier> [<tff_variable_list>] : <tff_unit_formula>
    //          <thf_quantified_formula> ::= <thf_quantification> <thf_unitary_formula>
    //          <fof_quantifier>     ::= ! | ?
    //          Also handles: $ite, $let, lambda (^), parenthesized formulas, and atomic formulas.
    expr_ref parse_unary_formula(bool is_boolean) {
        rec_guard g(*this);
        if (accept(token_kind::not_tok)) {
            expr_ref e = parse_unary_formula(true);
            return expr_ref(m.mk_not(ensure_bool(e)), m);
        }

        // Modal box operators: [.] or [name] — only when followed by ']' (not a tuple)
        if (is(token_kind::lbrack)) {
            // Peek: if [.] pattern, parse as modal; if [name] (no comma), parse as modal
            // Otherwise fall through to parse_atomic_formula which handles tuples
            token saved = m_curr;
            next(); // consume '['
            if (accept(token_kind::dot)) {
                expect(token_kind::rbrack, "']'");
                expr_ref sub = parse_unary_formula(is_boolean);
                func_decl* f = mk_modal_op("box");
                return expr_ref(m.mk_app(f, sub.get()), m);
            }
            if ((is(token_kind::id) || is(token_kind::str)) && !is(token_kind::comma)) {
                std::string mod_name = "box_" + m_curr.text;
                std::string first_name = m_curr.text;
                next();
                if (accept(token_kind::rbrack)) {
                    expr_ref sub = parse_unary_formula(is_boolean);
                    func_decl* f = mk_modal_op(mod_name);
                    return expr_ref(m.mk_app(f, sub.get()), m);
                }
                // Not a simple [name] modal — it's a tuple starting with this name.
                // We've consumed '[' and a name. Parse the name as an expression and
                // continue as tuple.
                expr_ref first(m);
                expr_ref b(m);
                if (is_var_name(first_name) && find_bound(first_name, b))
                    first = b;
                else if (should_create_implicit_var(first_name))
                    first = expr_ref(get_or_create_implicit_var(first_name), m);
                else {
                    func_decl* f = mk_decl_or_ho_const(first_name, 0, is_boolean);
                    first = expr_ref(m.mk_const(f), m);
                }
                while (accept(token_kind::comma))
                    parse_formula(is_boolean); // consume remaining elements
                expect(token_kind::rbrack, "']'");
                return first;
            }
            // Not a modal operator — it's a tuple [expr, expr, ...]
            // We already consumed '[', so parse as tuple inline
            if (accept(token_kind::rbrack))
                return expr_ref(m.mk_const(symbol("$nil"), m_univ), m);
            expr_ref first = parse_formula(is_boolean);
            while (accept(token_kind::comma))
                parse_formula(is_boolean); // consume remaining elements
            expect(token_kind::rbrack, "']'");
            return first;
        }

        // Diamond modality: <.>, <name>
        if (is(token_kind::lt_tok)) {
            next();
            std::string mod_name = "dia";
            if (accept(token_kind::dot)) {
                mod_name = "dia";
            } else if (is(token_kind::id) || is(token_kind::str)) {
                mod_name = "dia_" + m_curr.text;
                next();
            }
            expect(token_kind::gt_tok, "'>'");
            expr_ref sub = parse_unary_formula(is_boolean);
            func_decl* f = mk_modal_op(mod_name);
            return expr_ref(m.mk_app(f, sub.get()), m);
        }

        if (accept(token_kind::lambda_tok)) {
            // THF lambda: ^ [X: T, ...] : body
            // Approximate as a fresh constant (first-order approximation)
            return parse_lambda_expr();
        }

        if (is(token_kind::forall_tok) || is(token_kind::exists_tok)) {
            bool is_forall = is(token_kind::forall_tok);
            next();
            expect(token_kind::lbrack, "'['");

            ptr_vector<app> vars;
            std::unordered_map<std::string, app*> scope;
            // $tType binders that we turn into genuine type variables so the body
            // becomes a polymorphic axiom. Saved so we can restore the enclosing
            // type-variable scope after parsing the body.
            std::vector<std::pair<std::string, sort*>> saved_tvars;
            if (!accept(token_kind::rbrack)) {
                do {
                    std::string v = parse_name();
                    sort* s = m_univ;
                    if (accept(token_kind::colon)) {
                        parsed_type t = parse_type_expr();
                        if (!t.domain.empty()) {
                            // Higher-order variable type — use uninterpreted sort approximation
                            s = get_ho_sort(t.domain, t.range);
                        } else {
                            s = t.range;
                        }
                    }
                    // A $tType-sorted binder is genuine type quantification (THF/TH1
                    // "! [A: $tType] : ..." quantifies over types just like "!>").
                    // For universal quantifiers keep the type variable (mk_type_var)
                    // so uses of v in the body are parametric and theory_polymorphism
                    // instantiates them on demand. Existential type quantification has
                    // no first-class encoding, so fall back to the universe sort U.
                    // Register v BEFORE parsing later binders so a subsequent value
                    // binder "X:A" resolves A to this type variable.
                    if (is_ttype(s)) {
                        auto it = m_sorts.find(v);
                        saved_tvars.emplace_back(v, it == m_sorts.end() ? nullptr : it->second);
                        m_has_type_quantifier = true;
                        if (is_forall) {
                            sort* tvs = m.mk_type_var(symbol(v));
                            m_pinned_sorts.push_back(tvs);
                            m_sorts.insert_or_assign(v, tvs);
                        }
                        else
                            m_sorts.insert_or_assign(v, m_univ);
                        continue; // not a value-level bound variable
                    }
                    app* c = m.mk_const(symbol(v), s);
                    m_pinned_exprs.push_back(c);
                    vars.push_back(c);
                    scope.emplace(v, c);
                }
                while (accept(token_kind::comma));
                expect(token_kind::rbrack, "']'");
            }
            expect(token_kind::colon, "':'");
            m_bound.push_back(scope);
            // A TPTP quantifier body is a <unit_formula>: the quantifier binds
            // tighter than the binary connectives & | => <= <=> <~> ~| ~&. Parse
            // at equality precedence so the body absorbs an infix =/!= but stops
            // at any lower-precedence connective, which stays in the enclosing
            // expression. E.g. "! [X] : p(X) & q(X)" is "(! [X] : p(X)) & q(X)",
            // and "! [X] : (...) => g" keeps "=> g" outside the quantifier scope.
            expr_ref body = parse_expr(PREC_EQ, true, is_boolean);
            m_bound.pop_back();
            // Restore the enclosing type-variable scope.
            for (auto const& pr : saved_tvars) {
                if (pr.second) m_sorts.insert_or_assign(pr.first, pr.second);
                else m_sorts.erase(pr.first);
            }
            // Pure type quantification (no value binders): the body is already a
            // polymorphic axiom, so return it directly.
            if (vars.empty())
                return body;
            return mk_quantifier(is_forall, vars, body);
        }

        // Type quantification in formula context: !>[A: $tType, ...] : body
        if (is(token_kind::type_forall_tok) || is(token_kind::type_exists_tok)) {
            bool is_forall = is(token_kind::type_forall_tok);
            next();
            expect(token_kind::lbrack, "'['");
            std::vector<std::pair<std::string, sort*>> saved;
            if (!accept(token_kind::rbrack)) {
                do {
                    std::string tv = parse_name();
                    if (accept(token_kind::colon))
                        parse_type_expr(); // consume $tType annotation
                    auto it = m_sorts.find(tv);
                    saved.emplace_back(tv, it == m_sorts.end() ? nullptr : it->second);
                    m_has_type_quantifier = true;
                    // Universal type quantification is genuine parametric polymorphism:
                    // keep the type variable (mk_type_var) so the body becomes a
                    // polymorphic axiom that theory_polymorphism instantiates on demand.
                    // Existential type quantification has no first-class encoding here, so
                    // fall back to the universe sort U for it.
                    if (is_forall) {
                        sort* tvs = m.mk_type_var(symbol(tv));
                        m_pinned_sorts.push_back(tvs);
                        m_sorts.insert_or_assign(tv, tvs);
                    }
                    else
                        m_sorts.insert_or_assign(tv, m_univ);
                } while (accept(token_kind::comma));
                expect(token_kind::rbrack, "']'");
            }
            expect(token_kind::colon, "':'");
            expr_ref body = parse_formula(is_boolean);
            // Restore the enclosing type-variable scope.
            for (auto const& pr : saved) {
                if (pr.second) m_sorts.insert_or_assign(pr.first, pr.second);
                else m_sorts.erase(pr.first);
            }
            return body;
        }

        return parse_atomic_formula(is_boolean);
    }

    // Grammar: <tff_binary_formula>  ::= <tff_binary_nonassoc> | <tff_binary_assoc>
    //          <tff_binary_nonassoc> ::= <tff_unit_formula> <nonassoc_connective> <tff_unit_formula>
    //          <tff_binary_assoc>    ::= <tff_or_formula> | <tff_and_formula>
    //          <nonassoc_connective> ::= <=> | => | <= | <~> | ~<vline> | ~&
    //          <tff_or_formula>      ::= <tff_unit_formula> <vline> <tff_unit_formula>
    //                                  | <tff_or_formula> <vline> <tff_unit_formula>
    //          <tff_and_formula>     ::= <tff_unit_formula> & <tff_unit_formula>
    //                                  | <tff_and_formula> & <tff_unit_formula>
    //          Implements a Pratt-style (precedence climbing) parser for binary connectives.
    expr_ref parse_expr(unsigned min_prec, bool consume_at, bool is_boolean) {
        rec_guard g(*this);
        expr_ref e = parse_unary_formula(is_boolean);
        return parse_binary_rest(e, min_prec, consume_at);
    }

    // Precedence-climbing loop continued from an already-parsed left operand `e`.
    // Split out from parse_expr so callers that have consumed a leading unary unit
    // (e.g. a '~' immediately after '(') can resume binary-connective parsing.
    expr_ref parse_binary_rest(expr_ref e, unsigned min_prec, bool consume_at = true) {
        rec_guard g(*this);
        for (;;) {
            // Handle @ (function application) with highest precedence
            // But NOT when we're inside a lambda body that's an @ argument
            if (consume_at && !m_in_at_arg && is(token_kind::at_tok)) {
                next();
                expr_ref arg = parse_at_arg();
                sort* e_sort = e->get_sort();
                if (!m_array.is_array(e_sort)) {
                    // LHS doesn't have array sort — coerce it to Array(arg_sort, result_sort)
                    sort* arg_sort = arg->get_sort();
                    // If arg is Bool-sorted, result is likely Bool too (modal/connective application)
                    sort* result_sort = m.is_bool(arg_sort) ? m.mk_bool_sort() : m_univ;
                    sort* arr_sort = m_array.mk_array_sort(arg_sort, result_sort);
                    m_pinned_sorts.push_back(arr_sort);
                    e = coerce_arg(e, arr_sort);
                } else {
                    // Array but domain may not match arg sort — coerce arg
                    sort* dom = get_array_domain(e_sort, 0);
                    if (dom != arg->get_sort())
                        arg = coerce_arg(arg, dom);
                }
                e = expr_ref(m_array.mk_select(e, arg), m);
                continue;
            }
            char const* op_name = token_to_op_name();
            if (!op_name) break;
            auto it = m_ops.find(op_name);
            if (it == m_ops.end() || !it->second.is_infix) break;
            if (it->second.precedence < min_prec) break;
            next(); // consume the operator token
            unsigned next_prec = it->second.right_assoc ? it->second.precedence : it->second.precedence + 1;
            // Operands of every connective except '='/'!=' are Boolean; only equality
            // takes term operands. Derive the operand context from the operator rather
            // than inheriting is_boolean from the left operand. Otherwise, once a
            // term-valued equality literal (e.g. 'a = b') sets is_boolean to false, a
            // predicate atom later in the same clause ('a = b | q') would be parsed as a
            // term and boxed into '$box_U_to_Bool(q)', severing it from the Boolean
            // predicate 'q' used elsewhere and making refutable problems satisfiable.
            bool rhs_is_boolean = it->second.precedence != PREC_EQ;
            expr_ref rhs = parse_expr(next_prec, consume_at, rhs_is_boolean);
            expr_ref_vector args(m);
            args.push_back(e);
            args.push_back(rhs);
            e = it->second.builder(args);
        }
        return e;
    }

    // Grammar: <tff_atom_typing>    ::= <untyped_atom> : <tff_top_level_type>
    //          <thf_atom_typing>    ::= <untyped_atom> : <thf_top_level_type>
    //          <untyped_atom>       ::= <constant> | <system_constant>
    //          Declares a new constant or type with the given type signature.
    void parse_type_decl_formula() {
        unsigned lparen_count = 0;
        while (accept(token_kind::lparen)) ++lparen_count;
        std::string name = parse_name();
        expect(token_kind::colon, "':'");
        m_type_vars.clear();
        parsed_type t = parse_type_expr();
        while (lparen_count-- > 0)
            expect(token_kind::rparen, "')'");

        // Capture and tear down the type-variable scope introduced by a !> binder.
        // The type_var sorts live on in the stored signature; only the name->sort
        // bindings are removed so a later declaration reusing the same variable name
        // (e.g. Tv0) does not see this declaration's variables.
        ptr_vector<sort> tvars;
        for (auto const& kv : m_type_vars) {
            tvars.push_back(kv.second);
            m_sorts.erase(kv.first);
        }
        m_type_vars.clear();

        if (t.domain.empty() && is_ttype(t.range)) {
            // Sort declaration: give every declared type its own distinct uninterpreted
            // sort. Collapsing all declared $tType sorts onto a single m_univ is unsound:
            // a per-type constraint such as "![H:human]:H=jon" would then also constrain
            // unrelated sorts (e.g. cats), turning satisfiable axiom sets into a spurious
            // contradiction and reporting Theorem where the conjecture is CounterSatisfiable.
            if (m_sorts.find(name) == m_sorts.end()) {
                sort* s = m.mk_uninterpreted_sort(symbol(name));
                m_pinned_sorts.push_back(s);
                m_sorts.emplace(name, s);
            }
            // A prior *use* of the name (before its declaration) already created a fresh
            // sort via parse_defined_sort; keep that same sort so uses and the declaration
            // agree.
            return;
        }

        // A declaration whose result is $tType is a type constructor. If every argument
        // is itself a type ($tType), it is a parametric type constructor (e.g.
        // list: $tType > $tType, fun: ($tType*$tType) > $tType): register it so uses
        // "list(A)" build genuine parametric sorts. Only a constructor with a *value*
        // argument (e.g. fin: nat > $tType) is a dependent type family, which Z3 cannot
        // encode faithfully; flag those so verdicts are downgraded to GaveUp.
        if (t.range && is_ttype(t.range)) {
            bool all_type_args = true;
            for (sort* s : t.domain)
                if (!is_ttype(s)) { all_type_args = false; break; }
            if (all_type_args) {
                m_sort_ctors[name] = t.domain.size();
                return;
            }
        }

        // Monomorphize: replace any stray $tType in domain/range with m_univ (genuine
        // type variables are already mk_type_var sorts and are left intact).
        for (auto& s : t.domain) {
            if (is_ttype(s)) s = m_univ;
        }
        if (t.range && is_ttype(t.range)) {
            // A declaration "f: T.. > $tType" with a value argument is a value-indexed
            // type family (a dependent type constructor, e.g. "fin: nat > $tType"). Z3's
            // parametric polymorphism cannot faithfully encode dependent types: we
            // approximate "fin @ N" by a universe element, which is unsound (it can prove
            // a conjecture that is only CounterSatisfiable). Flag the problem so any
            // sat/unsat verdict is downgraded to GaveUp rather than reported as a
            // (possibly spurious) Theorem/CounterSatisfiable.
            m_has_dependent_type = true;
            t.range = m_univ;
        }

        m_typed_decls.insert_or_assign(mk_typed_key(name, t.domain.size()), std::make_pair(t.domain, t.range));
        if (!tvars.empty()) {
            m_decl_tvars[name] = tvars;
            m_poly_decl_arity[name] = t.domain.size();
        }
    }

    static bool file_exists(std::string const& f) {
        std::ifstream in(f);
        return !in.fail();
    }

    static bool is_absolute_path(std::string const& name) {
        return !name.empty() &&
            (name[0] == '/' ||
             (name.size() >= 2 && std::isalpha(static_cast<unsigned char>(name[0])) && name[1] == ':'));
    }

    std::string dirname(std::string const& f) const {
        size_t idx = f.find_last_of("/\\");
        return idx == std::string::npos ? "." : f.substr(0, idx);
    }

    static std::string normalize_path(std::string path) {
#ifdef _WIN32
        for (auto& c : path)
            if (c == '/') c = '\\';
#endif
        return path;
    }

    std::string resolve_include(std::string const& curr_file, std::string const& name) const {
        if (is_absolute_path(name))
            return normalize_path(name);
        // Try relative to current file's directory
        std::string local = normalize_path(dirname(curr_file) + "/" + name);
        if (file_exists(local)) return local;
        // Try the tptp.root parameter (standard TPTP convention): includes such as
        // "Axioms/MAT001^0.ax" are resolved relative to the TPTP root directory named
        // by the parameter. This is required when a problem is run from a directory that
        // does not contain the Axioms/ tree (e.g. an isolated benchmark harness workspace).
        std::string root = tptp().root().str();
        if (!root.empty()) {
            std::string env = normalize_path(root + "/" + name);
            if (file_exists(env)) return env;
        }
        // Walk up ancestor directories of the current file. TPTP include paths are
        // relative to the TPTP root directory (e.g. "Axioms/BOO001-0.ax"), while the
        // problem file typically lives in a subdirectory such as "Problems/BOO/".
        std::string dir = dirname(curr_file);
        for (;;) {
            size_t idx = dir.find_last_of("/\\");
            if (idx == std::string::npos) break;
            dir = dir.substr(0, idx);
            if (dir.empty()) break;
            std::string candidate = normalize_path(dir + "/" + name);
            if (file_exists(candidate)) return candidate;
        }
        // Try relative to current working directory (common when running from TPTP root)
        std::string cwd_relative = normalize_path(name);
        if (file_exists(cwd_relative)) return cwd_relative;
        return local;
    }

    // Grammar: <include> ::= include(<file_name><formula_selection>).
    //          <formula_selection> ::= ,[<name_list>] | ,all | <null>
    void parse_include(std::string const& curr_file, name_set const* selection) {
        expect(token_kind::lparen, "'('");
        std::string file = parse_name();
        name_set names;
        name_set const* selected = selection;
        if (accept(token_kind::comma)) {
            if (is(token_kind::id) && m_curr.text == "all") {
                next();
            }
            else {
                expect(token_kind::lbrack, "'['");
                if (!is(token_kind::rbrack)) {
                    do {
                        std::string name = parse_name();
                        // Nested includes may narrow, but not widen, the caller's selection.
                        if (!selection || selection->contains(name))
                            names.insert(name);
                    } while (accept(token_kind::comma));
                }
                expect(token_kind::rbrack, "']'");
                selected = &names;
            }
        }
        expect(token_kind::rparen, "')'");
        expect(token_kind::dot, "'.'");
        parse_file(resolve_include(curr_file, file), selected);
    }

    // Grammar: <annotated_formula>  ::= <tff_annotated> | <thf_annotated> | <fof_annotated> | <cnf_annotated>
    //          <tff_annotated>      ::= tff(<name>,<formula_role>,<tff_formula><annotations>).
    //          <thf_annotated>      ::= thf(<name>,<formula_role>,<thf_formula><annotations>).
    //          <formula_role>       ::= axiom | hypothesis | definition | assumption | lemma |
    //                                   theorem | corollary | conjecture | negated_conjecture |
    //                                   plain | type | ...
    //          <annotations>        ::= ,<source><optional_info> | <null>
    void parse_annotated(name_set const* selection) {
        expect(token_kind::lparen, "'('");
        std::string formula_name = parse_name();
        expect(token_kind::comma, "','");
        std::string role = to_lower(parse_name());
        expect(token_kind::comma, "','");

        if (role != "type" && selection && !selection->contains(formula_name)) {
            skip_annotations_until_rparen();
        }
        else if (role == "type") {
            try {
                parse_type_decl_formula();
            } catch (std::exception const& ex) {
                // A type declaration that is too deeply nested to parse within the
                // stack budget (recursion guard) or otherwise malformed: drop it and
                // resync. Dropping a type declaration is counted so a later "sat"
                // verdict is downgraded to GaveUp rather than reported as a certified
                // model (uses of the undeclared symbol would themselves be dropped).
                ++m_dropped_formulas;
                std::ostringstream oss;
                oss << "skipping type declaration '" << formula_name << "' due to: " << ex.what();
                warning_msg(oss.str().c_str());
                while (!is(token_kind::eof_tok) && !is(token_kind::dot))
                    next();
                if (is(token_kind::dot)) next();
                return;
            }
        }
        else if (role == "logic") {
            // Modal logic declarations ($modal == [...]) — skip the formula body
            skip_annotations_until_rparen();
            warning_msg("non-classical logics are not supported");
            ++m_dropped_formulas;
        }
        else {
            try {
                implicit_var_scope implicit_scope;
                scoped_implicit_vars scoped(*this, implicit_scope);
                expr_ref f = parse_formula(true);
                if (!implicit_scope.order.empty()) {
                    f = mk_quantifier(true, implicit_scope.order, f);
                }
                // Coerce to Bool if needed (HO encoding may produce U-sorted formulas)
                if (!m.is_bool(f))
                    f = ensure_bool(f);
                if (role == "conjecture") {
                    m_has_conjecture = true;
                    f = m.mk_not(f);
                }
                SASSERT(is_well_sorted(m, f));
                m_goal_info->add(f, role == "conjecture");
                m_cmd.assert_expr(f);
            } catch (z3_exception const& ex) {
                // Sort mismatch or other semantic error in this formula — skip it.
                // A dropped axiom/definition removes constraints from the problem, so a
                // subsequent "sat" verdict is unsound: it may only hold because the
                // dropped formula was missing. The count is used to downgrade a sat
                // result to GaveUp rather than report a spurious CounterSatisfiable.
                ++m_dropped_formulas;
                std::ostringstream oss;
                oss << "skipping formula '" << formula_name << "' due to: " << ex.what();
                warning_msg(oss.str().c_str());
                // Skip to '.' to resync the parser for the next annotated formula
                while (!is(token_kind::eof_tok) && !is(token_kind::dot))
                    next();
                if (is(token_kind::dot)) next();
                return;
            } catch (std::exception const& ex) {
                ++m_dropped_formulas;
                std::ostringstream oss;
                oss << "skipping formula '" << formula_name << "' (role " << role << ") due to: " << ex.what() << "\n";
                warning_msg(oss.str().c_str());
                while (!is(token_kind::eof_tok) && !is(token_kind::dot))
                    next();
                if (is(token_kind::dot))
                    next();
                return;
            }
        }

        if (accept(token_kind::comma)) {
            skip_annotations_until_rparen();
        }
        expect(token_kind::rparen, "')'");
        expect(token_kind::dot, "'.'");
    }

    // Grammar: <TPTP_file>    ::= <TPTP_input>*
    //          <TPTP_input>   ::= <annotated_formula> | <include>
    //          Dispatches to parse_annotated() or parse_include() based on keyword.
    void parse_toplevel(std::string const& current_file, name_set const* selection) {
        while (!is(token_kind::eof_tok)) {
            std::string kw = to_lower(parse_name());
            if (kw == "include") {
                parse_include(current_file, selection);
            }
            else if (kw == "fof" || kw == "cnf" || kw == "tff" || kw == "thf") {
                parse_annotated(selection);
            }
            else {
                std::ostringstream out;
                out << "unsupported TPTP unit '" << kw << "' at " << loc();
                throw parse_error(out.str());
            }
        }
    }

public:
    tptp_parser(cmd_context& cmd):
        m_cmd(cmd),
        m(m_cmd.m()),
        m_arith(m),
        m_array(m),
        m_univ(m.mk_uninterpreted_sort(symbol("U"))),
        m_pinned_sorts(m),
        m_pinned_decls(m),
        m_pinned_exprs(m) {
        m_pinned_sorts.push_back(m_univ);
        sort* tType = m.mk_uninterpreted_sort(symbol("$tType"));
        m_pinned_sorts.push_back(tType);
        m_sorts.emplace("$tType", tType);
        m_sorts.emplace("$i", m_univ);
        m_sorts.emplace("$o", m.mk_bool_sort());
        m_sorts.emplace("$int", m_arith.mk_int());
        m_sorts.emplace("$rat", m_arith.mk_real());
        m_sorts.emplace("$real", m_arith.mk_real());
        init_op_table();
    }

    void init_op_table() {
        // Prefix arithmetic predicates (is_infix=false, precedence=0)
        m_ops["$less"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$less");
            auto [a, b] = coerce_arith2(args);
            return expr_ref(m_arith.mk_lt(a, b), m);
        }};
        m_ops["$lesseq"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$lesseq");
            auto [a, b] = coerce_arith2(args);
            return expr_ref(m_arith.mk_le(a, b), m);
        }};
        m_ops["$greater"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$greater");
            auto [a, b] = coerce_arith2(args);
            return expr_ref(m_arith.mk_gt(a, b), m);
        }};
        m_ops["$greatereq"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$greatereq");
            auto [a, b] = coerce_arith2(args);
            return expr_ref(m_arith.mk_ge(a, b), m);
        }};
        m_ops["$uminus"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$uminus");
            return expr_ref(m_arith.mk_uminus(args[0]), m);
        }};
        m_ops["$sum"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$sum");
            auto [a, b] = coerce_arith2(args);
            return expr_ref(m_arith.mk_add(a, b), m);
        }};
        m_ops["$plus"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$plus");
            auto [a, b] = coerce_arith2(args);
            return expr_ref(m_arith.mk_add(a, b), m);
        }};
        m_ops["$difference"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$difference");
            auto [a, b] = coerce_arith2(args);
            return expr_ref(m_arith.mk_sub(a, b), m);
        }};
        m_ops["$product"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$product");
            auto [a, b] = coerce_arith2(args);
            return expr_ref(m_arith.mk_mul(a, b), m);
        }};
        m_ops["$quotient"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$quotient");
            return mk_quotient(args);
        }};
        m_ops["$quotient_e"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$quotient_e");
            return mk_quotient(args);
        }};
        m_ops["$quotient_t"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$quotient_t");
            return mk_quotient(args);
        }};
        m_ops["$quotient_f"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$quotient_f");
            return mk_quotient(args);
        }};
        m_ops["$remainder_e"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$remainder_e");
            return expr_ref(m_arith.mk_mod(args[0], args[1]), m);
        }};
        m_ops["$remainder_t"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$remainder_t");
            return expr_ref(m_arith.mk_mod(args[0], args[1]), m);
        }};
        m_ops["$remainder_f"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 2, "$remainder_f");
            return expr_ref(m_arith.mk_mod(args[0], args[1]), m);
        }};
        m_ops["$floor"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$floor");
            expr_ref a(args[0], m);
            if (m_arith.is_int(a)) return a;
            return expr_ref(m_arith.mk_to_int(a), m);
        }};
        m_ops["$ceiling"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$ceiling");
            expr_ref a(args[0], m);
            if (m_arith.is_int(a)) return a;
            // ceiling(x) = -floor(-x)
            return expr_ref(m_arith.mk_uminus(m_arith.mk_to_int(m_arith.mk_uminus(a))), m);
        }};
        m_ops["$truncate"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$truncate");
            expr_ref a(args[0], m);
            if (m_arith.is_int(a)) return a;
            // truncate(x) = if x >= 0 then floor(x) else ceiling(x)
            expr_ref zero(m_arith.mk_real(0), m);
            expr_ref fl(m_arith.mk_to_int(a), m);
            expr_ref neg_fl(m_arith.mk_uminus(m_arith.mk_to_int(m_arith.mk_uminus(a))), m);
            return expr_ref(m.mk_ite(m_arith.mk_ge(a, zero), fl, neg_fl), m);
        }};
        m_ops["$round"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$round");
            expr_ref a(args[0], m);
            if (m_arith.is_int(a)) return a;
            // round to nearest even
            expr_ref i(m_arith.mk_to_int(a), m);
            expr_ref real_i(m_arith.mk_to_real(i), m);
            expr_ref half(m_arith.mk_add(real_i, m_arith.mk_numeral(rational(1, 2), false)), m);
            expr_ref i1(m_arith.mk_add(i, m_arith.mk_int(1)), m);
            expr_ref remainder(m_arith.mk_mod(i, m_arith.mk_int(2)), m);
            expr_ref is_even(m.mk_eq(remainder, m_arith.mk_int(0)), m);
            expr_ref above_half(m_arith.mk_gt(a, half), m);
            expr_ref at_half(m.mk_eq(a, half), m);
            expr_ref nearest_even(m.mk_ite(is_even, i, i1), m);
            expr_ref round_down(m.mk_ite(at_half, nearest_even, i), m);
            return expr_ref(m.mk_ite(above_half, i1, round_down), m);
        }};
        m_ops["$to_int"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$to_int");
            expr_ref a(args[0], m);
            if (m_arith.is_int(a)) return a;
            return expr_ref(m_arith.mk_to_int(a), m);
        }};
        m_ops["$to_real"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$to_real");
            expr_ref a(args[0], m);
            if (m_arith.is_real(a)) return a;
            return expr_ref(m_arith.mk_to_real(a), m);
        }};
        m_ops["$to_rat"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$to_rat");
            expr_ref a(args[0], m);
            if (m_arith.is_real(a)) return a;
            return expr_ref(m_arith.mk_to_real(a), m);
        }};
        m_ops["$is_int"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$is_int");
            return expr_ref(m_arith.mk_is_int(args[0]), m);
        }};
        m_ops["$is_rat"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$is_rat");
            expr_ref a(args[0], m);
            return mk_is_rat(a);
        }};
        m_ops["$distinct"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            if (args.size() == 2) return expr_ref(m.mk_not(m.mk_eq(args[0], args[1])), m);
            return expr_ref(m.mk_distinct(args.size(), args.data()), m);
        }};
        m_ops["$ite"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 3, "$ite");
            expr_ref cond(args[0], m), t(args[1], m), f(args[2], m);
            if (!m.is_bool(cond))
                throw parse_error("$ite expects Bool condition as first argument");
            return expr_ref(m.mk_ite(cond, t, f), m);
        }};
        m_ops["$abs"] = { false, 0, false, [&](expr_ref_vector const& args) -> expr_ref {
            check_arith_arity(args, 1, "$abs");
            expr_ref a(args[0], m);
            if (!m_arith.is_int_real(a))
                throw parse_error("$abs expects arithmetic argument");
            expr_ref zero(m_arith.is_int(a) ? m_arith.mk_int(0) : m_arith.mk_numeral(rational(0), false), m);
            expr_ref nonnegative(m_arith.mk_ge(a, zero), m);
            return expr_ref(m.mk_ite(nonnegative, a, expr_ref(m_arith.mk_uminus(a), m)), m);
        }};
        m_ops["$true"] = { false, 0, false, [&](expr_ref_vector const&) -> expr_ref {
            return expr_ref(m.mk_true(), m);
        }};
        m_ops["$false"] = { false, 0, false, [&](expr_ref_vector const&) -> expr_ref {
            return expr_ref(m.mk_false(), m);
        }};

        // Infix logical operators (token-based, matched by token_to_op_name)
        m_ops["<=>"] = { true, PREC_IFF, false, [&](expr_ref_vector const& args) -> expr_ref {
            expr_ref lhs = ensure_bool(args[0]);
            expr_ref rhs = ensure_bool(args[1]);
            return expr_ref(m.mk_iff(lhs, rhs), m);
        }};
        m_ops["<~>"] = { true, PREC_IFF, false, [&](expr_ref_vector const& args) -> expr_ref {
            expr_ref lhs = ensure_bool(args[0]);
            expr_ref rhs = ensure_bool(args[1]);
            return expr_ref(m.mk_not(m.mk_iff(lhs, rhs)), m);
        }};
        m_ops["=>"] = { true, PREC_IMPLIES, true, [&](expr_ref_vector const& args) -> expr_ref {
            expr_ref lhs = ensure_bool(args[0]);
            expr_ref rhs = ensure_bool(args[1]);
            return expr_ref(m.mk_implies(lhs, rhs), m);
        }};
        m_ops["<="] = { true, PREC_IMPLIES, false, [&](expr_ref_vector const& args) -> expr_ref {
            expr_ref lhs = ensure_bool(args[1]);
            expr_ref rhs = ensure_bool(args[0]);
            return expr_ref(m.mk_implies(lhs, rhs), m);
        }};
        m_ops["|"] = { true, PREC_OR, false, [&](expr_ref_vector const& args) -> expr_ref {
            expr_ref lhs = ensure_bool(args[0]);
            expr_ref rhs = ensure_bool(args[1]);
            return expr_ref(m.mk_or(lhs, rhs), m);
        }};
        m_ops["~|"] = { true, PREC_OR, false, [&](expr_ref_vector const& args) -> expr_ref {
            expr_ref lhs = ensure_bool(args[0]);
            expr_ref rhs = ensure_bool(args[1]);
            return expr_ref(m.mk_not(m.mk_or(lhs, rhs)), m);
        }};
        m_ops["&"] = { true, PREC_AND, false, [&](expr_ref_vector const& args) -> expr_ref {
            expr_ref lhs = ensure_bool(args[0]);
            expr_ref rhs = ensure_bool(args[1]);
            return expr_ref(m.mk_and(lhs, rhs), m);
        }};
        m_ops["~&"] = { true, PREC_AND, false, [&](expr_ref_vector const& args) -> expr_ref {
            expr_ref lhs = ensure_bool(args[0]);
            expr_ref rhs = ensure_bool(args[1]);
            return expr_ref(m.mk_not(m.mk_and(lhs, rhs)), m);
        }};
        m_ops["="] = { true, PREC_EQ, false, [&](expr_ref_vector const& args) -> expr_ref {
            expr_ref lhs(args[0], m);
            expr_ref rhs(args[1], m);
            lhs = coerce_eq(lhs, rhs);
            return expr_ref(m.mk_eq(lhs, rhs), m);
        }};
        m_ops["!="] = { true, PREC_EQ, false, [&](expr_ref_vector const& args) -> expr_ref {
            expr_ref lhs(args[0], m);
            expr_ref rhs(args[1], m);
            lhs = coerce_eq(lhs, rhs);
            return expr_ref(m.mk_not(m.mk_eq(lhs, rhs)), m);
        }};
    }

    // Record a double-quoted string constant as a TPTP distinct object (deduplicated by name).
    void register_distinct_object(std::string const& name, expr* c) {
        if (m_distinct_objects.emplace(name, c).second)
            m_pinned_exprs.push_back(c);
    }

    void parse_input(std::istream& in, std::string const& current_file, name_set const* selection = nullptr) {
        std::error_code ec;
        auto canonical = std::filesystem::weakly_canonical(current_file, ec);
        std::string path = (ec ? std::filesystem::path(current_file).lexically_normal() : canonical).string();
        auto completed = m_completed_files.find(path);
        if (completed != m_completed_files.end()) {
            for (auto const& names : completed->second)
                if (selection ? names && *names == *selection : !names)
                    return;
        }
        if (!m_active_files.insert(path).second)
            return;
        // Break cycles independently of selection; completed requests are cached separately.
        struct file_scope {
            name_set& files;
            std::string const& path;
            ~file_scope() { files.erase(path); }
        } scope{m_active_files, path};

        // Save parser state so that included files don't clobber the caller's lexer.
        std::string saved_input = std::move(m_input);
        std::unique_ptr<lexer> saved_lex = std::move(m_lex);
        token saved_curr = m_curr;

        std::ostringstream buf;
        buf << in.rdbuf();
        m_input = buf.str();
        if (!selection)
            extract_expected_status(m_input);
        m_lex = std::make_unique<lexer>(m_input);
        next();
        parse_toplevel(current_file, selection);

        // Restore caller's parser state.
        m_input = std::move(saved_input);
        m_lex = std::move(saved_lex);
        m_curr = saved_curr;
        m_completed_files[path].push_back(selection ? std::optional<name_set>(*selection) : std::nullopt);
    }

    void parse_file(std::string const& filename, name_set const* selection) {
        std::ifstream in(filename);
        if (in.fail()) {
            std::ostringstream out;
            out << "failed to open file '" << filename << "'";
            throw parse_error(out.str());
        }
        parse_input(in, filename, selection);
    }

    void parse_stream(std::istream& in) {
        parse_input(in, ".");
    }

    bool has_conjecture() const { return m_has_conjecture; }
    std::shared_ptr<tptp_goal_info> goal_info() const { return m_goal_info; }

    // TPTP double-quoted strings ("...") denote pairwise distinct domain elements.
    // Assert a single global distinctness constraint over all collected distinct objects
    // so that e.g. "Apple" != "Microsoft" is recognized as a theorem.
    void assert_distinct_objects() {
        if (m_distinct_objects.size() < 2) return;
        expr_ref_vector objs(m);
        for (auto const& kv : m_distinct_objects)
            objs.push_back(kv.second);
        m_cmd.assert_expr(expr_ref(m.mk_distinct(objs.size(), objs.data()), m));
    }

    // Number of axioms/definitions that were dropped during parsing because the
    // higher-order encoding could not type-check them. When non-zero, a "sat"
    // verdict cannot be trusted (the missing constraints may be exactly what
    // makes the problem unsatisfiable).
    unsigned dropped_formulas() const { return m_dropped_formulas; }

    // True if the problem declares a value-indexed type family ("T > $tType"), a
    // dependent type that our polymorphic encoding cannot represent soundly.
    bool has_dependent_type() const { return m_has_dependent_type; }

    // True if the problem contains a value-level quantifier over $tType (either
    // "![A: $tType] : ..." or "!>[A: $tType] : ..."). Our encoding instantiates
    // such axioms lazily (on demand, for types encountered during search) rather
    // than truly universally, so any sat/unsat verdict is not certified.
    bool has_type_quantifier() const { return m_has_type_quantifier; }

    std::string const& expected_status() const { return m_expected_status; }

    // Scan TPTP comments for an SZS/Status annotation, e.g.
    //   % Status   : Unsatisfiable
    //   % SZS status Theorem
    // Only the first annotation found (the top-level file's) is recorded.
    void extract_expected_status(std::string const& text) {
        if (!m_expected_status.empty())
            return;
        std::istringstream in(text);
        std::string line;
        while (std::getline(in, line)) {
            // TPTP comment lines start with '%'.
            size_t i = line.find_first_not_of(" \t");
            if (i == std::string::npos || line[i] != '%')
                continue;
            ++i; // skip '%'
            // Skip leading '%' and spaces.
            i = line.find_first_not_of("% \t", i);
            if (i == std::string::npos)
                continue;
            std::string rest = line.substr(i);
            std::string status;
            // Form 1: "SZS status <Word>"
            if (rest.compare(0, 4, "SZS ") == 0) {
                size_t p = rest.find("status");
                if (p == std::string::npos)
                    continue;
                p += 6; // length of "status"
                status = next_status_word(rest, p);
            }
            // Form 2: "Status : <Word>" / "Status   : <Word>"
            else if (rest.compare(0, 6, "Status") == 0) {
                size_t p = rest.find(':', 6);
                if (p == std::string::npos)
                    continue;
                status = next_status_word(rest, p + 1);
            }
            if (!status.empty()) {
                m_expected_status = status;
                return;
            }
        }
    }

    static std::string next_status_word(std::string const& s, size_t p) {
        size_t a = s.find_first_not_of(" \t", p);
        if (a == std::string::npos)
            return "";
        size_t b = a;
        while (b < s.size() && (isalnum((unsigned char)s[b]) || s[b] == '_'))
            ++b;
        return s.substr(a, b - a);
    }
};

expr_ref tptp_parser::parse_term() {
    rec_guard g(*this);
    expr_ref e = parse_term_primary();
    if (!is(token_kind::at_tok)) return e;
    // @ corresponds to array select (function application)
    while (accept(token_kind::at_tok)) {
        expr_ref arg = parse_at_arg();
        sort* e_sort = e->get_sort();
        if (!m_array.is_array(e_sort)) {
            sort* arg_sort = arg->get_sort();
            sort* arr_sort = m_array.mk_array_sort(arg_sort, m_univ);
            m_pinned_sorts.push_back(arr_sort);
            e = coerce_arg(e, arr_sort);
        } else {
            sort* dom = get_array_domain(e_sort, 0);
            if (dom != arg->get_sort())
                arg = coerce_arg(arg, dom);
        }
        e = expr_ref(m_array.mk_select(e, arg), m);
    }
    return e;
}

expr_ref tptp_parser::parse_formula(bool is_boolean) {
    rec_guard g(*this);
    return parse_expr(PREC_IFF, true, is_boolean);
}

}

// Classify an SZS status into the coarse verdict used for cross-checking.
//   unsat: a refutation/proof exists (Theorem, Unsatisfiable, ContradictoryAxioms, ...)
//   sat:   a model exists (Satisfiable, CounterSatisfiable, ...)
//   other: no comparable verdict (Open, Unknown, Timeout, GaveUp, empty, ...)
enum class szs_verdict { unsat, sat, other };

static szs_verdict classify_szs(std::string const& s) {
    if (s == "Theorem" || s == "Unsatisfiable" || s == "ContradictoryAxioms" || s == "Unsat")
        return szs_verdict::unsat;
    if (s == "Satisfiable" || s == "CounterSatisfiable" || s == "CounterTheorem" || s == "Sat")
        return szs_verdict::sat;
    return szs_verdict::other;
}

// Emit the SZS status produced by z3. If the input carries an annotated status
// that contradicts the produced verdict, prepend "BUG" to flag the mismatch.
static void report_szs_status(char const* produced, std::string const& expected) {
    szs_verdict pv = classify_szs(produced);
    szs_verdict ev = classify_szs(expected);
    bool is_bug = !expected.empty() &&
                  (pv == szs_verdict::unsat || pv == szs_verdict::sat) &&
                  (ev == szs_verdict::unsat || ev == szs_verdict::sat) &&
                  pv != ev;
    if (is_bug)
        std::cout << "% SZS status BUG " << produced << " (expected " << expected << ")\n";
    else
        std::cout << "% SZS status " << produced << "\n";
}

namespace {
struct tptp_lambda_rewriter_cfg : public default_rewriter_cfg {
    ast_manager& m;
    array_util a;
    bool m_choice;
    // Instances are only added in a final pass, after the eliminations above
    // have reached their fixpoint, so they cannot hide definitions.
    bool m_add_instances = false;

    tptp_lambda_rewriter_cfg(ast_manager& m, bool choice) : m(m), a(m), m_choice(choice) {}
    bool pre_visit(expr* e) { return has_quantifiers(e); }
    bool rewrite_patterns() const { return false; }

    // Quantifiers that are existential in effect and reachable through
    // Boolean connectives and quantifiers only: preprocessing Skolemizes them.
    obj_hashtable<quantifier> m_skolemized;
    expr_mark m_pos_seen, m_neg_seen;

    void mark_skolemized(expr* f) {
        m_skolemized.reset();
        m_pos_seen.reset();
        m_neg_seen.reset();
        ptr_vector<expr> todo;
        svector<bool> pols;
        todo.push_back(f);
        pols.push_back(true);
        while (!todo.empty()) {
            expr* e = todo.back();
            bool pos = pols.back();
            todo.pop_back();
            pols.pop_back();
            expr_mark& seen = pos ? m_pos_seen : m_neg_seen;
            if (seen.is_marked(e))
                continue;
            seen.mark(e, true);
            expr *x, *y;
            auto push = [&](expr* t, bool p) { todo.push_back(t); pols.push_back(p); };
            if (m.is_not(e, x))
                push(x, !pos);
            else if (m.is_implies(e, x, y)) {
                push(x, !pos);
                push(y, pos);
            }
            else if (m.is_and(e) || m.is_or(e)) {
                for (expr* arg : *to_app(e))
                    push(arg, pos);
            }
            else if (is_quantifier(e) && !is_lambda(e)) {
                if (is_exists(e) == pos)
                    m_skolemized.insert(to_quantifier(e));
                push(to_quantifier(e)->get_expr(), pos);
            }
        }
    }

    bool eliminate_defined_lambda(quantifier* q, expr* body, expr_ref& result) {
        bool universal = is_forall(q);
        if (universal ? !m.is_or(body) : !m.is_and(body))
            return false;
        auto is_bound = [&](expr* e) {
            return is_var(e) && to_var(e)->get_idx() < q->get_num_decls() && a.is_array(e);
        };
        auto substitute_definition = [&](expr* lhs, expr* rhs) {
            expr_free_vars vars;
            vars(rhs);
            if (lhs->get_sort() != rhs->get_sort() || vars.contains(to_var(lhs)->get_idx()))
                return false;
            expr_safe_replace subst(m);
            subst.insert(lhs, rhs);
            expr_ref instance(m);
            subst(body, instance);
            // Keep the binder until the theory rewriter removes it, preserving
            // the indices of other variables in the meantime.
            result = m.update_quantifier(q, 0, nullptr, 0, nullptr, instance);
            return true;
        };
        auto try_definition = [&](expr* eq) {
            expr *lhs, *rhs;
            if (!m.is_eq(eq, lhs, rhs))
                return false;
            if (is_bound(rhs))
                std::swap(lhs, rhs);
            return is_bound(lhs) && is_lambda(rhs) && substitute_definition(lhs, rhs);
        };
        auto try_pointwise = [&](expr* e) {
            if (!is_forall(e))
                return false;
            auto* all = to_quantifier(e);
            unsigned arity = all->get_num_decls();
            if (arity > 4)
                return false;
            expr* eq = all->get_expr();
            expr *lhs, *rhs, *inner;
            bool negated = m.is_not(eq, inner);
            if (!m.is_eq(negated ? inner : eq, lhs, rhs) || (negated && !m.is_bool(lhs)))
                return false;
            auto match = [&](expr* application, expr* value) {
                for (unsigned i = 0; i < arity; ++i) {
                    if (!a.is_select(application) || to_app(application)->get_num_args() != 2)
                        return false;
                    expr* argument = to_app(application)->get_arg(1);
                    if (!is_var(argument) || to_var(argument)->get_idx() != i)
                        return false;
                    application = to_app(application)->get_arg(0);
                }
                if (!is_var(application) || to_var(application)->get_idx() < arity)
                    return false;
                unsigned index = to_var(application)->get_idx() - arity;
                if (index >= q->get_num_decls())
                    return false;
                expr_ref function(m.mk_var(index, application->get_sort()), m);
                expr_ref definition(negated ? m.mk_not(value) : value, m);
                for (unsigned i = arity; i-- > 0;) {
                    sort* domain = all->get_decl_sort(i);
                    symbol name = all->get_decl_name(i);
                    definition = m.mk_lambda(1, &domain, &name, definition);
                }
                return substitute_definition(function, definition);
            };
            return match(lhs, rhs) || match(rhs, lhs);
        };
        auto try_nested = [&](expr* literal) {
            if (!is_exists(literal))
                return false;
            auto* inner = to_quantifier(literal);
            unsigned offset = inner->get_num_decls();
            auto is_outer_function = [&](expr* e) {
                if (!is_var(e) || !a.is_array(e))
                    return false;
                unsigned index = to_var(e)->get_idx();
                return index >= offset && index - offset < q->get_num_decls();
            };
            auto match = [&](expr* eq) {
                expr *lhs, *rhs;
                if (!m.is_eq(eq, lhs, rhs))
                    return false;
                if (is_outer_function(rhs))
                    std::swap(lhs, rhs);
                if (!is_outer_function(lhs) || !is_lambda(rhs) ||
                    expr_free_vars(rhs).contains(to_var(lhs)->get_idx()))
                    return false;

                // Bring the siblings under the inner existential before
                // substituting a definition that may refer to its variables.
                var_shifter shift(m);
                expr_ref_vector conjuncts(m);
                for (expr* conjunct : *to_app(body)) {
                    if (conjunct == literal)
                        conjuncts.push_back(inner->get_expr());
                    else {
                        expr_ref lifted(m);
                        shift(conjunct, offset, lifted);
                        conjuncts.push_back(lifted);
                    }
                }
                expr_ref instance(m.mk_and(conjuncts), m);
                expr_safe_replace subst(m);
                subst.apply_substitution(lhs, rhs, instance);
                instance = m.update_quantifier(inner, 0, nullptr, 0, nullptr, instance);
                result = m.update_quantifier(q, 0, nullptr, 0, nullptr, instance);
                return true;
            };
            expr* constraint = inner->get_expr();
            if (!m.is_and(constraint))
                return match(constraint);
            for (expr* conjunct : *to_app(constraint))
                if (match(conjunct))
                    return true;
            return false;
        };
        for (expr* literal : *to_app(body)) {
            if (!universal) {
                if (try_definition(literal) || try_pointwise(literal) || try_nested(literal))
                    return true;
                continue;
            }
            expr* guard;
            if (!m.is_not(literal, guard))
                continue;
            if (try_definition(guard))
                return true;
            if (m.is_and(guard))
                for (expr* conjunct : *to_app(guard))
                    if (try_definition(conjunct))
                        return true;
        }
        return false;
    }

    bool relation_args(expr* e, unsigned head, expr*& x, expr*& y) {
        if (!a.is_select(e) || to_app(e)->get_num_args() != 2)
            return false;
        expr* partial = to_app(e)->get_arg(0);
        if (!a.is_select(partial) || to_app(partial)->get_num_args() != 2)
            return false;
        expr* r = to_app(partial)->get_arg(0);
        if (!is_var(r) || to_var(r)->get_idx() != head)
            return false;
        x = to_app(partial)->get_arg(1);
        y = to_app(e)->get_arg(1);
        return true;
    }

    bool equality_without_predicate(quantifier* q, unsigned predicate, expr* x, expr* y, expr_ref& result) {
        expr_free_vars vars;
        vars.accumulate(x);
        vars.accumulate(y);
        if (vars.contains(predicate))
            return false;
        if (q->get_num_decls() > 1) {
            // Leave indices unchanged until the theory rewriter drops the unused binder.
            expr_ref body(m.mk_eq(x, y), m);
            if (is_exists(q))
                body = m.mk_not(body);
            result = m.update_quantifier(q, 0, nullptr, 0, nullptr, body);
            return true;
        }
        inv_var_shifter shift(m);
        expr_ref lhs(m), rhs(m);
        shift(x, 1, lhs);
        shift(y, 1, rhs);
        result = m.mk_eq(lhs, rhs);
        if (is_exists(q))
            result = m.mk_not(result);
        return true;
    }

    expr* predicate_arg(expr* e, expr*& p) {
        if (!a.is_select(e) || to_app(e)->get_num_args() != 2)
            return nullptr;
        p = to_app(e)->get_arg(0);
        return is_var(p) ? to_app(e)->get_arg(1) : nullptr;
    }

    bool eliminate_subset_witness(quantifier* q, expr* body, expr_ref& result) {
        if (!is_exists(q) || q->get_num_decls() != 1 || !m.is_and(body) ||
            to_app(body)->get_num_args() != 2)
            return false;
        app* conjunction = to_app(body);
        for (unsigned i = 0; i < 2; ++i) {
            expr* constraint = conjunction->get_arg(i);
            if (!is_forall(constraint))
                continue;
            expr* head;
            expr* point = predicate_arg(conjunction->get_arg(1 - i), head);
            if (!point || to_var(head)->get_idx() != 0 || !m.is_bool(conjunction->get_arg(1 - i)) ||
                expr_free_vars(point).contains(0))
                continue;
            quantifier* all = to_quantifier(constraint);
            if (all->get_num_decls() != 1)
                continue;
            expr* clause = all->get_expr();
            if (!m.is_or(clause) || to_app(clause)->get_num_args() != 2)
                continue;
            app* disjunction = to_app(clause);
            for (unsigned j = 0; j < 2; ++j) {
                expr* literal;
                if (!m.is_not(disjunction->get_arg(j), literal))
                    continue;
                expr* argument = predicate_arg(literal, head);
                expr* upper = disjunction->get_arg(1 - j);
                if (!argument || !is_var(argument) || to_var(argument)->get_idx() != 0 ||
                    to_var(head)->get_idx() != 1 || expr_free_vars(upper).contains(1))
                    continue;
                // The upper bound itself is a witness whenever it contains point.
                sort* domain = all->get_decl_sort(0);
                symbol name = all->get_decl_name(0);
                expr_ref witness(m.mk_lambda(1, &domain, &name, upper), m);
                expr_ref membership(a.mk_select(witness, point), m);
                inv_var_shifter shift(m);
                shift(membership, 1, result);
                return true;
            }
        }
        return false;
    }

    bool eliminate_nonempty_predicate(quantifier* q, expr* body, expr_ref& result) {
        if (!is_exists(q) || q->get_num_decls() != 1 || !m.is_and(body) ||
            to_app(body)->get_num_args() != 2)
            return false;
        app* conjunction = to_app(body);
        for (unsigned i = 0; i < 2; ++i) {
            expr* bound = conjunction->get_arg(i);
            expr* requirement = conjunction->get_arg(1 - i);
            if (!is_forall(bound) || to_quantifier(bound)->get_num_decls() != 1)
                continue;
            expr* guard = nullptr;
            if (m.is_or(requirement) && to_app(requirement)->get_num_args() == 2) {
                app* disjunction = to_app(requirement);
                unsigned j = is_exists(disjunction->get_arg(0)) ? 0 : 1;
                requirement = disjunction->get_arg(j);
                guard = disjunction->get_arg(1 - j);
            }
            if (!is_exists(requirement) || (guard && expr_free_vars(guard).contains(0)))
                continue;
            quantifier* some = to_quantifier(requirement);
            expr* head;
            expr* point = predicate_arg(some->get_expr(), head);
            if (some->get_num_decls() != 1 || !point || !is_var(point) ||
                to_var(point)->get_idx() != 0 || to_var(head)->get_idx() != 1 ||
                !m.is_bool(some->get_expr()))
                continue;

            quantifier* all = to_quantifier(bound);
            expr* clause = all->get_expr();
            if (!m.is_or(clause) || to_app(clause)->get_num_args() != 2)
                continue;
            for (unsigned j = 0; j < 2; ++j) {
                expr* literal;
                if (!m.is_not(to_app(clause)->get_arg(j), literal))
                    continue;
                expr* arg = predicate_arg(literal, head);
                expr* upper = to_app(clause)->get_arg(1 - j);
                if (!arg || to_var(head)->get_idx() != 1 || arg->get_sort() != point->get_sort() ||
                    expr_free_vars(arg).contains(1) || expr_free_vars(upper).contains(1))
                    continue;

                // Use the empty predicate if the guard holds, otherwise a singleton.
                // The singleton element takes the old predicate's binder slot.
                sort* domain = all->get_decl_sort(0);
                sort* range = some->get_decl_sort(0);
                symbol x = all->get_decl_name(0), y = some->get_decl_name(0);
                expr_ref value(m.mk_var(1, range), m);
                expr_ref equal(m.mk_eq(arg, value), m);
                expr_ref implication(m.mk_implies(equal, upper), m);
                expr_ref bounded(m.mk_forall(1, &domain, &x, implication), m);
                result = m.mk_exists(1, &range, &y, bounded);
                if (guard) {
                    expr_ref lowered(m);
                    inv_var_shifter shift(m);
                    shift(guard, 1, lowered);
                    result = m.mk_or(lowered, result);
                }
                return true;
            }
        }
        return false;
    }

    bool eliminate_predicate_separation(quantifier* q, app* body, expr_ref& result) {
        constexpr unsigned max_literals = 8;
        if (body->get_num_args() > max_literals)
            return false;
        expr* predicate = nullptr;
        ptr_vector<expr> positive, negative;
        expr_free_vars vars;
        for (expr* literal : *body) {
            expr* atom = literal;
            bool negated = m.is_not(literal, atom);
            expr* head;
            expr* arg = predicate_arg(atom, head);
            if (!arg || (predicate && head != predicate) ||
                to_var(head)->get_idx() >= q->get_num_decls())
                return false;
            predicate = head;
            (negated ? negative : positive).push_back(arg);
            vars.accumulate(arg);
        }
        if (positive.empty() || negative.empty() || vars.contains(to_var(predicate)->get_idx()))
            return false;

        // The characteristic predicate of the positive points separates them
        // from the negative points exactly when no pair coincides.
        bool universal = is_forall(q);
        expr_ref_vector pairs(m);
        for (expr* x : positive)
            for (expr* y : negative) {
                expr_ref eq(m.mk_eq(x, y), m);
                pairs.push_back(universal ? eq.get() : m.mk_not(eq));
            }
        expr_ref replacement(universal ? m.mk_or(pairs.size(), pairs.data()) : m.mk_and(pairs), m);
        if (q->get_num_decls() == 1) {
            inv_var_shifter shift(m);
            shift(replacement, 1, result);
        }
        else
            result = m.update_quantifier(q, 0, nullptr, 0, nullptr, replacement);
        return true;
    }

    bool eliminate_pointwise_predicate(quantifier* q, expr* body, expr_ref& result) {
        bool universal = is_forall(q);
        if (q->get_num_decls() != 1 || !(universal ? is_exists(body) : is_forall(body)))
            return false;
        auto* point = to_quantifier(body);
        if (point->get_num_decls() != 1)
            return false;
        sort* predicate = q->get_decl_sort(0);
        if (!a.is_array(predicate) || get_array_arity(predicate) != 1 ||
            !m.is_bool(get_array_range(predicate)) ||
            get_array_domain(predicate, 0) != point->get_decl_sort(0))
            return false;
        expr* condition = point->get_expr();
        if (has_quantifiers(condition) || get_num_exprs(condition) > max_witness_body_size ||
            !expr_free_vars(condition).contains(1))
            return false;

        expr_ref pred(m.mk_var(1, predicate), m);
        expr_ref arg(m.mk_var(0, point->get_decl_sort(0)), m);
        expr_ref atom(a.mk_select(pred, arg), m);
        expr_ref yes(condition, m), no(condition, m);
        expr_safe_replace subst(m);
        subst.apply_substitution(atom, m.mk_true(), yes);
        if (expr_free_vars(yes).contains(1))
            return false;
        subst.apply_substitution(atom, m.mk_false(), no);

        // For each point, the truth value of the predicate can be chosen
        // independently by abstracting the corresponding Boolean cofactor.
        expr_ref combined(universal ? m.mk_and(yes, no) : m.mk_or(yes, no), m);
        expr_ref quantified(m.update_quantifier(point, 0, nullptr, 0, nullptr, combined), m);
        inv_var_shifter shift(m);
        shift(quantified, 1, result);
        return true;
    }

    // Under choice, exists F. forall xs. B(xs, F(xs)) is equivalent to
    // forall xs. exists y. B(xs, y) when F is only applied to exactly the
    // point variables xs; the universal dual is handled the same way.
    // Without choice only the first implies the second, so the rewrite is
    // disabled when choice is not assumed.
    bool eliminate_pointwise_function(quantifier* q, expr* body, expr_ref& result) {
        if (!m_choice)
            return false;
        bool universal = is_forall(q);
        if (q->get_num_decls() != 1 || !(universal ? is_exists(body) : is_forall(body)))
            return false;
        auto* point = to_quantifier(body);
        unsigned n = point->get_num_decls();
        // F's first n layers take the point variables; its value may itself
        // be a function or set, observed as a partial application. Such a
        // partial F is only eliminated where preprocessing cannot Skolemize
        // it, as in a goal or under a lambda; elsewhere its Skolem function
        // serves E-matching better than the pointwise existential.
        sort* range = q->get_decl_sort(0);
        for (unsigned i = 0; i < n; ++i) {
            if (!a.is_array(range) || get_array_arity(range) != 1)
                return false;
            range = get_array_range(range);
        }
        ptr_vector<sort> rest;
        sort* final_range = range;
        if (!unary_array_layers(final_range, rest))
            return false;
        if (!rest.empty() && m_skolemized.contains(q))
            return false;
        expr* condition = point->get_expr();
        if (get_num_exprs(condition) > max_witness_body_size)
            return false;
        expr_ref observation(m);
        if (!single_observation(condition, n, n, observation))
            return false;
        // A pure definition F(xs) = t is trivially satisfiable, but its
        // Skolem function is a useful lambda term for instantiation.
        expr *lhs, *rhs;
        if (is_exists(q) && m.is_eq(condition, lhs, rhs) && (lhs == observation || rhs == observation))
            return false;
        // The arguments must be the point variables, each exactly once.
        svector<bool> seen(n, false);
        expr* application = observation;
        for (unsigned i = 0; i < n; ++i) {
            expr* arg = to_app(application)->get_arg(1);
            if (!is_var(arg) || to_var(arg)->get_idx() >= n || seen[to_var(arg)->get_idx()])
                return false;
            seen[to_var(arg)->get_idx()] = true;
            application = to_app(application)->get_arg(0);
        }
        expr_ref value(m.mk_fresh_const("value", range), m);
        expr_ref instance(condition, m);
        expr_safe_replace subst(m);
        subst.apply_substitution(observation, value, instance);
        // Point variables move under the new value binder; enclosing
        // variables keep their indices since the function binder is gone.
        var_shifter shift(m);
        expr_ref lifted(m);
        shift(instance, n, 0, 1, lifted);
        expr_safe_replace bind(m);
        bind.apply_substitution(value, m.mk_var(0, range), lifted);
        symbol name("value");
        expr_ref inner(m.mk_quantifier(q->get_kind(), 1, &range, &name, lifted), m);
        result = m.update_quantifier(point, 0, nullptr, 0, nullptr, inner);
        return true;
    }

    bool eliminate_image_predicate(quantifier* q, expr* body, expr_ref& result) {
        if (!is_exists(q) || q->get_num_decls() != 1 || !is_forall(body))
            return false;
        auto* all = to_quantifier(body);
        expr *lhs, *rhs;
        if (all->get_num_decls() != 1 || !m.is_eq(all->get_expr(), lhs, rhs) || !m.is_bool(lhs) ||
            get_num_exprs(all->get_expr()) > max_witness_body_size)
            return false;
        auto match = [&](expr* application, expr* property) {
            expr* head;
            expr* image = predicate_arg(application, head);
            if (!image || to_var(head)->get_idx() != 1 || is_var(image))
                return false;
            expr_free_vars vars;
            vars.accumulate(image);
            vars.accumulate(property);
            if (vars.contains(1))
                return false;

            // Replace the predicate binder with a second point. The original
            // point and all enclosing variables keep their indices.
            sort* domain = all->get_decl_sort(0);
            expr_ref x(m.mk_var(0, domain), m), y(m.mk_var(1, domain), m);
            expr_safe_replace subst(m);
            subst.insert(x, y);
            expr_ref other_image(m), other_property(m);
            subst(image, other_image);
            subst(property, other_property);
            expr_ref same_image(m.mk_eq(image, other_image), m);
            expr_ref same_property(m.mk_eq(property, other_property), m);
            expr_ref compatibility(m.mk_implies(same_image, same_property), m);
            sort* sorts[] = {domain, domain};
            symbol names[] = {symbol("other"), all->get_decl_name(0)};
            result = m.mk_forall(2, sorts, names, compatibility);
            return true;
        };
        return match(lhs, rhs) || match(rhs, lhs);
    }

    // Finds the single argument tuple at which the function variable with
    // index `function` is observed in `body`. Every occurrence must be a full
    // application whose arguments do not depend on binders inside `body`.
    bool single_observation(expr* body, unsigned function, unsigned arity, expr_ref& observation) {
        constexpr unsigned max_depth = 1u << 16;
        std::unordered_set<uint64_t> visited;
        inv_var_shifter shift(m);
        auto visit = [&](auto& self, expr* e, unsigned depth) -> bool {
            if (depth >= max_depth)
                return false;
            if (!visited.insert((static_cast<uint64_t>(e->get_id()) << 16) | depth).second)
                return true;
            if (is_var(e))
                return to_var(e)->get_idx() != function + depth;
            if (is_quantifier(e))
                return self(self, to_quantifier(e)->get_expr(), depth + to_quantifier(e)->get_num_decls());
            expr* head = e;
            unsigned layers = 0;
            while (layers < arity && a.is_select(head) && to_app(head)->get_num_args() == 2) {
                head = to_app(head)->get_arg(0);
                ++layers;
            }
            if (layers == arity && is_var(head) && to_var(head)->get_idx() == function + depth) {
                expr_free_vars vars(e);
                for (unsigned i = 0; i < depth; ++i)
                    if (vars.contains(i))
                        return false;
                expr_ref lowered(m);
                shift(e, depth, lowered);
                if (!observation)
                    observation = lowered;
                else if (observation != lowered)
                    return false;
                for (expr* arg = e; arg != head; arg = to_app(arg)->get_arg(0))
                    if (expr_free_vars(to_app(arg)->get_arg(1)).contains(function + depth))
                        return false;
                return true;
            }
            for (expr* arg : *to_app(e))
                if (!self(self, arg, depth))
                    return false;
            return true;
        };
        return visit(visit, body, 0) && observation;
    }

    bool eliminate_single_observation(quantifier* q, expr* body, expr_ref& result) {
        constexpr unsigned max_body_size = 4096;
        unsigned n = q->get_num_decls();
        if (get_num_exprs(body) > max_body_size)
            return false;
        ptr_vector<sort> sorts;
        for (unsigned i = 0; i < n; ++i)
            sorts.push_back(q->get_decl_sort(i));
        expr_ref instance(body, m);
        bool changed = false;
        for (unsigned i = 0; i < n; ++i) {
            sort* range = sorts[i];
            ptr_vector<sort> arrays;
            if (!a.is_array(range) || !unary_array_layers(range, arrays))
                continue;
            unsigned index = n - i - 1;
            expr_ref observation(m);
            if (!single_observation(instance, index, arrays.size(), observation))
                continue;
            // A function observed at one argument tuple can take any value
            // there: the constant function realizes each value of the range.
            expr_ref value(m.mk_var(index, range), m);
            expr_safe_replace subst(m);
            subst.apply_substitution(observation, value, instance);
            sorts[i] = range;
            changed = true;
        }
        if (!changed)
            return false;
        // Only rewrite when the whole block becomes first-order; partially
        // eliminating functions widens instantiation of the remaining ones.
        expr_free_vars used(instance);
        for (unsigned i = 0; i < n; ++i)
            if (a.is_array(sorts[i]) && used.contains(n - i - 1))
                return false;
        result = m.mk_quantifier(q->get_kind(), n, sorts.data(), q->get_decl_names(), instance,
                                 q->get_weight());
        return true;
    }

    // Two variables of a function sort are always equal exactly when the range
    // is a singleton: constant functions realize every pair of range values.
    bool eliminate_function_space_equality(quantifier* q, expr* body, expr_ref& result) {
        bool universal = is_forall(q);
        expr *eq = body, *lhs, *rhs;
        if (!universal && !m.is_not(body, eq))
            return false;
        if (!m.is_eq(eq, lhs, rhs) || !is_var(lhs) || !is_var(rhs) || lhs == rhs ||
            to_var(lhs)->get_idx() >= q->get_num_decls() ||
            to_var(rhs)->get_idx() >= q->get_num_decls() || !a.is_array(lhs->get_sort()))
            return false;
        sort* range = lhs->get_sort();
        ptr_vector<sort> arrays;
        if (!unary_array_layers(range, arrays))
            return false;
        if (m.is_bool(range)) {
            result = universal ? m.mk_false() : m.mk_true();
            return true;
        }
        sort* sorts[] = {range, range};
        symbol names[] = {symbol("u"), symbol("v")};
        expr_ref values(m.mk_eq(m.mk_var(0, range), m.mk_var(1, range)), m);
        if (!universal)
            values = m.mk_not(values);
        result = m.mk_quantifier(q->get_kind(), 2, sorts, names, values);
        return true;
    }

    // True if the binary relation variable with index 0 occurs in `body` other
    // than as the head of a full two-argument application. Fully applied
    // relations are instantiated by MBQI; partial applications are not.
    bool has_partial_application(expr* body) {
        std::unordered_set<uint64_t> visited;
        auto is_relation = [&](expr* e, unsigned depth) {
            return is_var(e) && to_var(e)->get_idx() == depth;
        };
        auto visit = [&](auto& self, expr* e, unsigned depth) -> bool {
            if (!visited.insert((static_cast<uint64_t>(e->get_id()) << 16) | (depth & 0xffff)).second)
                return false;
            if (is_relation(e, depth))
                return true;
            if (is_quantifier(e))
                return self(self, to_quantifier(e)->get_expr(), depth + to_quantifier(e)->get_num_decls());
            if (!is_app(e))
                return false;
            if (a.is_select(e) && to_app(e)->get_num_args() == 2) {
                expr* inner = to_app(e)->get_arg(0);
                if (a.is_select(inner) && to_app(inner)->get_num_args() == 2 &&
                    is_relation(to_app(inner)->get_arg(0), depth))
                    return self(self, to_app(inner)->get_arg(1), depth) ||
                        self(self, to_app(e)->get_arg(1), depth);
            }
            for (expr* arg : *to_app(e))
                if (self(self, arg, depth))
                    return true;
            return false;
        };
        return visit(visit, body, 0);
    }

    // Primitive instantiation with equality: exists R : A -> A -> Bool. Phi(R)
    // is equivalent to Phi(fun x y => x = y) or exists R. Phi(R). The instance
    // exposes the equality relation, which E-matching cannot synthesize.
    bool add_equality_relation_instance(quantifier* q, expr* body, expr_ref& result) {
        static symbol const instantiated("tptp-equality-relation-instance");
        constexpr unsigned max_body_size = 512;
        if (!m_add_instances || !is_exists(q) || q->get_num_decls() != 1 ||
            q->get_qid() == instantiated)
            return false;
        sort* relation = q->get_decl_sort(0);
        if (!a.is_array(relation) || get_array_arity(relation) != 1)
            return false;
        sort* domain = get_array_domain(relation, 0);
        sort* partial = get_array_range(relation);
        if (m.is_bool(domain) || !a.is_array(partial) || get_array_arity(partial) != 1 ||
            get_array_domain(partial, 0) != domain || !m.is_bool(get_array_range(partial)) ||
            get_num_exprs(body) > max_body_size || !has_partial_application(body))
            return false;
        symbol x_name("x"), y_name("y");
        expr_ref witness(m.mk_eq(m.mk_var(1, domain), m.mk_var(0, domain)), m);
        witness = m.mk_lambda(1, &domain, &y_name, witness);
        witness = m.mk_lambda(1, &domain, &x_name, witness);
        expr_ref variable(m.mk_var(0, relation), m), instance(body, m), lowered(m);
        expr_safe_replace subst(m);
        subst.apply_substitution(variable, witness, instance);
        inv_var_shifter shift(m);
        shift(instance, 1, lowered);
        symbol name = q->get_decl_name(0);
        expr_ref retained(m.mk_quantifier(exists_k, 1, &relation, &name, body, q->get_weight(),
                                          instantiated), m);
        result = m.mk_or(lowered, retained);
        return true;
    }

    bool eliminate_function_observations(quantifier* q, expr* premise, expr* conclusion,
                                         expr_ref& result) {
        if (q->get_num_decls() != 1)
            return false;
        auto observation = [&](expr* e, expr*& arg, expr*& value) {
            expr *lhs, *rhs;
            if (!m.is_eq(e, lhs, rhs))
                return false;
            auto match = [&](expr* application, expr* output) {
                expr* head;
                expr* input = predicate_arg(application, head);
                if (!input || to_var(head)->get_idx() != 0 || m.is_bool(output))
                    return false;
                expr_free_vars vars;
                vars.accumulate(input);
                vars.accumulate(output);
                if (vars.contains(0))
                    return false;
                arg = input;
                value = output;
                return true;
            };
            return match(lhs, rhs) || match(rhs, lhs);
        };
        expr *s, *x, *t, *y;
        if (!observation(premise, s, x) || !observation(conclusion, t, y))
            return false;

        // A constant function forces x = y. If s and t differ, a
        // function can disagree at t unless the result sort is a singleton.
        sort* range = y->get_sort();
        symbol name("value");
        expr_ref z(m.mk_var(0, range), m);
        expr_ref singleton_body(m.mk_eq(z, y), m);
        expr_ref singleton(m.mk_forall(1, &range, &name, singleton_body), m);
        inv_var_shifter shift(m);
        expr_ref inputs(m.mk_eq(s, t), m), outputs(m.mk_eq(x, y), m);
        shift(inputs, 1, inputs);
        shift(outputs, 1, outputs);
        expr_ref compatible(m.mk_or(inputs, singleton), m);
        result = m.mk_and(outputs, compatible);
        if (is_exists(q))
            result = m.mk_not(result);
        return true;
    }

    bool reduce_quantifier(quantifier* q, expr* body, expr* const*, expr* const*,
                           expr_ref& result, proof_ref&) {
        if (is_lambda(q))
            return false;
        if (m_add_instances)
            return add_equality_relation_instance(q, body, result);
        if (eliminate_defined_lambda(q, body, result))
            return true;
        if (eliminate_pointwise_predicate(q, body, result))
            return true;
        if (eliminate_pointwise_function(q, body, result))
            return true;
        if (eliminate_image_predicate(q, body, result))
            return true;
        if (eliminate_subset_witness(q, body, result))
            return true;
        if (eliminate_nonempty_predicate(q, body, result))
            return true;
        if (eliminate_function_space_equality(q, body, result))
            return true;
        if (is_exists(q) && has_witness(q, body)) {
            result = m.mk_true();
            return true;
        }
        if (eliminate_single_observation(q, body, result))
            return true;
        bool universal = is_forall(q);
        expr *refl, *x, *y;
        if (!(universal ? m.is_or(body) : m.is_and(body)))
            return false;
        app* disj = to_app(body);
        if (disj->get_num_args() > 2)
            return eliminate_predicate_separation(q, disj, result);
        if (disj->get_num_args() != 2)
            return false;
        for (unsigned i = 0; i < 2; ++i) {
            if (!m.is_not(disj->get_arg(i), refl))
                continue;
            expr* positive = disj->get_arg(1 - i);
            // The singleton predicate separates x and y exactly when they differ.
            expr *p, *other;
            if ((x = predicate_arg(refl, p)) && (y = predicate_arg(positive, other)) &&
                p == other && to_var(p)->get_idx() < q->get_num_decls())
                return equality_without_predicate(q, to_var(p)->get_idx(), x, y, result);
            if (eliminate_function_observations(q, universal ? refl : positive,
                                                universal ? positive : refl, result))
                return true;
            if (!universal || q->get_num_decls() != 1 || !is_forall(refl) ||
                to_quantifier(refl)->get_num_decls() != 1 ||
                !relation_args(positive, 0, x, y))
                continue;
            expr *u, *v;
            if (!relation_args(to_quantifier(refl)->get_expr(), 1, u, v) ||
                u != v || !is_var(u) || to_var(u)->get_idx() != 0)
                continue;
            // Equality is itself a reflexive relation; every reflexive relation
            // also contains (x, y) whenever x = y.
            return equality_without_predicate(q, 0, x, y, result);
        }
        return false;
    }
    var* predicate_head(expr* literal) {
        expr* atom;
        if (!m.is_not(literal, atom))
            atom = literal;
        if (!m.is_bool(atom) || !a.is_select(atom))
            return nullptr;
        while (a.is_select(atom) && to_app(atom)->get_num_args() == 2)
            atom = to_app(atom)->get_arg(0);
        return is_var(atom) ? to_var(atom) : nullptr;
    }

    bool has_constant_counterexample(expr* f) {
        unsigned arity = 0;
        while (is_forall(f)) {
            quantifier* all = to_quantifier(f);
            arity += all->get_num_decls();
            f = all->get_expr();
        }
        if (!arity)
            return false;
        var* head = predicate_head(f);
        // The opposite constant predicate falsifies the literal at every tuple.
        return head && head->get_idx() < arity;
    }

    static constexpr unsigned max_witness_body_size = 128;

    bool unary_array_layers(sort*& range, ptr_vector<sort>& arrays) {
        constexpr unsigned max_arity = 4;
        while (a.is_array(range)) {
            if (arrays.size() == max_arity || get_array_arity(range) != 1)
                return false;
            arrays.push_back(range);
            range = get_array_range(range);
        }
        return true;
    }

    expr_ref constant_function(ptr_vector<sort> const& arrays, expr* constant) {
        expr_ref witness(constant, m);
        for (unsigned j = arrays.size(); j-- > 0;)
            witness = a.mk_const_array(arrays[j], witness);
        return witness;
    }

    bool matches_constant_output(expr* application, expr* value, unsigned arity, unsigned index) {
        for (unsigned i = 0; i < arity; ++i) {
            if (!a.is_select(application) || to_app(application)->get_num_args() != 2)
                return false;
            application = to_app(application)->get_arg(0);
        }
        return is_var(application) && to_var(application)->get_idx() == index &&
            !expr_free_vars(value).contains(index);
    }

    bool has_mixed_constant_output_witness(quantifier* ex, expr* body) {
        expr *lhs, *rhs;
        if (!m.is_eq(body, lhs, rhs) || m.is_bool(lhs) || a.is_array(lhs) ||
            has_quantifiers(body) || get_num_exprs(body) > max_witness_body_size)
            return false;
        unsigned n = ex->get_num_decls();
        for (unsigned i = 0; i < n; ++i) {
            sort* function = ex->get_decl_sort(n - i - 1);
            if (!a.is_array(function))
                continue;
            sort* range = function;
            ptr_vector<sort> arrays;
            if (!unary_array_layers(range, arrays) || range != lhs->get_sort())
                continue;
            expr* value = nullptr;
            if (matches_constant_output(lhs, rhs, arrays.size(), i))
                value = rhs;
            else if (matches_constant_output(rhs, lhs, arrays.size(), i))
                value = lhs;
            if (!value)
                continue;
            expr_ref variable(m.mk_var(i, function), m);
            expr_ref witness = constant_function(arrays, value);
            expr_ref instance(body, m);
            expr_safe_replace subst(m);
            subst.apply_substitution(variable, witness, instance);
            th_rewriter rewrite(m);
            rewrite(instance);
            if (m.is_true(instance))
                return true;
        }
        return false;
    }

    bool has_joint_constant_witness(quantifier* ex, expr* body) {
        constexpr unsigned max_predicates = 3;
        unsigned n = ex->get_num_decls();
        if (n > max_predicates)
            return false;
        ptr_vector<sort> arrays[max_predicates];
        for (unsigned i = 0; i < n; ++i) {
            sort* range = ex->get_decl_sort(i);
            if (!a.is_array(range) || !unary_array_layers(range, arrays[i]) || !m.is_bool(range))
                return false;
        }
        if (get_num_exprs(body) > max_witness_body_size)
            return false;
        // Avoid speculative normalization of quantified bodies that depend on outer binders.
        if (has_quantifiers(body) && expr_free_vars(body).size() > n)
            return false;
        expr_ref_vector constants(m);
        for (unsigned i = 0; i < n; ++i) {
            constants.push_back(constant_function(arrays[i], m.mk_false()));
            constants.push_back(constant_function(arrays[i], m.mk_true()));
        }
        var_subst subst(m);
        th_rewriter rewrite(m);
        expr* args[max_predicates];
        for (unsigned mask = 1u << n; mask-- > 0;) {
            for (unsigned i = 0; i < n; ++i)
                args[i] = constants.data()[2 * i + ((mask >> i) & 1)];
            expr_ref instance = subst(body, n, args);
            rewrite(instance);
            if (m.is_true(instance))
                return true;
        }
        return false;
    }

    bool has_normalized_witness(quantifier* ex, expr* body, bool try_projections) {
        ptr_vector<sort> arrays;
        sort* range = ex->get_decl_sort(0);
        if (!unary_array_layers(range, arrays) ||
            (!try_projections && !m.is_bool(range) && !m.is_and(body)) ||
            get_num_exprs(body) > max_witness_body_size)
            return false;

        var_subst subst(m);
        th_rewriter rewrite(m);
        auto proves_body = [&](expr* witness) {
            expr_ref instance = subst(body, witness);
            rewrite(instance);
            return m.is_true(instance);
        };
        symbol name("witness");
        auto abstract = [&](expr_ref& witness) {
            for (unsigned j = arrays.size(); j-- > 0;) {
                sort* domain = get_array_domain(arrays[j], 0);
                witness = m.mk_lambda(1, &domain, &name, witness);
            }
        };
        if (m.is_bool(range)) {
            for (expr* constant : {m.mk_false(), m.mk_true()}) {
                expr_ref witness = constant_function(arrays, constant);
                if (proves_body(witness))
                    return true;
            }
            sort* domain = get_array_domain(arrays[0], 0);
            if (arrays.size() == 2 && a.is_array(domain) && get_array_domain(arrays[1], 0) == domain) {
                expr_ref x(m.mk_var(1, domain), m), y(m.mk_var(0, domain), m);
                expr_ref witness(m.mk_eq(x, y), m);
                abstract(witness);
                if (proves_body(witness))
                    return true;
            }
            if (arrays.size() <= 2 &&
                std::all_of(arrays.begin(), arrays.end(),
                            [&](sort* s) { return m.is_bool(get_array_domain(s, 0)); })) {
                expr_ref x(m.mk_var(0, range), m), y(m.mk_var(1, range), m);
                auto row = [&](unsigned bits) {
                    return m.mk_ite(x, bits & 2 ? m.mk_true() : m.mk_false(),
                                    bits & 1 ? m.mk_true() : m.mk_false());
                };
                // Try all nonconstant truth tables for Bool and Bool x Bool.
                unsigned tables = arrays.size() == 1 ? 4 : 16;
                for (unsigned bits = 1; bits + 1 < tables; ++bits) {
                    expr_ref witness(row(bits), m);
                    if (arrays.size() == 2) {
                        expr_ref hi(row(bits >> 2), m);
                        witness = m.mk_ite(y, hi, witness);
                    }
                    abstract(witness);
                    if (proves_body(witness))
                        return true;
                }
            }
        }
        else if (!has_quantifiers(body)) {
            auto try_constant = [&](expr* application, expr* value) {
                if (value->get_sort() != range ||
                    !matches_constant_output(application, value, arrays.size(), 0))
                    return false;
                expr_ref witness = constant_function(arrays, value);
                return proves_body(witness);
            };
            auto try_equality = [&](expr* e) {
                expr *lhs, *rhs;
                return m.is_eq(e, lhs, rhs) && (try_constant(lhs, rhs) || try_constant(rhs, lhs));
            };
            if (m.is_and(body)) {
                constexpr unsigned max_candidates = 8;
                app* conjunction = to_app(body);
                if (conjunction->get_num_args() <= max_candidates)
                    for (expr* e : *conjunction)
                        if (try_equality(e))
                            return true;
            }
            else if (try_equality(body))
                return true;
        }
        if (!try_projections)
            return false;

        for (unsigned i = 0; i < arrays.size(); ++i) {
            if (get_array_domain(arrays[i], 0) != range)
                continue;
            expr_ref witness(m.mk_var(arrays.size() - i - 1, range), m);
            abstract(witness);
            if (proves_body(witness))
                return true;
        }
        if (arrays.size() == 2 && get_array_domain(arrays[1], 0) == range) {
            sort* endofunction = get_array_domain(arrays[0], 0);
            if (a.is_array(endofunction) && get_array_arity(endofunction) == 1 &&
                get_array_domain(endofunction, 0) == range && get_array_range(endofunction) == range) {
                constexpr unsigned max_applications = 4;
                expr_ref f(m.mk_var(1, endofunction), m), term(m.mk_var(0, range), m);
                for (unsigned i = 0; i < max_applications; ++i) {
                    term = a.mk_select(f, term);
                    expr_ref witness(term);
                    abstract(witness);
                    if (proves_body(witness))
                        return true;
                }
            }
        }
        return false;
    }

    bool has_witness(quantifier* ex, expr* body) {
        if (ex->get_num_decls() != 1)
            return has_mixed_constant_output_witness(ex, body) || has_joint_constant_witness(ex, body);
        if (!a.is_array(ex->get_decl_sort(0)))
            return false;
        if (has_diagonal_witness(ex->get_decl_sort(0), body))
            return true;
        expr* original = body;
        quantifier* all = is_forall(body) ? to_quantifier(body) : nullptr;
        unsigned arity = all ? all->get_num_decls() : 0;
        if (all)
            body = all->get_expr();
        expr *lhs, *rhs;
        if (!m.is_eq(body, lhs, rhs)) {
            var* head = predicate_head(body);
            sort* function = ex->get_decl_sort(0);
            bool try_identity = get_array_arity(function) == 1 &&
                get_array_domain(function, 0) == get_array_range(function) &&
                !m.is_bool(get_array_range(function)) && (all || m.is_and(body)) &&
                has_quantifiers(original);
            return (head && head->get_idx() == arity) || has_normalized_witness(ex, original, try_identity);
        }

        auto matches = [&](expr* lhs, expr* rhs) {
            // Peel F(x1)...(xn) in reverse binder order. Repeated or
            // non-variable arguments do not define this lambda pattern.
            for (unsigned i = 0; i < arity; ++i) {
                if (!a.is_select(lhs) || to_app(lhs)->get_num_args() != 2)
                    return false;
                expr* arg = to_app(lhs)->get_arg(1);
                if (!is_var(arg) || to_var(arg)->get_idx() != i)
                    return false;
                lhs = to_app(lhs)->get_arg(0);
            }
            if (!is_var(lhs) || to_var(lhs)->get_idx() != arity)
                return false;

            expr_ref witness(rhs, m);
            for (unsigned i = arity; i-- > 0;) {
                sort* s = all->get_decl_sort(i);
                symbol name = all->get_decl_name(i);
                witness = m.mk_lambda(1, &s, &name, witness);
            }
            // Closing the lambda must not capture or refer to the existential
            // itself. Beta reduction of this witness gives exactly rhs.
            return !has_free_vars(witness) && witness->get_sort() == ex->get_decl_sort(0);
        };
        return matches(lhs, rhs) || matches(rhs, lhs) || has_normalized_witness(ex, original, true);
    }

    bool has_diagonal_witness(sort* function, expr* body) {
        if (!m.is_or(body) || to_app(body)->get_num_args() != 2)
            return false;
        for (unsigned i = 0; i < 2; ++i) {
            expr* goal = to_app(body)->get_arg(i);
            expr* premise;
            if (!is_exists(goal) || !m.is_not(to_app(body)->get_arg(1 - i), premise))
                continue;
            quantifier* target = to_quantifier(goal);
            if (target->get_num_decls() != 1)
                continue;
            expr_free_vars vars(goal);
            if (vars.contains(0))
                continue;
            ptr_vector<expr> conjuncts;
            conjuncts.push_back(premise);
            for (unsigned j = 0; j < conjuncts.size(); ++j) {
                expr* e = conjuncts[j];
                if (m.is_and(e)) {
                    for (expr* arg : *to_app(e))
                        conjuncts.push_back(arg);
                    continue;
                }
                if (!is_exists(e))
                    continue;
                quantifier* source = to_quantifier(e);
                if (source->get_num_decls() != 1 || source->get_decl_sort(0) != target->get_decl_sort(0))
                    continue;
                for (unsigned k = 1; k < vars.size(); ++k) {
                    if (vars[k] != function)
                        continue;
                    // Replace the outer function in the goal by the witness binder.
                    // Substituting it back in the matching premise conjunct restores the goal.
                    expr_ref outer(m.mk_var(k + 1, function), m);
                    expr_ref witness(m.mk_var(1, function), m);
                    expr_ref projected(target->get_expr(), m);
                    expr_safe_replace replace(m);
                    replace.apply_substitution(outer, witness, projected);
                    expr* b = source->get_expr();
                    if (b == projected)
                        return true;
                    if (m.is_and(b))
                        for (expr* arg : *to_app(b))
                            if (arg == projected)
                                return true;
                }
            }
        }
        return false;
    }
};

class tptp_lambda_witness_simplifier : public dependent_expr_simplifier {
    bool m_choice;

    // not(forall vs. not(H) or forall xs. exists ys. Q) is refuted when a
    // conjunct of H, after the same xs are fixed, is Q[ys := ts] for closed
    // terms ts: the hypothesis supplies the witnesses of the conclusion, as
    // forall S. exists b. B(S, b) follows from forall S. B(S, U(S)).
    bool closes_skolem_witness(expr* f) {
        expr* g;
        if (!m.is_not(f, g) || !is_forall(g) || get_num_exprs(g) > 1024)
            return false;
        quantifier* outer = to_quantifier(g);
        expr* body = outer->get_expr();
        if (!m.is_or(body))
            return false;
        expr_ref_vector hyps(m);
        ptr_vector<expr> concls;
        for (expr* d : *to_app(body)) {
            expr* h;
            if (m.is_not(d, h))
                flatten_and(h, hyps);
            else if (is_quantifier(d))
                concls.push_back(d);
        }
        if (hyps.empty() || concls.empty())
            return false;
        // Deterministic placeholders: fresh names would perturb later search.
        auto fix = [&](quantifier* q, unsigned depth) {
            expr_ref_vector consts(m);
            for (unsigned i = 0; i < q->get_num_decls(); ++i)
                consts.push_back(m.mk_const(symbol(("tptp!probe!w!" + std::to_string(depth) + "!" + std::to_string(i)).c_str()), q->get_decl_sort(i)));
            var_subst subst(m);
            return subst(q->get_expr(), consts);
        };
        auto same_binders = [](quantifier* a, quantifier* b) {
            if (a->get_kind() != b->get_kind() || a->get_num_decls() != b->get_num_decls())
                return false;
            for (unsigned i = 0; i < a->get_num_decls(); ++i)
                if (a->get_decl_sort(i) != b->get_decl_sort(i))
                    return false;
            return true;
        };
        // Only build placeholder terms when some conclusion has the right shape.
        bool shaped = false;
        for (expr* c : concls)
            shaped |= is_exists(c) || (is_forall(c) && is_exists(to_quantifier(c)->get_expr()));
        if (!shaped)
            return false;
        expr_ref closed_body = fix(outer, 0);
        hyps.reset();
        concls.reset();
        for (expr* d : *to_app(closed_body)) {
            expr* h;
            if (m.is_not(d, h))
                flatten_and(h, hyps);
            else if (is_quantifier(d))
                concls.push_back(d);
        }
        ptr_vector<expr> args;
        for (expr* c : concls) {
            quantifier* all = is_forall(c) ? to_quantifier(c) : nullptr;
            expr* e = all ? all->get_expr() : c;
            if (!is_exists(e))
                continue;
            for (expr* h : hyps) {
                expr_ref hb(h, m), eb(e, m);
                if (all) {
                    if (!is_forall(h) || !same_binders(all, to_quantifier(h)))
                        continue;
                    hb = fix(to_quantifier(h), 1);
                    eb = fix(all, 1);
                }
                quantifier* ex = to_quantifier(eb);
                expr_ref_vector conjuncts(m);
                flatten_and(hb, conjuncts);
                for (expr* conj : conjuncts) {
                    args.reset();
                    args.resize(ex->get_num_decls(), nullptr);
                    if (match_under_binders(ex->get_expr(), conj, args))
                        return true;
                }
            }
        }
        return false;
    }

    bool closes_diagonal_witness(expr* f) {
        expr* outer;
        if (!m.is_not(f, outer) || !is_exists(outer))
            return false;
        quantifier* q = to_quantifier(outer);
        expr* body = q->get_expr();
        if (!m.is_or(body) || to_app(body)->get_num_args() != 2 || get_num_exprs(body) > 128)
            return false;

        for (unsigned i = 0; i < 2; ++i) {
            expr* antecedent;
            expr* consequent = to_app(body)->get_arg(i);
            if (!is_exists(consequent) || !m.is_not(to_app(body)->get_arg(1 - i), antecedent) ||
                !is_forall(antecedent))
                continue;
            quantifier* all = to_quantifier(antecedent);
            if (!is_exists(all->get_expr()))
                continue;
            quantifier* source = to_quantifier(all->get_expr());
            quantifier* target = to_quantifier(consequent);
            unsigned witnesses = source->get_num_decls();
            unsigned source_vars = witnesses + all->get_num_decls() + q->get_num_decls();
            unsigned target_vars = target->get_num_decls() + q->get_num_decls();
            if (source_vars > 8 || target_vars > 8)
                continue;

            // In the refutation the outer variables are universal and independent
            // across the two conjuncts. Give all source universals of each sort
            // one value. A repeated target variable must then match only source
            // universals, or repeated occurrences of the very same witness.
            unsigned_vector bindings;
            bindings.resize(target_vars, source_vars);
            vector<std::pair<expr*, expr*>> todo;
            todo.push_back({source->get_expr(), target->get_expr()});
            unsigned steps = 0;
            while (!todo.empty() && ++steps <= 128) {
                auto [s, t] = todo.back();
                todo.pop_back();
                if (is_var(s) && is_var(t) && s->get_sort() == t->get_sort()) {
                    unsigned from = to_var(s)->get_idx(), to = to_var(t)->get_idx();
                    if (from >= source_vars || to >= target_vars)
                        return false;
                    unsigned binding = from < witnesses ? from : witnesses;
                    if (bindings[to] != source_vars && bindings[to] != binding)
                        return false;
                    bindings[to] = binding;
                }
                else if (is_app(s) && is_app(t) && to_app(s)->get_decl() == to_app(t)->get_decl() &&
                         to_app(s)->get_num_args() == to_app(t)->get_num_args()) {
                    for (unsigned j = 0; j < to_app(s)->get_num_args(); ++j)
                        todo.push_back({to_app(s)->get_arg(j), to_app(t)->get_arg(j)});
                }
                else
                    return false;
            }
            return todo.empty();
        }
        return false;
    }

    bool is_diagonal_instance(quantifier* source, quantifier* target) {
        unsigned n = source->get_num_decls(), k = target->get_num_decls();
        if (n != k + 1 || n > 6 || get_num_exprs(source->get_expr()) > 512)
            return false;
        // Identify one source binder with another, keeping the remaining order.
        var_subst subst(m);
        for (unsigned omitted = 0; omitted < n; ++omitted) {
            bool compatible = true;
            for (unsigned i = 0, j = 0; i < n; ++i)
                if (i != omitted && source->get_decl_sort(i) != target->get_decl_sort(j++)) {
                    compatible = false;
                    break;
                }
            if (!compatible)
                continue;
            for (unsigned repeated = 0; repeated < k; ++repeated) {
                if (source->get_decl_sort(omitted) != target->get_decl_sort(repeated))
                    continue;
                expr_ref_vector args(m);
                for (unsigned i = 0, j = 0; i < n; ++i) {
                    unsigned idx = i == omitted ? repeated : j++;
                    args.push_back(m.mk_var(k - 1 - idx, target->get_decl_sort(idx)));
                }
                if (subst(source->get_expr(), args) == target->get_expr())
                    return true;
            }
        }
        return false;
    }

    void close_diagonal_conflict() {
        if (qtail() - qhead() > 24)
            return;
        expr_mark asserted;
        for (unsigned i : indices())
            if (!m_fmls[i].dep())
                asserted.mark(m_fmls[i].fml(), true);
        ptr_vector<quantifier> universals;
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep())
                continue;
            expr *lhs, *rhs;
            if (m.is_eq(f, lhs, rhs)) {
                if (asserted.is_marked(lhs))
                    f = rhs;
                else if (asserted.is_marked(rhs))
                    f = lhs;
            }
            if (is_forall(f))
                universals.push_back(to_quantifier(f));
        }
        if (universals.empty())
            return;
        for (unsigned i : indices()) {
            expr* goal;
            if (m_fmls[i].dep() || !m.is_not(m_fmls[i].fml(), goal) || !is_forall(goal))
                continue;
            for (quantifier* source : universals)
                if (is_diagonal_instance(source, to_quantifier(goal))) {
                    m_fmls.add(dependent_expr(m, m.mk_false(), nullptr, nullptr));
                    return;
                }
        }
    }

    // Skolemize the negation of g: not(forall xs. body) becomes not(body[cs])
    // for fresh constants cs, and not(or ds) becomes the conjunction of not(d).
    // Ground disequalities exposed this way are collected in diseqs.
    // In probe mode, deterministic placeholder constants are used instead, so that
    // a probe that finds nothing leaves no trace (fresh names perturb later search).
    expr_ref skolemize_goal(expr* g, vector<std::pair<expr*, expr*>>& diseqs, expr_ref_vector& pinned, unsigned depth, bool probe) {
        expr *lhs, *rhs, *arg;
        if (depth < 8 && is_forall(g)) {
            quantifier* q = to_quantifier(g);
            expr_ref_vector consts(m);
            for (unsigned i = 0; i < q->get_num_decls(); ++i)
                consts.push_back(probe
                    ? m.mk_const(symbol(("tptp!probe!" + std::to_string(depth) + "!" + std::to_string(i)).c_str()), q->get_decl_sort(i))
                    : m.mk_fresh_const(q->get_decl_name(i).str(), q->get_decl_sort(i)));
            var_subst subst(m);
            expr_ref body = subst(q->get_expr(), consts);
            return skolemize_goal(body, diseqs, pinned, depth + 1, probe);
        }
        if (depth < 8 && m.is_or(g)) {
            expr_ref_vector conj(m);
            for (expr* d : *to_app(g))
                conj.push_back(skolemize_goal(d, diseqs, pinned, depth + 1, probe));
            return expr_ref(mk_and(conj), m);
        }
        if (m.is_not(g, arg))
            return expr_ref(arg, m);
        // Closed terms may contain lambdas, which is_ground rejects.
        if (m.is_eq(g, lhs, rhs) && !m.is_bool(lhs) && !has_free_vars(lhs) && !has_free_vars(rhs) && lhs != rhs) {
            // The returned formula keeps lhs and rhs alive. Pinning in probe mode
            // would only change the order in which AST ids are recycled.
            if (!probe) {
                pinned.push_back(lhs);
                pinned.push_back(rhs);
            }
            diseqs.push_back({lhs, rhs});
        }
        return expr_ref(m.mk_not(g), m);
    }

    // Resolve a goal disequality s != t against a universal clause
    // forall xs. l = r or C[xs], or a definition forall xs. (l = r) = Phi[xs]:
    // if (l, r) matches (s, t) or (t, s) with a substitution sigma binding all
    // of xs, add the instance of the body under sigma.
    void instantiate_goal_disequalities() {
        if (qtail() - qhead() > 24)
            return;
        expr_mark asserted;
        for (unsigned i : indices())
            if (!m_fmls[i].dep())
                asserted.mark(m_fmls[i].fml(), true);
        vector<std::pair<quantifier*, app*>> clauses;
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep())
                continue;
            expr *lhs, *rhs;
            if (m.is_eq(f, lhs, rhs)) {
                if (asserted.is_marked(lhs))
                    f = rhs;
                else if (asserted.is_marked(rhs))
                    f = lhs;
            }
            if (!is_forall(f) || to_quantifier(f)->get_num_decls() > 4 || get_num_exprs(f) > 512)
                continue;
            expr* body = to_quantifier(f)->get_expr();
            expr *a, *b;
            // An extensionality-style definition forall xs. (l = r) = Phi[xs]
            // also resolves against a goal disequality: its instance forces
            // not Phi at the goal's sides.
            if (m.is_eq(body, a, b) && m.is_bool(a)) {
                for (expr* d : { a, b })
                    if (m.is_eq(d, lhs, rhs) && !m.is_bool(lhs) && !is_ground(d))
                        clauses.push_back({to_quantifier(f), to_app(d)});
                continue;
            }
            if (!m.is_or(body))
                continue;
            for (expr* d : *to_app(body))
                if (m.is_eq(d, lhs, rhs) && !m.is_bool(lhs) && !is_ground(d))
                    clauses.push_back({to_quantifier(f), to_app(d)});
        }
        if (clauses.empty() || clauses.size() > 16)
            return;
        unsigned tail = qtail();
        th_rewriter rw(m);
        var_subst subst(m, false);
        for (unsigned i = qhead(); i < tail; ++i) {
            expr* goal;
            if (m_fmls[i].dep() || !m.is_not(m_fmls[i].fml(), goal) || !is_forall(goal))
                continue;
            auto match = [&](expr* s, expr* t, quantifier* q, app* eq, ptr_vector<expr>& args) {
                args.reset();
                args.resize(q->get_num_decls(), nullptr);
                return match_witness_sides(eq, s, t, args);
            };
            ptr_vector<expr> args;
            // Probe with placeholder constants first; fresh Skolem constants are
            // created only when some clause literal matches a goal disequality.
            bool found = false;
            {
                vector<std::pair<expr*, expr*>> probes;
                expr_ref_vector pinned(m);
                expr_ref probed = skolemize_goal(goal, probes, pinned, 0, true);
                if (probes.size() <= 4)
                    for (auto [s, t] : probes)
                        for (auto [q, eq] : clauses)
                            found = found || match(s, t, q, eq, args) || match(t, s, q, eq, args);
            }
            if (!found)
                continue;
            vector<std::pair<expr*, expr*>> diseqs;
            expr_ref_vector pinned(m);
            expr_ref skolemized = skolemize_goal(goal, diseqs, pinned, 0, false);
            bool used = false;
            for (auto [s, t] : diseqs) {
                for (auto [q, eq] : clauses) {
                    for (unsigned k = 0; k < 2; ++k) {
                        if (!match(k ? t : s, k ? s : t, q, eq, args))
                            continue;
                        expr_ref instance = subst(q->get_expr(), args.size(), args.data());
                        rw(instance);
                        if (!asserted.is_marked(instance)) {
                            IF_VERBOSE(3, verbose_stream() << "(tptp.goal-disequality-instance " << mk_pp(instance, m) << ")\n");
                            m_fmls.add(dependent_expr(m, instance, nullptr, nullptr));
                            asserted.mark(instance, true);
                            used = true;
                        }
                    }
                }
            }
            // The Skolemized goal entails the original and is satisfiable whenever it is.
            if (used)
                m_fmls.update(i, dependent_expr(m, skolemized, nullptr, m_fmls[i].dep()));
        }
    }

    // forall v. exists us. ... and s[us] = v and ...: every value of v's sort
    // is in the range of s. Returns v's sort when h has this shape.
    sort* surjection_sort(expr* h) {
        if (!is_forall(h) || to_quantifier(h)->get_num_decls() != 1)
            return nullptr;
        expr* e = to_quantifier(h)->get_expr();
        if (!is_exists(e))
            return nullptr;
        quantifier* ex = to_quantifier(e);
        unsigned v = ex->get_num_decls();
        // Walk the conjunction without flatten_and, which may allocate negations.
        ptr_vector<expr> conjuncts;
        conjuncts.push_back(ex->get_expr());
        for (unsigned i = 0; i < conjuncts.size() && i < 64; ++i) {
            expr* c = conjuncts[i];
            if (m.is_and(c)) {
                conjuncts.append(to_app(c)->get_num_args(), to_app(c)->get_args());
                continue;
            }
            expr *lhs, *rhs;
            if (!m.is_eq(c, lhs, rhs) || m.is_bool(lhs))
                continue;
            for (unsigned k = 0; k < 2; ++k, std::swap(lhs, rhs))
                if (is_var(lhs) && to_var(lhs)->get_idx() == v && has_free_vars(rhs) &&
                    !occurs(lhs, rhs))
                    return to_quantifier(h)->get_decl_sort(0);
        }
        return nullptr;
    }

    void collect_surjection_hyps(expr* f, ptr_vector<quantifier>& hyps, vector<std::pair<expr*, expr*>>& diseqs) {
        expr_ref_vector conjuncts(m);
        flatten_and(f, conjuncts);
        for (expr* c : conjuncts) {
            expr *e, *lhs, *rhs;
            if (surjection_sort(c))
                hyps.push_back(to_quantifier(c));
            else if (m.is_not(c, e) && m.is_eq(e, lhs, rhs) && !m.is_bool(lhs) &&
                     !has_free_vars(lhs) && !has_free_vars(rhs))
                diseqs.push_back({lhs, rhs});
        }
    }

    // A hypothesis forall v. exists us. s[us] = v (a surjectivity statement)
    // cannot be triggered by E-matching on the bare v, and the Skolem function
    // replacing us occurs nowhere else. Instantiate v with the closed terms of
    // its sort in the goal disequalities, as superposition of s[sk(v)] = v
    // into the goal would.
    void instantiate_surjections() {
        constexpr unsigned max_terms = 8;
        if (qtail() - qhead() > 24)
            return;
        // Probing allocates placeholder terms, which perturbs later search
        // through AST id reuse; first look for the shape without allocating.
        bool has_shape = false;
        for (unsigned i : indices()) {
            if (m_fmls[i].dep() || !has_quantifiers(m_fmls[i].fml()) || get_num_exprs(m_fmls[i].fml()) > 4096)
                continue;
            for (expr* t : subterms::all(expr_ref(m_fmls[i].fml(), m)))
                if (is_forall(t) && surjection_sort(t)) {
                    has_shape = true;
                    break;
                }
            if (has_shape)
                break;
        }
        if (!has_shape)
            return;
        auto relevant = [&](ptr_vector<quantifier> const& hyps, vector<std::pair<expr*, expr*>> const& diseqs) {
            for (quantifier* h : hyps) {
                sort* s = surjection_sort(h);
                for (auto [l, r] : diseqs)
                    for (expr* side : { l, r })
                        for (expr* t : subterms::all(expr_ref(side, m)))
                            if (t->get_sort() == s && !is_var(t))
                                return true;
            }
            return false;
        };
        // Probe the goals with placeholder constants; Skolemize a goal only
        // when its hypotheses and disequalities can produce an instance.
        ptr_vector<quantifier> top_hyps;
        vector<std::pair<expr*, expr*>> top_diseqs;
        for (unsigned i : indices())
            if (!m_fmls[i].dep())
                collect_surjection_hyps(m_fmls[i].fml(), top_hyps, top_diseqs);
        unsigned tail = qtail();
        bool skolemized_goal = false;
        for (unsigned i = qhead(); i < tail; ++i) {
            expr* goal;
            if (m_fmls[i].dep() || !m.is_not(m_fmls[i].fml(), goal) || !is_forall(goal) || get_num_exprs(goal) > 2048)
                continue;
            bool found = false;
            {
                vector<std::pair<expr*, expr*>> probes;
                expr_ref_vector pinned(m);
                expr_ref probed = skolemize_goal(goal, probes, pinned, 0, true);
                ptr_vector<quantifier> hyps(top_hyps);
                collect_surjection_hyps(probed, hyps, probes);
                found = probes.size() <= 8 && relevant(hyps, probes);
            }
            if (!found)
                continue;
            vector<std::pair<expr*, expr*>> diseqs;
            expr_ref_vector pinned(m);
            expr_ref skolemized = skolemize_goal(goal, diseqs, pinned, 0, false);
            // The Skolemized goal entails the original and is satisfiable whenever it is.
            m_fmls.update(i, dependent_expr(m, skolemized, nullptr, m_fmls[i].dep()));
            skolemized_goal = true;
        }
        ptr_vector<quantifier> hyps;
        vector<std::pair<expr*, expr*>> diseqs;
        expr_mark asserted;
        for (unsigned i : indices()) {
            if (m_fmls[i].dep())
                continue;
            asserted.mark(m_fmls[i].fml(), true);
            collect_surjection_hyps(m_fmls[i].fml(), hyps, diseqs);
        }
        if (hyps.empty() || diseqs.empty() || diseqs.size() > 8 || (!skolemized_goal && !relevant(hyps, diseqs)))
            return;
        var_subst subst(m);
        for (quantifier* h : hyps) {
            sort* s = surjection_sort(h);
            ptr_vector<expr> terms;
            expr_mark seen;
            for (auto [l, r] : diseqs)
                for (expr* side : { l, r })
                    for (expr* t : subterms::all(expr_ref(side, m)))
                        if (t->get_sort() == s && !is_var(t) && !seen.is_marked(t) && !has_free_vars(t) &&
                            terms.size() < max_terms) {
                            seen.mark(t, true);
                            terms.push_back(t);
                        }
            for (expr* t : terms) {
                expr_ref instance = subst(h->get_expr(), t);
                if (asserted.is_marked(instance))
                    continue;
                IF_VERBOSE(3, verbose_stream() << "(tptp.surjection-instance " << mk_pp(instance, m) << ")\n");
                m_fmls.add(dependent_expr(m, instance, nullptr, nullptr));
                asserted.mark(instance, true);
            }
        }
    }

    void instantiate_induction_goal() {
        if (qtail() - qhead() > 16)
            return;
        array_util arrays(m);
        expr_mark asserted;
        ptr_vector<quantifier> rules;
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep())
                continue;
            asserted.mark(f, true);
            if (!is_forall(f))
                continue;
            quantifier* q = to_quantifier(f);
            if (q->get_num_decls() == 1 && arrays.is_array(q->get_decl_sort(0)) &&
                m.is_or(q->get_expr()) && get_num_exprs(f) <= 128)
                rules.push_back(q);
        }
        if (rules.empty())
            return;
        var_subst subst(m);
        th_rewriter rewrite(m);
        for (unsigned i : indices()) {
            expr* g;
            if (m_fmls[i].dep() || !m.is_not(m_fmls[i].fml(), g) || !is_forall(g))
                continue;
            quantifier* goal = to_quantifier(g);
            if (goal->get_num_decls() != 1 || has_quantifiers(goal->get_expr()) || get_num_exprs(g) > 128)
                continue;
            for (quantifier* q : rules) {
                expr* premises = nullptr;
                bool concludes_all = false;
                for (expr* d : *to_app(q->get_expr())) {
                    if (m.is_not(d, premises) && m.is_and(premises))
                        break;
                    premises = nullptr;
                }
                if (!premises || to_app(q->get_expr())->get_num_args() != 2)
                    continue;
                for (expr* d : *to_app(q->get_expr())) {
                    if (!is_forall(d) || to_quantifier(d)->get_num_decls() != 1 ||
                        to_quantifier(d)->get_decl_sort(0) != goal->get_decl_sort(0))
                        continue;
                    expr* body = to_quantifier(d)->get_expr();
                    if (arrays.is_select(body) && m.is_bool(body) && to_app(body)->get_num_args() == 2) {
                        expr* pred = to_app(body)->get_arg(0);
                        expr* arg = to_app(body)->get_arg(1);
                        concludes_all = is_var(pred) && to_var(pred)->get_idx() == 1 &&
                            is_var(arg) && to_var(arg)->get_idx() == 0;
                    }
                }
                if (!concludes_all)
                    continue;
                sort* domain = goal->get_decl_sort(0);
                symbol name = goal->get_decl_name(0);
                expr_ref witness(m.mk_lambda(1, &domain, &name, goal->get_expr()), m);
                if (witness->get_sort() != q->get_decl_sort(0))
                    continue;
                for (expr* p : *to_app(premises)) {
                    if (!arrays.is_select(p) || to_app(p)->get_num_args() != 2)
                        continue;
                    expr* pred = to_app(p)->get_arg(0);
                    if (!is_var(pred) || to_var(pred)->get_idx() != 0 || !is_ground(to_app(p)->get_arg(1)))
                        continue;
                    expr_ref base = subst(p, witness);
                    rewrite(base);
                    if (!asserted.is_marked(base))
                        continue;
                    // Specialize the universal predicate to the property denied by the goal.
                    expr_ref instance = subst(q->get_expr(), witness);
                    rewrite(instance);
                    m_fmls.add(dependent_expr(m, instance, nullptr, nullptr));
                    return;
                }
            }
        }
    }

    // An equational induction rule forall P Q. not(premises) or forall x. P x = Q x
    // (asserted directly or as a Boolean definition c = forall ... with c
    // asserted) specialized to a goal not(forall x. l = r): P := lambda x. l and
    // Q := lambda x. r, the two sides of the equation denied by the goal.
    void instantiate_equational_induction_goal() {
        if (qtail() - qhead() > 16)
            return;
        array_util arrays(m);
        expr_mark asserted;
        for (unsigned i : indices())
            if (!m_fmls[i].dep())
                asserted.mark(m_fmls[i].fml(), true);
        // Each rule records the outer variable indices of P and Q in the body.
        struct rule { quantifier* q; unsigned p, r; };
        vector<rule> rules;
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep())
                continue;
            expr *lhs, *rhs;
            if (m.is_eq(f, lhs, rhs) && m.is_bool(lhs)) {
                if (asserted.is_marked(lhs))
                    f = rhs;
                else if (asserted.is_marked(rhs))
                    f = lhs;
            }
            if (!is_forall(f) || get_num_exprs(f) > 256)
                continue;
            quantifier* q = to_quantifier(f);
            if (q->get_num_decls() != 2 || !m.is_or(q->get_expr()) || to_app(q->get_expr())->get_num_args() != 2)
                continue;
            expr* premises = nullptr;
            for (expr* d : *to_app(q->get_expr()))
                if (m.is_not(d, premises) && m.is_and(premises))
                    break;
                else
                    premises = nullptr;
            if (!premises)
                continue;
            for (expr* d : *to_app(q->get_expr())) {
                expr *a, *b;
                if (!is_forall(d) || to_quantifier(d)->get_num_decls() != 1 ||
                    !m.is_eq(to_quantifier(d)->get_expr(), a, b))
                    continue;
                auto head = [&](expr* t) -> int {
                    if (!arrays.is_select(t) || to_app(t)->get_num_args() != 2)
                        return -1;
                    expr* fn = to_app(t)->get_arg(0);
                    expr* x = to_app(t)->get_arg(1);
                    if (!is_var(fn) || !is_var(x) || to_var(x)->get_idx() != 0 || to_var(fn)->get_idx() < 1 ||
                        to_var(fn)->get_idx() > 2)
                        return -1;
                    return to_var(fn)->get_idx() - 1;
                };
                int hp = head(a), hq = head(b);
                if (hp >= 0 && hq >= 0 && hp != hq)
                    rules.push_back({q, (unsigned)hp, (unsigned)hq});
            }
        }
        if (rules.empty())
            return;
        var_subst subst(m, false);
        th_rewriter rewrite(m);
        unsigned tail = qtail();
        for (unsigned i = qhead(); i < tail; ++i) {
            expr *g, *l, *r;
            if (m_fmls[i].dep() || !m.is_not(m_fmls[i].fml(), g) || !is_forall(g))
                continue;
            quantifier* goal = to_quantifier(g);
            if (goal->get_num_decls() != 1 || !m.is_eq(goal->get_expr(), l, r) || m.is_bool(l) ||
                has_quantifiers(goal->get_expr()) || get_num_exprs(g) > 128)
                continue;
            sort* domain = goal->get_decl_sort(0);
            symbol name = goal->get_decl_name(0);
            expr_ref lp(m.mk_lambda(1, &domain, &name, l), m);
            expr_ref rp(m.mk_lambda(1, &domain, &name, r), m);
            for (auto const& [q, p, s] : rules) {
                if (lp->get_sort() != q->get_decl_sort(1 - p) || rp->get_sort() != q->get_decl_sort(1 - s))
                    continue;
                expr* args[2] = { nullptr, nullptr };
                args[p] = lp;
                args[s] = rp;
                expr_ref instance = subst(q->get_expr(), 2, args);
                rewrite(instance);
                if (asserted.is_marked(instance))
                    continue;
                IF_VERBOSE(3, verbose_stream() << "(tptp.equational-induction-instance " << mk_pp(instance, m) << ")\n");
                m_fmls.add(dependent_expr(m, instance, nullptr, nullptr));
                asserted.mark(instance, true);
            }
        }
    }

    void instantiate_lambda_closures() {
        unsigned tail = qtail();
        if (tail - qhead() > 12)
            return;
        array_util arrays(m);
        expr_mark asserted;
        ptr_vector<app> facts;
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep())
                continue;
            asserted.mark(f, true);
            if (arrays.is_select(f) && m.is_bool(f) && to_app(f)->get_num_args() == 2 &&
                is_uninterp_const(to_app(f)->get_arg(1)))
                facts.push_back(to_app(f));
        }
        if (facts.empty())
            return;
        var_subst subst(m);
        for (unsigned i = qhead(); i < tail; ++i) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep() || !is_forall(f))
                continue;
            quantifier* q = to_quantifier(f);
            expr* body = q->get_expr();
            if (q->get_num_decls() != 1 || !arrays.is_array(q->get_decl_sort(0)) ||
                !m.is_or(body) || to_app(body)->get_num_args() != 2)
                continue;
            for (unsigned j = 0; j < 2; ++j) {
                expr* guard;
                expr* consequence = to_app(body)->get_arg(1 - j);
                if (!m.is_not(to_app(body)->get_arg(j), guard) || !arrays.is_select(guard) ||
                    !arrays.is_select(consequence) || to_app(guard)->get_num_args() != 2 ||
                    to_app(consequence)->get_num_args() != 2)
                    continue;
                expr* head = to_app(guard)->get_arg(0);
                expr* arg = to_app(guard)->get_arg(1);
                if (!is_uninterp_const(head) || !is_var(arg) || to_var(arg)->get_idx() != 0 ||
                    to_app(consequence)->get_arg(0) != head ||
                    !is_lambda(to_app(consequence)->get_arg(1)) || get_num_exprs(consequence) > 512)
                    continue;
                // H(c) and forall P. H(P) => H(lambda ...) entail the
                // specialized consequent, even if E-matching misses the guard.
                for (app* fact : facts) {
                    if (fact->get_arg(0) != head)
                        continue;
                    expr_ref instance = subst(consequence, fact->get_arg(1));
                    if (!asserted.is_marked(instance)) {
                        m_fmls.add(dependent_expr(m, instance, nullptr, nullptr));
                        asserted.mark(instance, true);
                    }
                }
            }
        }
    }

    bool match_witness_terms(expr* pattern, expr* target, ptr_vector<expr>& args) {
        ptr_vector<expr> todo;
        todo.push_back(pattern);
        todo.push_back(target);
        return match_witness_todo(todo, args);
    }

    // Match the sides of the equality pattern eq against s and t without
    // creating the equality s = t, which would perturb later search.
    bool match_witness_sides(app* eq, expr* s, expr* t, ptr_vector<expr>& args) {
        ptr_vector<expr> todo;
        todo.push_back(eq->get_arg(0));
        todo.push_back(s);
        todo.push_back(eq->get_arg(1));
        todo.push_back(t);
        return match_witness_todo(todo, args);
    }

    bool match_witness_todo(ptr_vector<expr>& todo, ptr_vector<expr>& args) {
        for (unsigned steps = 0; !todo.empty(); ++steps) {
            if (steps == 512)
                return false;
            expr* t = todo.back();
            todo.pop_back();
            expr* p = todo.back();
            todo.pop_back();
            if (is_var(p) && to_var(p)->get_idx() < args.size()) {
                expr*& arg = args[to_var(p)->get_idx()];
                if (p->get_sort() != t->get_sort() || (arg && arg != t))
                    return false;
                arg = t;
            }
            else if (p != t) {
                if (!is_app(p) || !is_app(t) || to_app(p)->get_decl() != to_app(t)->get_decl() ||
                    to_app(p)->get_num_args() != to_app(t)->get_num_args())
                    return false;
                for (unsigned i = 0; i < to_app(p)->get_num_args(); ++i) {
                    todo.push_back(to_app(p)->get_arg(i));
                    todo.push_back(to_app(t)->get_arg(i));
                }
            }
        }
        return std::all_of(args.begin(), args.end(), [](expr* e) { return e != nullptr; });
    }

    // A goal that entails not(exists ys. B), directly or through a Boolean
    // definition forall xs. P(xs) = exists ys. B, entails not(B[ys := ws]) for
    // all ws. Candidate witnesses are closed subterms of B of each binder's
    // sort, and constant functions returning closed subterms of its range.
    void instantiate_existential_witnesses() {
        constexpr unsigned max_candidates = 4;
        constexpr unsigned max_instances = 8;
        if (qtail() - qhead() > 24)
            return;
        array_util arrays(m);
        expr_mark asserted;
        for (unsigned i : indices())
            if (!m_fmls[i].dep())
                asserted.mark(m_fmls[i].fml(), true);
        vector<std::pair<quantifier*, expr*>> definitions;
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            expr *lhs, *rhs;
            if (m_fmls[i].dep() || !is_forall(f) || to_quantifier(f)->get_num_decls() > 4 ||
                !m.is_eq(to_quantifier(f)->get_expr(), lhs, rhs) || !m.is_bool(lhs) || get_num_exprs(f) > 512)
                continue;
            if (is_exists(lhs))
                std::swap(lhs, rhs);
            if (is_exists(rhs) && is_app(lhs) && !has_quantifiers(lhs))
                definitions.push_back({to_quantifier(f), lhs});
        }
        // The negated existentials exposed by the Skolemized goal g.
        auto targets = [&](expr* g, expr_ref_vector& result) {
            expr_ref_vector conjuncts(m);
            flatten_and(g, conjuncts);
            var_subst subst(m, false);
            ptr_vector<expr> args;
            for (expr* c : conjuncts) {
                expr* e;
                if (!m.is_not(c, e))
                    continue;
                if (is_exists(e) && !has_free_vars(e)) {
                    result.push_back(e);
                    continue;
                }
                if (has_free_vars(e))
                    continue;
                for (auto [q, lhs] : definitions) {
                    args.reset();
                    args.resize(q->get_num_decls(), nullptr);
                    if (!match_witness_terms(lhs, e, args))
                        continue;
                    expr *l, *r;
                    VERIFY(m.is_eq(q->get_expr(), l, r));
                    result.push_back(subst(is_exists(l) ? l : r, args.size(), args.data()));
                }
            }
        };
        // Candidate witnesses for each binder of ex, indexed by variable.
        auto candidates = [&](quantifier* ex, vector<expr_ref_vector>& result) {
            unsigned n = ex->get_num_decls();
            result.reset();
            for (unsigned i = 0; i < n; ++i)
                result.push_back(expr_ref_vector(m));
            bool function_binder = false;
            for (unsigned i = 0; i < n; ++i)
                function_binder |= arrays.is_array(ex->get_decl_sort(i));
            if (!function_binder)
                return false;
            expr_mark visited;
            ptr_vector<expr> todo;
            todo.push_back(ex->get_expr());
            while (!todo.empty()) {
                expr* e = todo.back();
                todo.pop_back();
                if (visited.is_marked(e))
                    continue;
                visited.mark(e, true);
                if (is_quantifier(e)) {
                    todo.push_back(to_quantifier(e)->get_expr());
                    continue;
                }
                if (!is_app(e))
                    continue;
                for (expr* arg : *to_app(e))
                    todo.push_back(arg);
                if (has_free_vars(e) || m.is_bool(e) || get_num_exprs(e) > 16)
                    continue;
                for (unsigned i = 0; i < n; ++i) {
                    sort* s = ex->get_decl_sort(n - 1 - i);
                    expr_ref w(m);
                    if (e->get_sort() == s)
                        w = e;
                    else if (arrays.is_array(s) && get_array_arity(s) == 1 && get_array_range(s) == e->get_sort())
                        w = arrays.mk_const_array(s, e);
                    if (w && result[i].size() < max_candidates && !result[i].contains(w))
                        result[i].push_back(w);
                }
            }
            for (auto const& c : result)
                if (c.empty())
                    return false;
            return true;
        };
        // Avoid building probe terms for goals the pass cannot use: they
        // perturb later search through AST id reuse.
        auto relevant = [&](expr* g) {
            obj_hashtable<func_decl> heads;
            for (auto [q, lhs] : definitions) {
                expr* h = lhs;
                while (arrays.is_select(h))
                    h = to_app(h)->get_arg(0);
                if (is_app(h))
                    heads.insert(to_app(h)->get_decl());
            }
            for (expr* e : subterms::all(expr_ref(g, m))) {
                if (is_exists(e)) {
                    quantifier* q = to_quantifier(e);
                    for (unsigned j = 0; j < q->get_num_decls(); ++j)
                        if (arrays.is_array(q->get_decl_sort(j)))
                            return true;
                }
                if (is_app(e) && heads.contains(to_app(e)->get_decl()))
                    return true;
            }
            return false;
        };
        unsigned tail = qtail();
        th_rewriter rw(m);
        var_subst subst(m, false);
        for (unsigned i = qhead(); i < tail; ++i) {
            expr* goal;
            if (m_fmls[i].dep() || !m.is_not(m_fmls[i].fml(), goal) || !is_forall(goal) || !relevant(goal))
                continue;
            bool found = false;
            {
                vector<std::pair<expr*, expr*>> diseqs;
                expr_ref_vector pinned(m), exs(m);
                expr_ref probed = skolemize_goal(goal, diseqs, pinned, 0, true);
                targets(probed, exs);
                vector<expr_ref_vector> cands;
                for (expr* ex : exs)
                    found = found || candidates(to_quantifier(ex), cands);
            }
            if (!found)
                continue;
            vector<std::pair<expr*, expr*>> diseqs;
            expr_ref_vector pinned(m), exs(m);
            expr_ref skolemized = skolemize_goal(goal, diseqs, pinned, 0, false);
            targets(skolemized, exs);
            unsigned added = 0;
            for (expr* e : exs) {
                quantifier* ex = to_quantifier(e);
                vector<expr_ref_vector> cands;
                if (!candidates(ex, cands))
                    continue;
                unsigned n = ex->get_num_decls();
                svector<unsigned> choice(n, 0u);
                while (added < max_instances) {
                    ptr_vector<expr> args;
                    for (unsigned j = 0; j < n; ++j)
                        args.push_back(cands[j].get(choice[j]));
                    expr_ref instance(m.mk_not(subst(ex->get_expr(), args.size(), args.data())), m);
                    rw(instance);
                    if (!asserted.is_marked(instance)) {
                        IF_VERBOSE(3, verbose_stream() << "(tptp.existential-witness-instance " << mk_pp(instance, m) << ")\n");
                        m_fmls.add(dependent_expr(m, instance, nullptr, nullptr));
                        asserted.mark(instance, true);
                        ++added;
                    }
                    unsigned j = 0;
                    for (; j < n && ++choice[j] == cands[j].size(); ++j)
                        choice[j] = 0;
                    if (j == n)
                        break;
                }
            }
            // The Skolemized goal entails the original and is satisfiable whenever it is.
            if (added)
                m_fmls.update(i, dependent_expr(m, skolemized, nullptr, m_fmls[i].dep()));
        }
    }

    // Match pattern p, whose variables below args.size() (outside binders) are
    // the pattern variables, against the closed term t, descending into binders.
    bool match_under_binders(expr* pattern, expr* target, ptr_vector<expr>& args) {
        struct item { expr* p; expr* t; unsigned depth; };
        svector<item> todo;
        todo.push_back({pattern, target, 0});
        for (unsigned steps = 0; !todo.empty(); ++steps) {
            if (steps == 512)
                return false;
            auto [p, t, depth] = todo.back();
            todo.pop_back();
            if (p == t && !has_free_vars(p))
                continue;
            if (is_var(p)) {
                unsigned idx = to_var(p)->get_idx();
                if (idx < depth) {
                    if (p != t)
                        return false;
                    continue;
                }
                idx -= depth;
                if (idx >= args.size() || p->get_sort() != t->get_sort() || has_free_vars(t))
                    return false;
                if (args[idx] && args[idx] != t)
                    return false;
                args[idx] = t;
            }
            else if (is_quantifier(p)) {
                if (!is_quantifier(t))
                    return false;
                quantifier* qp = to_quantifier(p);
                quantifier* qt = to_quantifier(t);
                if (qp->get_kind() != qt->get_kind() || qp->get_num_decls() != qt->get_num_decls())
                    return false;
                for (unsigned i = 0; i < qp->get_num_decls(); ++i)
                    if (qp->get_decl_sort(i) != qt->get_decl_sort(i))
                        return false;
                todo.push_back({qp->get_expr(), qt->get_expr(), depth + qp->get_num_decls()});
            }
            else {
                if (!is_app(t) || to_app(p)->get_decl() != to_app(t)->get_decl() ||
                    to_app(p)->get_num_args() != to_app(t)->get_num_args())
                    return false;
                for (unsigned i = 0; i < to_app(p)->get_num_args(); ++i)
                    todo.push_back({to_app(p)->get_arg(i), to_app(t)->get_arg(i), depth});
            }
        }
        return std::all_of(args.begin(), args.end(), [](expr* e) { return e != nullptr; });
    }

    // E-matching cannot use a trigger containing a lambda that captures
    // quantified variables, such as dsetconstr(A, lambda x. in(x, B)). Match such
    // subterms of universal facts against closed terms of the problem instead.
    void instantiate_lambda_patterns() {
        unsigned tail = qtail();
        if (tail - qhead() > 24)
            return;
        auto captures = [&](expr* e) {
            if (!is_app(e))
                return false;
            for (expr* arg : *to_app(e))
                if (is_lambda(arg) && has_free_vars(arg))
                    return true;
            return false;
        };
        expr_mark asserted;
        for (unsigned i : indices())
            if (!m_fmls[i].dep())
                asserted.mark(m_fmls[i].fml(), true);
        vector<std::pair<quantifier*, app*>> patterns;
        obj_hashtable<func_decl> heads;
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep())
                continue;
            expr *lhs, *rhs;
            if (m.is_eq(f, lhs, rhs)) {
                if (asserted.is_marked(lhs))
                    f = rhs;
                else if (asserted.is_marked(rhs))
                    f = lhs;
            }
            if (!is_forall(f) || to_quantifier(f)->get_num_decls() > 4 || get_num_exprs(f) > 512)
                continue;
            quantifier* q = to_quantifier(f);
            unsigned n = q->get_num_decls();
            ptr_vector<expr> todo;
            todo.push_back(q->get_expr());
            expr_mark visited;
            while (!todo.empty()) {
                expr* e = todo.back();
                todo.pop_back();
                if (visited.is_marked(e) || !is_app(e))
                    continue;
                visited.mark(e, true);
                if (captures(e)) {
                    expr_free_vars vars(e);
                    bool covers = true;
                    for (unsigned j = 0; j < n; ++j)
                        covers &= vars.contains(j);
                    if (covers && patterns.size() < 16) {
                        patterns.push_back({q, to_app(e)});
                        heads.insert(to_app(e)->get_decl());
                        continue;
                    }
                }
                for (expr* arg : *to_app(e))
                    todo.push_back(arg);
            }
        }
        if (patterns.empty())
            return;
        ptr_vector<app> targets;
        {
            expr_mark visited;
            ptr_vector<expr> todo;
            for (unsigned i : indices())
                if (!m_fmls[i].dep() && !is_quantifier(m_fmls[i].fml()))
                    todo.push_back(m_fmls[i].fml());
            while (!todo.empty() && targets.size() < 64) {
                expr* e = todo.back();
                todo.pop_back();
                if (visited.is_marked(e) || !is_app(e))
                    continue;
                visited.mark(e, true);
                if (heads.contains(to_app(e)->get_decl()) &&
                    std::any_of(to_app(e)->begin(), to_app(e)->end(), [](expr* a) { return is_lambda(a); }) &&
                    !has_free_vars(e))
                    targets.push_back(to_app(e));
                for (expr* arg : *to_app(e))
                    todo.push_back(arg);
            }
        }
        th_rewriter rw(m);
        var_subst subst(m, false);
        unsigned added = 0;
        ptr_vector<expr> args;
        for (auto [q, p] : patterns) {
            for (app* t : targets) {
                if (added >= 16)
                    return;
                if (t->get_decl() != p->get_decl())
                    continue;
                args.reset();
                args.resize(q->get_num_decls(), nullptr);
                if (!match_under_binders(p, t, args))
                    continue;
                expr_ref instance = subst(q->get_expr(), args.size(), args.data());
                rw(instance);
                if (asserted.is_marked(instance))
                    continue;
                IF_VERBOSE(3, verbose_stream() << "(tptp.lambda-pattern-instance " << mk_pp(instance, m) << ")\n");
                m_fmls.add(dependent_expr(m, instance, nullptr, nullptr));
                asserted.mark(instance, true);
                ++added;
            }
        }
    }

    void instantiate_equational_witnesses() {
        unsigned tail = qtail();
        if (tail - qhead() > 12)
            return;
        var_shifter lift(m);
        inv_var_shifter lower(m);
        var_subst subst(m, false);
        th_rewriter rewrite(m);
        for (unsigned i = qhead(); i < tail; ++i) {
            expr* goal;
            if (m_fmls[i].dep() || !m.is_not(m_fmls[i].fml(), goal) || !is_forall(goal))
                continue;
            quantifier* all = to_quantifier(goal);
            expr* body = all->get_expr();
            if (!is_exists(body) || get_num_exprs(body) > 512)
                continue;

            // Collect the conjunction in the innermost existential scope.
            unsigned n = 0;
            expr_ref_vector conjuncts(m);
            while (body && is_exists(body)) {
                quantifier* ex = to_quantifier(body);
                unsigned k = ex->get_num_decls();
                n += k;
                if (n > 4)
                    break;
                for (unsigned j = 0; j < conjuncts.size(); ++j) {
                    expr_ref lifted(m);
                    lift(conjuncts.get(j), k, lifted);
                    conjuncts.set(j, lifted);
                }
                body = nullptr;
                expr* matrix = ex->get_expr();
                auto collect = [&](expr* e) {
                    if (!is_exists(e))
                        conjuncts.push_back(e);
                    else if (!body)
                        body = e;
                    else
                        conjuncts.push_back(e);
                };
                if (m.is_and(matrix))
                    for (expr* e : *to_app(matrix))
                        collect(e);
                else
                    collect(matrix);
            }
            if (n > 4 || conjuncts.size() > 8)
                continue;
            for (expr* e : conjuncts) {
                expr *lhs, *rhs;
                if (!m.is_eq(e, lhs, rhs) || m.is_bool(lhs) || has_quantifiers(lhs) || has_quantifiers(rhs))
                    continue;
                ptr_vector<expr> args(n, static_cast<expr*>(nullptr));
                auto match = [&](expr* p, expr* t) {
                    if (is_var(p) || is_ground(p))
                        return false;
                    expr_free_vars vars(t);
                    for (unsigned j = 0; j < n; ++j)
                        if (vars.contains(j))
                            return false;
                    std::fill(args.begin(), args.end(), nullptr);
                    return match_witness_terms(p, t, args);
                };
                if (!match(lhs, rhs) && !match(rhs, lhs))
                    continue;
                expr_ref matrix(m.mk_and(conjuncts), m);
                expr_ref instance = subst(matrix, args);
                lower(instance, n, instance);
                // A failed universal existential also fails for this particular choice.
                instance = m.mk_not(m.update_quantifier(all, instance));
                rewrite(instance);
                m_fmls.add(dependent_expr(m, instance, nullptr, nullptr));
                break;
            }
        }
    }

public:
    tptp_lambda_witness_simplifier(ast_manager& m, dependent_expr_state& s, bool choice) :
        dependent_expr_simplifier(m, s), m_choice(choice) {}
    char const* name() const override { return "tptp-lambda-witness"; }
    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        tptp_lambda_rewriter_cfg cfg(m, m_choice);
        rewriter_tpl<tptp_lambda_rewriter_cfg> lambda_rw(m, false, cfg);
        th_rewriter rewrite(m);
        expr_ref f(m), next(m);
        proof_ref pr(m);
        for (unsigned i : indices()) {
            expr* original = m_fmls[i].fml();
            if (!has_quantifiers(original))
                continue;
            f = original;
            // Beta reduction can expose another existential lambda definition.
            for (unsigned round = 0; round < 4; ++round) {
                cfg.mark_skolemized(f);
                lambda_rw(f, next, pr);
                if (f == next)
                    break;
                rewrite(next);
                if (f == next)
                    break;
                f = next;
            }
            cfg.m_add_instances = true;
            cfg.mark_skolemized(f);
            lambda_rw.reset();
            lambda_rw(f, next, pr);
            cfg.m_add_instances = false;
            cfg.mark_skolemized(m.mk_true());
            lambda_rw.reset();
            if (f != next) {
                rewrite(next);
                f = next;
            }
            if (cfg.has_constant_counterexample(f) || closes_diagonal_witness(f) || closes_skolem_witness(f)) {
                expr_ref contradiction(m.mk_false(), m);
                m_fmls.update(i, dependent_expr(m, contradiction, nullptr, m_fmls[i].dep()));
                return;
            }
            if (f != original)
                m_fmls.update(i, dependent_expr(m, f, nullptr, m_fmls[i].dep()));
        }
        close_diagonal_conflict();
        instantiate_goal_disequalities();
        instantiate_surjections();
        instantiate_lambda_patterns();
        instantiate_existential_witnesses();
        instantiate_induction_goal();
        instantiate_equational_induction_goal();
        instantiate_lambda_closures();
        instantiate_equational_witnesses();
    }
};

// A goal not(exists ys. B) is refuted by any witness tuple ws with B[ws]
// valid. Before definitions are eliminated as macros, the defined constants
// are natural witnesses (e.g. Church numerals). Each candidate tuple is
// checked by expanding the definitions and rewriting; only an instance whose
// body rewrites to true is added, so the pass is silent on other problems.
class tptp_definition_witness_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_formulas = 64;
    static constexpr unsigned max_candidates = 16;
    static constexpr unsigned max_binders = 3;
    static constexpr unsigned max_checks = 512;
    static constexpr unsigned max_facts = 64;

    // A unit hypothesis forall vars. atom (sign) or forall vars. not atom.
    struct fact {
        expr* atom;
        unsigned num_vars;
        bool sign;
    };

    static bool match_fact(fact const& f, expr* t, ptr_vector<expr>& args) {
        args.reset();
        args.resize(f.num_vars, nullptr);
        ptr_vector<expr> todo;
        todo.push_back(f.atom);
        todo.push_back(t);
        for (unsigned steps = 0; !todo.empty(); ++steps) {
            if (steps == 256)
                return false;
            expr* s = todo.back();
            todo.pop_back();
            expr* p = todo.back();
            todo.pop_back();
            if (is_var(p) && to_var(p)->get_idx() < f.num_vars) {
                expr*& arg = args[to_var(p)->get_idx()];
                if (p->get_sort() != s->get_sort() || (arg && arg != s))
                    return false;
                arg = s;
            }
            else if (p != s) {
                if (!is_app(p) || !is_app(s) || to_app(p)->get_decl() != to_app(s)->get_decl() ||
                    to_app(p)->get_num_args() != to_app(s)->get_num_args())
                    return false;
                for (unsigned i = 0; i < to_app(p)->get_num_args(); ++i) {
                    todo.push_back(to_app(p)->get_arg(i));
                    todo.push_back(to_app(s)->get_arg(i));
                }
            }
        }
        return true;
    }

    bool is_atom(expr* e) const {
        return is_app(e) && m.is_bool(e) && to_app(e)->get_family_id() != basic_family_id &&
               to_app(e)->get_num_args() > 0;
    }

    // Atoms of e that are instances of unit hypotheses are replaced by their
    // truth value. The hypotheses hold for all values of their variables, so
    // matched atoms may contain variables bound in e and are replaced
    // syntactically, without shifting under binders.
    void close_with_facts(vector<fact> const& facts, th_rewriter& rw, expr_ref& e) {
        if (get_num_exprs(e) > 1024)
            return;
        obj_map<expr, expr*> values;
        ptr_vector<expr> args;
        for (expr* t : subterms::all(e)) {
            if (!is_atom(t))
                continue;
            for (fact const& f : facts) {
                if (to_app(f.atom)->get_decl() == to_app(t)->get_decl() && match_fact(f, t, args)) {
                    values.insert(t, f.sign ? m.mk_true() : m.mk_false());
                    break;
                }
            }
        }
        if (values.empty())
            return;
        expr_ref_vector pinned(m);
        ptr_vector<expr> todo;
        todo.push_back(e);
        while (!todo.empty()) {
            expr* t = todo.back();
            if (values.contains(t)) {
                todo.pop_back();
                continue;
            }
            if (is_var(t)) {
                values.insert(t, t);
                todo.pop_back();
                continue;
            }
            if (is_quantifier(t)) {
                quantifier* q = to_quantifier(t);
                expr* body = nullptr;
                if (!values.find(q->get_expr(), body)) {
                    todo.push_back(q->get_expr());
                    continue;
                }
                expr* r = t;
                if (body != q->get_expr()) {
                    pinned.push_back(m.update_quantifier(q, 0, nullptr, 0, nullptr, body));
                    r = pinned.back();
                }
                values.insert(t, r);
                todo.pop_back();
                continue;
            }
            app* a = to_app(t);
            ptr_vector<expr> new_args;
            bool ready = true, changed = false;
            for (expr* arg : *a) {
                expr* r = nullptr;
                if (!values.find(arg, r)) {
                    todo.push_back(arg);
                    ready = false;
                }
                else {
                    new_args.push_back(r);
                    changed |= r != arg;
                }
            }
            if (!ready)
                continue;
            expr* r = t;
            if (changed) {
                pinned.push_back(m.mk_app(a->get_decl(), new_args.size(), new_args.data()));
                r = pinned.back();
            }
            values.insert(t, r);
            todo.pop_back();
        }
        expr* res = nullptr;
        VERIFY(values.find(e, res));
        expr_ref r(res, m);
        rw(r);
        e = r;
    }

public:
    tptp_definition_witness_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s) {}
    char const* name() const override { return "tptp-definition-witness"; }
    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled() || qtail() - qhead() > max_formulas)
            return;
        expr_safe_replace expand(m);
        obj_map<sort, ptr_vector<expr>> candidates;
        unsigned num_defs = 0;
        for (unsigned i : indices()) {
            expr *lhs, *rhs;
            if (m_fmls[i].dep() || !m.is_eq(m_fmls[i].fml(), lhs, rhs))
                continue;
            if (!is_uninterp_const(lhs))
                std::swap(lhs, rhs);
            if (!is_uninterp_const(lhs) || is_uninterp_const(rhs) || has_free_vars(rhs) ||
                occurs(to_app(lhs)->get_decl(), rhs) || get_num_exprs(rhs) > 256)
                continue;
            expand.insert(lhs, rhs);
            ++num_defs;
            auto& cs = candidates.insert_if_not_there(lhs->get_sort(), ptr_vector<expr>());
            if (cs.size() < max_candidates)
                cs.push_back(lhs);
        }
        if (num_defs == 0)
            return;
        vector<fact> facts;
        for (unsigned i : indices()) {
            if (facts.size() >= max_facts)
                break;
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep())
                continue;
            unsigned n = 0;
            if (is_forall(f)) {
                n = to_quantifier(f)->get_num_decls();
                f = to_quantifier(f)->get_expr();
            }
            bool sign = !m.is_not(f, f);
            if (is_atom(f))
                facts.push_back({ f, n, sign });
        }
        th_rewriter rw(m);
        var_subst subst(m, false);
        unsigned tail = qtail();
        for (unsigned i = qhead(); i < tail; ++i) {
            expr* e;
            if (m_fmls[i].dep() || !m.is_not(m_fmls[i].fml(), e) || !is_exists(e) || has_free_vars(e))
                continue;
            quantifier* ex = to_quantifier(e);
            unsigned n = ex->get_num_decls();
            if (n > max_binders)
                continue;
            // cands[j] are the witnesses for variable j (de Bruijn index).
            vector<ptr_vector<expr>> cands;
            unsigned combinations = 1;
            for (unsigned j = 0; j < n && combinations <= max_checks; ++j) {
                auto* cs = candidates.find_core(ex->get_decl_sort(n - 1 - j));
                if (!cs)
                    combinations = max_checks + 1;
                else {
                    cands.push_back(cs->get_data().m_value);
                    combinations *= cs->get_data().m_value.size();
                }
            }
            if (combinations > max_checks)
                continue;
            svector<unsigned> choice(n, 0u);
            while (true) {
                ptr_vector<expr> args;
                for (unsigned j = 0; j < n; ++j)
                    args.push_back(cands[j][choice[j]]);
                expr_ref body = subst(ex->get_expr(), args.size(), args.data());
                expr_ref expanded(body, m);
                for (unsigned round = 0; round < 8; ++round) {
                    expr_ref next(m);
                    expand(expanded, next);
                    if (next == expanded)
                        break;
                    expanded = next;
                }
                rw(expanded);
                if (!m.is_true(expanded) && !facts.empty())
                    close_with_facts(facts, rw, expanded);
                if (m.is_true(expanded)) {
                    IF_VERBOSE(3, verbose_stream() << "(tptp.definition-witness " << mk_pp(body, m) << ")\n");
                    m_fmls.add(dependent_expr(m, m.mk_not(body), nullptr, nullptr));
                    break;
                }
                unsigned j = 0;
                for (; j < n && ++choice[j] == cands[j].size(); ++j)
                    choice[j] = 0;
                if (j == n)
                    break;
            }
        }
    }
};

// A goal not(exists ys. B) entails not(B[Rs := lambda x y zs. x = y]), and a
// hypothesis forall ys. B entails B[Rs := lambda x y zs. x = y], for binders
// R : A -> A -> Zs -> Bool. Equality is the least reflexive relation,
// so it is the natural witness when B requires R to be reflexive (R t t
// occurs); this is the primitive instantiation with equality used by HO
// provers. All such binders are instantiated together, so a disjunction of
// reflexive relations is also covered.
class tptp_primitive_witness_simplifier : public dependent_expr_simplifier {
    array_util m_arrays;

    bool is_predicate_chain(sort* s) {
        while (m_arrays.is_array(s))
            s = get_array_range(s);
        return m.is_bool(s);
    }

    // Returns A when s is A -> A -> Bool uncurried, or A -> A -> Zs -> Bool
    // curried.
    sort* relation_domain(sort* s) {
        if (!m_arrays.is_array(s))
            return nullptr;
        sort* range = get_array_range(s);
        if (get_array_arity(s) == 2 && get_array_domain(s, 0) == get_array_domain(s, 1) && m.is_bool(range))
            return get_array_domain(s, 0);
        if (get_array_arity(s) == 1 && m_arrays.is_array(range) && get_array_arity(range) == 1 &&
            get_array_domain(range, 0) == get_array_domain(s, 0) && is_predicate_chain(get_array_range(range)))
            return get_array_domain(s, 0);
        return nullptr;
    }

    bool has_reflexive_use(expr* body, sort* s) {
        for (expr* t : subterms::all(expr_ref(body, m))) {
            if (!m_arrays.is_select(t))
                continue;
            app* a = to_app(t);
            if (a->get_num_args() == 3 && is_var(a->get_arg(0)) && a->get_arg(0)->get_sort() == s &&
                a->get_arg(1) == a->get_arg(2))
                return true;
            expr* inner = a->get_arg(0);
            if (a->get_num_args() == 2 && m_arrays.is_select(inner) && to_app(inner)->get_num_args() == 2 &&
                is_var(to_app(inner)->get_arg(0)) && to_app(inner)->get_arg(0)->get_sort() == s &&
                to_app(inner)->get_arg(1) == a->get_arg(1))
                return true;
        }
        return false;
    }

    expr_ref mk_equality_relation(sort* s, sort* dom) {
        symbol x("x"), y("y"), z("z");
        if (get_array_arity(s) == 2) {
            expr_ref eq(m.mk_eq(m.mk_var(1, dom), m.mk_var(0, dom)), m);
            sort* doms[2] = { dom, dom };
            symbol names[2] = { x, y };
            return expr_ref(m.mk_lambda(2, doms, names, eq), m);
        }
        // Trailing arguments zs are ignored: lambda x. lambda y. lambda zs. x = y.
        ptr_vector<sort> levels;
        unsigned num_trailing = 0;
        for (sort* r = get_array_range(get_array_range(s)); m_arrays.is_array(r); r = get_array_range(r)) {
            levels.push_back(r);
            num_trailing += get_array_arity(r);
        }
        expr_ref body(m.mk_eq(m.mk_var(num_trailing + 1, dom), m.mk_var(num_trailing, dom)), m);
        for (unsigned l = levels.size(); l-- > 0; ) {
            sort* r = levels[l];
            ptr_vector<sort> doms;
            svector<symbol> names;
            for (unsigned j = 0; j < get_array_arity(r); ++j) {
                doms.push_back(get_array_domain(r, j));
                names.push_back(z);
            }
            body = m.mk_lambda(doms.size(), doms.data(), names.data(), body);
        }
        body = m.mk_lambda(1, &dom, &y, body);
        return expr_ref(m.mk_lambda(1, &dom, &x, body), m);
    }

public:
    tptp_primitive_witness_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s), m_arrays(m) {}
    char const* name() const override { return "tptp-primitive-witness"; }
    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        unsigned tail = qtail();
        for (unsigned i = qhead(); i < tail; ++i) {
            expr* f = m_fmls[i].fml();
            expr* e = nullptr;
            // A goal not(exists ys. B) and a hypothesis forall ys. B are
            // instantiated alike; only the polarity of the instance differs.
            bool negated = m.is_not(f, e) && is_exists(e);
            if (!negated)
                e = f;
            if (m_fmls[i].dep() || !(negated || is_forall(e)) || has_free_vars(e) || get_num_exprs(e) > 2048)
                continue;
            quantifier* q = to_quantifier(e);
            unsigned n = q->get_num_decls();
            // Binder k is variable n - 1 - k; the remaining binders keep their order.
            expr_ref_vector args(m);
            args.resize(n);
            unsigned num_witnesses = 0;
            for (unsigned k = 0; k < n; ++k) {
                sort* s = q->get_decl_sort(k);
                sort* dom = relation_domain(s);
                if (dom && has_reflexive_use(q->get_expr(), s)) {
                    args[n - 1 - k] = mk_equality_relation(s, dom);
                    ++num_witnesses;
                    IF_VERBOSE(3, verbose_stream() << "(tptp.primitive-witness " << q->get_decl_name(k) << ")\n");
                }
            }
            if (num_witnesses == 0)
                continue;
            ptr_vector<sort> sorts;
            svector<symbol> names;
            for (unsigned k = 0; k < n; ++k) {
                if (!args.get(n - 1 - k)) {
                    sorts.push_back(q->get_decl_sort(k));
                    names.push_back(q->get_decl_name(k));
                }
            }
            for (unsigned v = 0, kept = 0; v < n; ++v)
                if (!args.get(v))
                    args[v] = m.mk_var(kept++, q->get_decl_sort(n - 1 - v));
            var_subst subst(m, false);
            expr_ref instance = subst(q->get_expr(), args.size(), args.data());
            if (!sorts.empty())
                instance = negated ? m.mk_exists(sorts.size(), sorts.data(), names.data(), instance)
                                   : m.mk_forall(sorts.size(), sorts.data(), names.data(), instance);
            m_fmls.add(dependent_expr(m, negated ? m.mk_not(instance) : instance.get(), nullptr, nullptr));
        }
    }
};

// forall F. Phi is equivalent to (forall F. Phi) and Phi[F := w], and
// exists F. Phi to (exists F. Phi) or Phi[F := w], at any polarity, for a
// closed term w. These are the projection and primitive instances HO provers
// try first:
// - the identity w = lambda y. y for binders F : A -> A whose body equates a
//   variable with an application F t, where the identity makes the image of
//   F reach every element;
// - the empty family w = lambda S. false for binders K : (A -> Bool) -> Bool
//   applied to a bound set K S, e.g. as the index of a union;
// - the pair w = lambda f. f u1 .. un, with fresh variables us bound by the
//   instance, for binders P : (A1 -> .. -> An -> B) -> B observed only through
//   closed functions such as the projections lambda x y. x and lambda x y. y;
// - the lifted term w = lambda x. t[x] for binders F : A -> B applied in
//   p(.. u .. F u ..) when an asserted fact forall x. p(.. x .. t[x] ..)
//   supplies a value for F at every point;
// - the matched term w = lambda ys. t for binders F whose quantified
//   subformula matches an asserted hypothesis, with F ys against t.
struct tptp_projection_cfg : public default_rewriter_cfg {
    static constexpr unsigned max_instances = 8;
    ast_manager& m;
    array_util a;
    unsigned m_count = 0;
    // Bodies of asserted facts forall x. p(..) with a single bound variable.
    expr_ref_vector m_facts;

    // Closed quantified hypotheses, for matching witnesses.
    expr_ref_vector m_hyps;

    // Quantifiers that received an instance.
    expr_ref_vector m_instantiated;

    // Variable indices (relative to the current match root) of binders that
    // are matched jointly and skipped as wildcards; empty outside joint matches.
    unsigned m_wild_lo = 0, m_wild_hi = 0;

    tptp_projection_cfg(ast_manager& m) : m(m), a(m), m_facts(m), m_hyps(m), m_instantiated(m) {}

    void add_hypothesis(expr* f) {
        if (m.is_and(f)) {
            for (expr* arg : *to_app(f))
                add_hypothesis(arg);
            return;
        }
        m.is_not(f, f);
        if (is_quantifier(f) && !is_lambda(f) && m_hyps.size() < 64)
            m_hyps.push_back(f);
    }

    // Collects unit facts forall x. [not] p(..), also inside conjunctions.
    void add_fact(expr* f) {
        expr* e = nullptr;
        if (m.is_and(f)) {
            for (expr* arg : *to_app(f))
                add_fact(arg);
            return;
        }
        if (!is_forall(f) || to_quantifier(f)->get_num_decls() != 1)
            return;
        e = to_quantifier(f)->get_expr();
        m.is_not(e, e);
        if (is_app(e) && m.is_bool(e) && !m.is_eq(e) && to_app(e)->get_family_id() != m.get_basic_family_id())
            m_facts.push_back(e);
    }

    // Splits an application into its head (the declaration of a first-order
    // application, or the head term of a curried one) and arguments.
    ast* flatten(expr* t, ptr_vector<expr>& args) {
        args.reset();
        while (a.is_select(t) && to_app(t)->get_num_args() == 2) {
            args.push_back(to_app(t)->get_arg(1));
            t = to_app(t)->get_arg(0);
        }
        args.reverse();
        if (!args.empty())
            return has_free_vars(t) ? nullptr : t;
        if (is_app(t) && to_app(t)->get_family_id() == null_family_id && to_app(t)->get_num_args() > 0) {
            args.append(to_app(t)->get_num_args(), to_app(t)->get_args());
            return to_app(t)->get_decl();
        }
        return nullptr;
    }

    // Matches p(.. u .. F u ..) in the body of a binder F : A -> B against a
    // fact forall x. p(.. x .. t[x] ..) and returns lambda x. t[x].
    expr_ref mk_fact_witness(expr* body, sort* s, sort* dom) {
        sort* rng = get_array_range(s);
        ptr_vector<expr> uargs, vargs;
        for (expr* t : subterms::all(expr_ref(body, m))) {
            if (!m.is_bool(t) || !is_app(t))
                continue;
            ast* head = flatten(t, uargs);
            if (!head)
                continue;
            for (expr* fact : m_facts) {
                ast* fhead = flatten(fact, vargs);
                if (fhead != head || vargs.size() != uargs.size())
                    continue;
                for (unsigned i = 0; i < uargs.size(); ++i) {
                    expr* u = uargs[i];
                    if (!a.is_select(u) || to_app(u)->get_num_args() != 2 || !is_var(to_app(u)->get_arg(0)) ||
                        to_app(u)->get_arg(0)->get_sort() != s || vargs[i]->get_sort() != rng)
                        continue;
                    for (unsigned j = 0; j < uargs.size(); ++j) {
                        if (uargs[j] != to_app(u)->get_arg(1) || !is_var(vargs[j]) || vargs[j]->get_sort() != dom)
                            continue;
                        symbol x("x");
                        return expr_ref(m.mk_lambda(1, &dom, &x, vargs[i]), m);
                    }
                }
            }
        }
        return expr_ref(m);
    }

    bool reaches_variable(expr* body, sort* s, sort* dom) {
        expr *l, *r;
        for (expr* t : subterms::all(expr_ref(body, m))) {
            if (!m.is_eq(t, l, r))
                continue;
            for (unsigned i = 0; i < 2; ++i, std::swap(l, r))
                if (is_var(l) && l->get_sort() == dom && a.is_select(r) && to_app(r)->get_num_args() == 2 &&
                    is_var(to_app(r)->get_arg(0)) && to_app(r)->get_arg(0)->get_sort() == s)
                    return true;
        }
        return false;
    }

    // Matches a quantified subformula e of the body, at depth d below it,
    // against a hypothesis with all n binders of the quantifier as pattern
    // variables at once. E.g. the induction premise forall u. P u => Q (S u)
    // matches forall n. N n => N (S n) with P := N and Q := N; matching one
    // binder at a time fails because the other stays free. Succeeds when at
    // least two binders get witnesses and the simultaneous instance of e,
    // beta-reduced, is the hypothesis.
    bool find_joint_match(expr* e, unsigned d, quantifier* q, expr_ref_vector& ws, unsigned& budget) {
        if (budget == 0 || !m.is_bool(e) || !has_free_vars(e))
            return false;
        unsigned n = q->get_num_decls();
        if (is_quantifier(e) && !is_lambda(e)) {
            used_vars uv;
            uv.process(e);
            bool closed_over_binders = true;
            for (unsigned i = 0; i < uv.get_max_found_var_idx_plus_1(); ++i)
                if (uv.get(i) && (i < d || i >= d + n))
                    closed_over_binders = false;
            for (expr* h : m_hyps) {
                if (!closed_over_binders || budget == 0)
                    break;
                ws.reset();
                ws.resize(n);
                unsigned found = 0;
                m_wild_lo = d;
                m_wild_hi = d + n;
                for (unsigned k = 0; k < n; ++k) {
                    sort* s = q->get_decl_sort(k);
                    if (!a.is_array(s))
                        continue;
                    expr_ref w(m);
                    if (match(e, h, 0, n - 1 - k + d, s, w, budget) && w) {
                        ws[k] = w;
                        ++found;
                    }
                }
                m_wild_lo = m_wild_hi = 0;
                if (found < 2)
                    continue;
                expr_ref_vector subst(m);
                for (unsigned i = 0; i < d + n; ++i) {
                    unsigned k = n - 1 - (i - d);
                    subst.push_back(i >= d && ws.get(k) ? ws.get(k) : m.mk_var(i, i >= d ? q->get_decl_sort(k) : m.mk_bool_sort()));
                }
                var_subst vs(m, false);
                expr_ref inst = vs(e, subst.size(), subst.data());
                if (has_free_vars(inst))
                    continue;
                expr_ref hyp(h, m);
                th_rewriter rw(m);
                rw(inst);
                rw(hyp);
                expr_ref none(m.mk_true(), m);
                if (match(inst, hyp, 0, UINT_MAX / 2, m.mk_bool_sort(), none, budget))
                    return true;
            }
            quantifier* qe = to_quantifier(e);
            return find_joint_match(qe->get_expr(), d + qe->get_num_decls(), q, ws, budget);
        }
        if (m.is_not(e) || m.is_and(e) || m.is_or(e) || m.is_implies(e) || m.is_iff(e) || m.is_ite(e) ||
            (m.is_eq(e) && m.is_bool(to_app(e)->get_arg(0))))
            for (expr* arg : *to_app(e))
                if (find_joint_match(arg, d, q, ws, budget))
                    return true;
        return false;
    }

    // All endofunctions commute exactly when their domain is a singleton.
    bool eliminate_endofunction_commutativity(quantifier* q, expr* body, expr_ref& result) {
        if (!is_forall(q) || q->get_num_decls() != 3)
            return false;
        expr *l, *r;
        if (!m.is_eq(body, l, r) || !a.is_select(l) || !a.is_select(r))
            return false;
        app* fl = to_app(l);
        app* gr = to_app(r);
        if (fl->get_num_args() != 2 || gr->get_num_args() != 2 ||
            !is_var(fl->get_arg(0)) || !is_var(gr->get_arg(0)) ||
            !a.is_select(fl->get_arg(1)) || !a.is_select(gr->get_arg(1)))
            return false;
        app* gl = to_app(fl->get_arg(1));
        app* fr = to_app(gr->get_arg(1));
        if (gl->get_num_args() != 2 || fr->get_num_args() != 2 ||
            fl->get_arg(0) != fr->get_arg(0) || gr->get_arg(0) != gl->get_arg(0) ||
            gl->get_arg(1) != fr->get_arg(1) || !is_var(gl->get_arg(1)))
            return false;
        unsigned f = to_var(fl->get_arg(0))->get_idx();
        unsigned g = to_var(gr->get_arg(0))->get_idx();
        unsigned x = to_var(gl->get_arg(1))->get_idx();
        if (f >= 3 || g >= 3 || x >= 3 || f == g || f == x || g == x)
            return false;
        sort* fs = fl->get_arg(0)->get_sort();
        sort* domain = gl->get_arg(1)->get_sort();
        if (gr->get_arg(0)->get_sort() != fs || !a.is_array(fs) ||
            get_array_arity(fs) != 1 || get_array_domain(fs, 0) != domain ||
            get_array_range(fs) != domain)
            return false;
        sort* sorts[] = { domain, domain };
        symbol names[] = { symbol("x"), symbol("y") };
        expr_ref x0(m.mk_var(0, domain), m), y1(m.mk_var(1, domain), m);
        expr_ref eq(m.mk_eq(x0, y1), m);
        result = m.mk_forall(2, sorts, names, eq);
        return true;
    }

    // Every argument is recoverable by a projection of the function.
    bool eliminate_congruence(quantifier* q, expr* body, expr_ref& result) {
        if (!is_forall(q) || q->get_num_decls() != 1)
            return false;
        expr *l, *r;
        if (!m.is_eq(body, l, r))
            return false;
        sort* s = q->get_decl_sort(0);
        ptr_vector<sort> doms;
        sort* range = flat_domains(s, doms);
        ptr_vector<expr> ls, rs;
        if (doms.empty() || doms.size() > 8 ||
            !var_app_args(l, 0, s, ls) || !var_app_args(r, 0, s, rs) ||
            ls.size() != doms.size() || rs.size() != doms.size())
            return false;
        for (unsigned i = 0; i < doms.size(); ++i) {
            expr_free_vars lf, rf;
            lf(ls[i]);
            rf(rs[i]);
            if (doms[i] != range || lf.contains(0) || rf.contains(0))
                return false;
        }
        expr_ref_vector eqs(m);
        for (unsigned i = 0; i < doms.size(); ++i)
            eqs.push_back(m.mk_eq(ls[i], rs[i]));
        expr_ref conjunction(mk_and(eqs), m);
        expr_free_vars fv;
        fv(conjunction);
        expr_ref_vector args(m);
        for (unsigned i = 0; i < fv.size(); ++i)
            args.push_back(i > 0 && fv.contains(i) ? (expr*)m.mk_var(i - 1, fv[i]) : (expr*)m.mk_true());
        var_subst subst(m, false);
        result = subst(conjunction, args.size(), args.data());
        return true;
    }

    bool reduce_quantifier(quantifier* q, expr* body, expr* const*, expr* const*, expr_ref& result, proof_ref&) {
        if (is_lambda(q) || m_count >= max_instances || get_num_exprs(body) > 512)
            return false;
        if (eliminate_endofunction_commutativity(q, body, result) ||
            eliminate_congruence(q, body, result))
            return true;
        // A second rewriting round sees quantifiers that already have an instance.
        expr_ref rebuilt(m.update_quantifier(q, body), m);
        if (m_instantiated.contains(rebuilt))
            return false;
        unsigned n = q->get_num_decls();
        expr_ref_vector ws(m);
        unsigned budget = 4000;
        if (n >= 2 && !m_hyps.empty() && find_joint_match(body, 0, q, ws, budget)) {
            expr_safe_replace rep(m);
            for (unsigned k = 0; k < n; ++k)
                if (ws.get(k)) {
                    rep.insert(m.mk_var(n - 1 - k, q->get_decl_sort(k)), ws.get(k));
                    IF_VERBOSE(3, verbose_stream() << "(tptp.joint-match-witness " << q->get_decl_name(k) << " " << mk_pp(ws.get(k), m) << ")\n");
                }
            expr_ref projected(m);
            rep(body, projected);
            expr_ref instance(m.update_quantifier(q, 0, nullptr, 0, nullptr, projected), m);
            result = is_forall(q) ? m.mk_and(rebuilt, instance) : m.mk_or(rebuilt, instance);
            ++m_count;
            m_instantiated.push_back(rebuilt);
            return true;
        }
        for (unsigned k = 0; k < n; ++k) {
            sort* s = q->get_decl_sort(k);
            ptr_vector<sort> fresh;
            expr_ref witness = mk_witness(body, n - 1 - k, s, fresh);
            if (!witness)
                continue;
            // The witness may mention fresh variables bound after the
            // original ones; they are the innermost binders of the instance.
            unsigned num_fresh = fresh.size();
            expr_ref shifted(body, m);
            if (num_fresh > 0) {
                var_shifter shift(m);
                shift(body, num_fresh, shifted);
            }
            expr_safe_replace rep(m);
            rep.insert(m.mk_var(n - 1 - k + num_fresh, s), witness);
            expr_ref projected(m);
            rep(shifted, projected);
            expr_ref original(m.update_quantifier(q, body), m);
            expr_ref instance(m);
            if (num_fresh == 0)
                instance = m.update_quantifier(q, 0, nullptr, 0, nullptr, projected);
            else {
                ptr_vector<sort> sorts;
                svector<symbol> names;
                for (unsigned j = 0; j < n; ++j) {
                    sorts.push_back(q->get_decl_sort(j));
                    names.push_back(q->get_decl_name(j));
                }
                for (unsigned j = 0; j < num_fresh; ++j) {
                    sorts.push_back(fresh[j]);
                    names.push_back(symbol("u"));
                }
                instance = m.mk_quantifier(q->get_kind(), sorts.size(), sorts.data(), names.data(), projected);
            }
            result = is_forall(q) ? m.mk_and(original, instance) : m.mk_or(original, instance);
            IF_VERBOSE(3, verbose_stream() << "(tptp.projection-instance " << q->get_decl_name(k) << " " << mk_pp(witness, m) << ")\n");
            ++m_count;
            m_instantiated.push_back(original);
            return true;
        }
        return false;
    }

    // The identity for F : A -> A, or the empty family lambda S. false for a
    // family K : (A -> Bool) -> Bool used as a guard K S of a bound set S, or
    // the pair lambda f. f u1 .. un with fresh us for P : (A1 -> .. -> An -> B)
    // -> B observed through closed functions (e.g. P (lambda x y. x)), or a
    // projection lambda as. ai for a congruence F ss = F ts, or lambda ys. t
    // for an equation F ys = t.
    expr_ref mk_witness(expr* body, unsigned idx, sort* s, ptr_vector<sort>& fresh) {
        if (!a.is_array(s) || get_array_arity(s) != 1)
            return expr_ref(m);
        sort* dom = get_array_domain(s, 0);
        // A witness verified against a hypothesis is preferred over guesses.
        if (expr_ref w = mk_match_witness(body, idx, s))
            return w;
        if (dom == get_array_range(s) && reaches_variable(body, s, dom)) {
            symbol y("y");
            return expr_ref(m.mk_lambda(1, &dom, &y, m.mk_var(0, dom)), m);
        }
        if (m.is_bool(get_array_range(s)) && a.is_array(dom) && m.is_bool(get_array_range(dom)) &&
            guards_variable(body, s, dom)) {
            symbol S("S");
            return expr_ref(m.mk_lambda(1, &dom, &S, m.mk_false()), m);
        }
        if (expr_ref w = mk_fact_witness(body, s, dom))
            return w;
        if (expr_ref w = mk_pair_witness(body, s, dom, fresh))
            return w;
        if (expr_ref w = mk_commutativity_projection(body, idx, s))
            return w;
        unsigned pos = 0;
        if (find_leibniz(body, idx, s, pos))
            return mk_projection(s, pos);
        unsigned budget = 4000;
        expr_ref w(m);
        if (find_equation(body, 0, idx, s, w, budget))
            return w;
        if (m.is_bool(get_array_range(s))) {
            if (!a.is_array(dom) && applied_only_to_variables(body, idx))
                if (expr* c = find_constant(body, dom)) {
                    symbol z("z");
                    expr_ref w(m.mk_lambda(1, &dom, &z, m.mk_eq(m.mk_var(0, dom), c)), m);
                    IF_VERBOSE(3, verbose_stream() << "(tptp.singleton-witness " << mk_pp(w, m) << ")\n");
                    return w;
                }
            budget = 4000;
            if (expr_ref g = mk_guard_witness(body, 0, idx, s, budget))
                return g;
        }
        return expr_ref(m);
    }

    // A projection refutes commutativity when two distinct arguments exist.
    expr_ref mk_commutativity_projection(expr* body, unsigned idx, sort* s) {
        sort* first = get_array_domain(s, 0);
        sort* tail = get_array_range(s);
        if (!a.is_array(first) || !a.is_array(tail) || get_array_arity(tail) != 1 ||
            get_array_domain(tail, 0) != first || get_array_range(tail) != first)
            return expr_ref(m);
        unsigned budget = 4000;
        auto visit = [&](expr* l, expr* r, unsigned d) {
            ptr_vector<expr> ls, rs;
            return var_app_args(l, idx + d, s, ls) && var_app_args(r, idx + d, s, rs) &&
                ls.size() == 2 && rs.size() == 2 && ls[0] == rs[1] && ls[1] == rs[0] &&
                ls[0] != ls[1] && is_var(ls[0]) && is_var(ls[1]) &&
                to_var(ls[0])->get_idx() < d && to_var(ls[1])->get_idx() < d;
        };
        if (!find_in_formula(body, 0, budget, visit))
            return expr_ref(m);
        symbol name("x");
        expr_ref inner(m.mk_lambda(1, &first, &name, m.mk_var(1, first)), m);
        return expr_ref(m.mk_lambda(1, &first, &name, inner), m);
    }

    // The first uninterpreted constant of sort s in e. Superposition provers
    // reach the singleton {c} by Leibniz equality elimination, which turns a
    // set variable S into (= X) and imitation then picks X := c.
    expr* find_constant(expr* e, sort* s) {
        for (expr* t : subterms::all(expr_ref(e, m)))
            if (is_app(t) && to_app(t)->get_num_args() == 0 && to_app(t)->get_family_id() == null_family_id &&
                t->get_sort() == s)
                return t;
        return nullptr;
    }

    // Whether the binder var(idx) is applied in e only to variables, i.e.
    // observed only through universal membership guards. Induction
    // predicates, applied to terms such as P 0 or P (s x), are excluded:
    // a singleton instance of an induction axiom only adds noise.
    bool applied_only_to_variables(expr* e, unsigned idx) {
        bool applied = false;
        unsigned budget = 4000;
        return only_variable_arguments(e, idx, applied, budget) && applied;
    }

    bool only_variable_arguments(expr* e, unsigned idx, bool& applied, unsigned& budget) {
        if (budget == 0)
            return false;
        --budget;
        if (is_quantifier(e))
            return only_variable_arguments(to_quantifier(e)->get_expr(), idx + to_quantifier(e)->get_num_decls(), applied, budget);
        if (!is_app(e))
            return true;
        if (a.is_select(e) && to_app(e)->get_num_args() == 2 && is_var(to_app(e)->get_arg(0)) &&
            to_var(to_app(e)->get_arg(0))->get_idx() == idx) {
            if (!is_var(to_app(e)->get_arg(1)))
                return false;
            applied = true;
            return true;
        }
        for (expr* arg : *to_app(e))
            if (!only_variable_arguments(arg, idx, applied, budget))
                return false;
        return true;
    }

    // For a set binder M guarding a universal forall gs. M g1 & .. => C, the
    // conjuncts psi(g) of C that mention a single guarded variable g, neither
    // M nor other variables bound below M, give M := lambda x. psi(x): the
    // members of M are required to satisfy psi. E.g. the closure condition
    // forall G H. M G & M H => M (G o H) & (forall y. P y => P (G y)) gives
    // M := lambda G. forall y. P y => P (G y), the P-preserving functions.
    expr_ref mk_guard_witness(expr* e, unsigned d, unsigned idx, sort* s, unsigned& budget) {
        if (budget == 0 || !m.is_bool(e))
            return expr_ref(m);
        --budget;
        if (is_quantifier(e)) {
            if (is_lambda(e))
                return expr_ref(m);
            quantifier* q = to_quantifier(e);
            unsigned k = q->get_num_decls();
            if (expr_ref w = guard_comprehension(q->get_expr(), d + k, k, idx, s))
                return w;
            return mk_guard_witness(q->get_expr(), d + k, idx, s, budget);
        }
        if (m.is_not(e) || m.is_and(e) || m.is_or(e) || m.is_implies(e))
            for (expr* arg : *to_app(e))
                if (expr_ref w = mk_guard_witness(arg, d, idx, s, budget))
                    return w;
        return expr_ref(m);
    }

    void flatten_clause(expr* e, bool neg, ptr_vector<expr>& guards, ptr_vector<expr>& concls) {
        expr *a1, *a2;
        if (m.is_not(e, a1))
            flatten_clause(a1, !neg, guards, concls);
        else if (!neg && m.is_or(e))
            for (expr* arg : *to_app(e))
                flatten_clause(arg, false, guards, concls);
        else if (neg && m.is_and(e))
            for (expr* arg : *to_app(e))
                flatten_clause(arg, true, guards, concls);
        else if (!neg && m.is_implies(e, a1, a2)) {
            flatten_clause(a1, true, guards, concls);
            flatten_clause(a2, false, guards, concls);
        }
        else if (neg)
            guards.push_back(e);
        else
            concls.push_back(e);
    }

    // body is the body of a quantifier with k decls, at depth d below M's body.
    expr_ref guard_comprehension(expr* body, unsigned d, unsigned k, unsigned idx, sort* s) {
        ptr_vector<expr> guards, concls;
        flatten_clause(body, false, guards, concls);
        unsigned mvar = idx + d;
        sort* dom = get_array_domain(s, 0);
        uint_set guarded;
        for (expr* g : guards)
            if (a.is_select(g) && to_app(g)->get_num_args() == 2 && is_var(to_app(g)->get_arg(0)) &&
                to_var(to_app(g)->get_arg(0))->get_idx() == mvar && is_var(to_app(g)->get_arg(1)) &&
                to_var(to_app(g)->get_arg(1))->get_idx() < k)
                guarded.insert(to_var(to_app(g)->get_arg(1))->get_idx());
        if (guarded.empty())
            return expr_ref(m);
        expr_ref_vector parts(m);
        ptr_vector<expr> conjuncts;
        for (expr* c : concls) {
            conjuncts.reset();
            conjuncts.push_back(c);
            for (unsigned i = 0; i < conjuncts.size(); ++i) {
                expr* psi = conjuncts[i];
                if (m.is_and(psi)) {
                    for (expr* arg : *to_app(psi))
                        conjuncts.push_back(arg);
                    continue;
                }
                used_vars uv;
                uv.process(psi);
                unsigned g = UINT_MAX;
                bool ok = true;
                for (unsigned j = 0; ok && j < uv.get_max_found_var_idx_plus_1(); ++j) {
                    if (!uv.get(j))
                        continue;
                    if (j == mvar || (j < d && !guarded.contains(j)) || (j < d && g != UINT_MAX && g != j))
                        ok = false;
                    else if (j < d)
                        g = j;
                }
                if (!ok || g == UINT_MAX)
                    continue;
                // The guarded variable becomes the lambda binder; variables
                // bound above the quantifier move to depth 0 below M.
                expr_ref_vector subst(m);
                for (unsigned j = 0; j < uv.get_max_found_var_idx_plus_1(); ++j) {
                    sort* srt = uv.get(j) ? uv.get(j) : m.mk_bool_sort();
                    subst.push_back(j == g ? m.mk_var(0, dom) : j >= d ? m.mk_var(j - d + 1, srt) : m.mk_var(0, srt));
                }
                var_subst vs(m, false);
                parts.push_back(vs(psi, subst.size(), subst.data()));
            }
        }
        if (parts.empty())
            return expr_ref(m);
        symbol x("x");
        expr_ref w(m.mk_lambda(1, &dom, &x, mk_and(parts)), m);
        IF_VERBOSE(3, verbose_stream() << "(tptp.guard-witness " << mk_pp(w, m) << ")\n");
        return w;
    }

    // Collects the argument sorts of all (curried) levels of s and its final range.
    sort* flat_domains(sort* s, ptr_vector<sort>& doms) {
        doms.reset();
        while (a.is_array(s)) {
            for (unsigned j = 0; j < get_array_arity(s); ++j)
                doms.push_back(get_array_domain(s, j));
            s = get_array_range(s);
        }
        return s;
    }

    // Arguments of t if t applies var(fidx) of sort s, over all curried levels.
    bool var_app_args(expr* t, unsigned fidx, sort* s, ptr_vector<expr>& args) {
        args.reset();
        while (a.is_select(t)) {
            app* sel = to_app(t);
            for (unsigned j = sel->get_num_args(); j-- > 1;)
                args.push_back(sel->get_arg(j));
            t = sel->get_arg(0);
        }
        args.reverse();
        return !args.empty() && is_var(t) && to_var(t)->get_idx() == fidx && t->get_sort() == s;
    }

    // The projection lambda a1 .. an. ai of sort s.
    expr_ref mk_projection(sort* s, unsigned i) {
        ptr_vector<sort> doms;
        flat_domains(s, doms);
        unsigned n = doms.size();
        expr_ref body(m.mk_var(n - 1 - i, doms[i]), m);
        ptr_vector<sort> levels;
        for (sort* l = s; a.is_array(l); l = get_array_range(l))
            levels.push_back(l);
        for (unsigned j = levels.size(); j-- > 0;) {
            sort* l = levels[j];
            unsigned k = get_array_arity(l);
            svector<symbol> names(k, symbol("a"));
            ptr_vector<sort> ds;
            for (unsigned j2 = 0; j2 < k; ++j2)
                ds.push_back(get_array_domain(l, j2));
            body = m.mk_lambda(k, ds.data(), names.data(), body);
        }
        IF_VERBOSE(3, verbose_stream() << "(tptp.leibniz-projection " << mk_pp(body, m) << ")\n");
        return body;
    }

    // Visits the Boolean structure of e, including nested quantifiers, at
    // binder depth d below the body of the binder var(idx).
    template<typename Visit>
    bool find_in_formula(expr* e, unsigned d, unsigned& budget, Visit& visit) {
        if (budget == 0 || !m.is_bool(e))
            return false;
        --budget;
        if (is_quantifier(e)) {
            if (is_lambda(e))
                return false;
            quantifier* q = to_quantifier(e);
            return find_in_formula(q->get_expr(), d + q->get_num_decls(), budget, visit);
        }
        expr *l, *r;
        if (m.is_eq(e, l, r) && !m.is_bool(l))
            return visit(l, r, d);
        if (m.is_not(e) || m.is_and(e) || m.is_or(e) || m.is_implies(e) || m.is_iff(e) || m.is_ite(e) || m.is_eq(e))
            for (expr* arg : *to_app(e))
                if (find_in_formula(arg, d, budget, visit))
                    return true;
        return false;
    }

    // A Leibniz-style congruence forall F. F ss = F ts, whose body is an
    // equation between full applications of the binder F of sort
    // A1 -> .. -> An -> B, differing at a position i with Ai = B. The
    // projection lambda as. ai turns it into si = ti. Equations nested deeper
    // in the body are laws of F, such as commutativity F x y = F y x, where
    // a projection would only add noise.
    bool find_leibniz(expr* body, unsigned idx, sort* s, unsigned& pos) {
        ptr_vector<sort> doms;
        sort* range = flat_domains(s, doms);
        if (doms.empty() || doms.size() > 8)
            return false;
        m.is_not(body, body);
        expr *l, *r;
        ptr_vector<expr> largs, rargs;
        if (!m.is_eq(body, l, r) || !var_app_args(l, idx, s, largs) || !var_app_args(r, idx, s, rargs) ||
            largs.size() != doms.size() || rargs.size() != doms.size())
            return false;
        for (unsigned i = 0; i < doms.size(); ++i)
            if (largs[i] != rargs[i] && doms[i] == range) {
                pos = i;
                return true;
            }
        return false;
    }

    // An equation F ys = t, for distinct variables ys bound inside the body
    // and t without F, yields F := lambda ys. t. Other variables of t that are
    // bound inside the body are replaced by an argument of the same sort.
    bool find_equation(expr* body, unsigned d0, unsigned idx, sort* s, expr_ref& w, unsigned& budget) {
        ptr_vector<expr> args;
        auto visit = [&](expr* l, expr* r, unsigned d) {
            for (unsigned i = 0; i < 2; ++i, std::swap(l, r))
                if (var_app_args(l, idx + d, s, args) && is_pattern(args, d) && abstract(args, r, d, s, w, true))
                    return true;
            return false;
        };
        return find_in_formula(body, d0, budget, visit);
    }

    // Matches a quantified subformula of the body against an asserted
    // hypothesis, treating F as a higher-order pattern variable: the first
    // occurrence F y1 .. yn, with distinct variables ys bound inside the
    // subformula, against a term t yields F := lambda ys. t. Other
    // occurrences, including non-patterns such as F (s x), are skipped while
    // matching; the beta-reduced instance must then equal the hypothesis.
    // E.g. the goal exists A. forall x. A x <=> not A (s x) matches the
    // hypothesis forall x. q x <=> not q (s x) for a formula q, giving
    // A := lambda x. q x.
    expr_ref mk_match_witness(expr* body, unsigned idx, sort* s) {
        if (m_hyps.empty())
            return expr_ref(m);
        unsigned budget = 4000;
        expr_ref w(m);
        if (find_match(body, 0, idx, s, w, budget))
            return w;
        return expr_ref(m);
    }

    // Searches the subformulas of e, at binder depth d below the body.
    bool find_match(expr* e, unsigned d, unsigned idx, sort* s, expr_ref& w, unsigned& budget) {
        if (budget == 0 || !m.is_bool(e) || !has_free_vars(e))
            return false;
        if (is_quantifier(e) && !is_lambda(e)) {
            for (expr* h : m_hyps) {
                w = nullptr;
                if (match(e, h, 0, idx + d, s, w, budget) && w && verify(e, h, idx + d, w, budget))
                    return true;
                if (budget == 0)
                    return false;
            }
            quantifier* q = to_quantifier(e);
            return find_match(q->get_expr(), d + q->get_num_decls(), idx, s, w, budget);
        }
        if (m.is_not(e) || m.is_and(e) || m.is_or(e) || m.is_implies(e) || m.is_iff(e) || m.is_ite(e) ||
            (m.is_eq(e) && m.is_bool(to_app(e)->get_arg(0))))
            for (expr* arg : *to_app(e))
                if (find_match(arg, d, idx, s, w, budget))
                    return true;
        return false;
    }

    // Structural matching of p (where F is var(fidx + local depth)) against
    // a subterm t of a closed hypothesis, both at local binder depth depth.
    bool match(expr* p, expr* t, unsigned depth, unsigned fidx, sort* s, expr_ref& w, unsigned& budget) {
        if (budget == 0)
            return false;
        --budget;
        if (p == t)
            return true;
        if (p->get_sort() != t->get_sort())
            return false;
        ptr_vector<expr> args;
        expr* h = p;
        while (a.is_select(h) && to_app(h)->get_num_args() == 2) {
            args.push_back(to_app(h)->get_arg(1));
            h = to_app(h)->get_arg(0);
        }
        if (is_var(h) && to_var(h)->get_idx() == fidx + depth && h->get_sort() == s && !args.empty()) {
            if (w)
                return true;
            args.reverse();
            // Occurrences that are not patterns, such as F (s x), are
            // skipped; a later pattern occurrence F x determines F.
            if (!abstract(args, t, depth, s, w)) {
                // F ss against c ts with a closed head c of the same sort and
                // matching arguments, e.g. Q (S u) against N (S n), gives F := c.
                ptr_vector<expr> targs;
                expr* th = t;
                while (a.is_select(th) && to_app(th)->get_num_args() == 2) {
                    targs.push_back(to_app(th)->get_arg(1));
                    th = to_app(th)->get_arg(0);
                }
                targs.reverse();
                if (th->get_sort() == s && targs.size() == args.size() && !has_free_vars(th)) {
                    expr_ref none(m.mk_true(), m);
                    bool ok = true;
                    for (unsigned j = 0; ok && j < args.size(); ++j)
                        ok = match(args[j], targs[j], depth, fidx, s, none, budget);
                    if (ok) {
                        w = th;
                        IF_VERBOSE(3, verbose_stream() << "(tptp.head-match-witness " << mk_pp(th, m) << ")\n");
                        return true;
                    }
                }
                return !is_pattern(args, depth);
            }
            return true;
        }
        // In a joint match, applications of the other binders are matched
        // separately and checked by the joint verification.
        if (is_var(h) && !args.empty() && to_var(h)->get_idx() >= depth + m_wild_lo &&
            to_var(h)->get_idx() < depth + m_wild_hi)
            return true;
        if (is_var(p) || is_var(t))
            return false;
        if (is_quantifier(p) && is_quantifier(t)) {
            quantifier* qp = to_quantifier(p);
            quantifier* qt = to_quantifier(t);
            if (qp->get_kind() != qt->get_kind() || qp->get_num_decls() != qt->get_num_decls())
                return false;
            for (unsigned i = 0; i < qp->get_num_decls(); ++i)
                if (qp->get_decl_sort(i) != qt->get_decl_sort(i))
                    return false;
            return match(qp->get_expr(), qt->get_expr(), depth + qp->get_num_decls(), fidx, s, w, budget);
        }
        if (!is_app(p) || !is_app(t) || to_app(p)->get_decl() != to_app(t)->get_decl() ||
            to_app(p)->get_num_args() != to_app(t)->get_num_args())
            return false;
        app* ap = to_app(p);
        app* at = to_app(t);
        expr_ref saved(w, m);
        bool ok = true;
        for (unsigned i = 0; ok && i < ap->get_num_args(); ++i)
            ok = match(ap->get_arg(i), at->get_arg(i), depth, fidx, s, w, budget);
        if (ok)
            return true;
        if (ap->get_num_args() != 2 || !(m.is_eq(ap) || m.is_iff(ap) || m.is_and(ap) || m.is_or(ap)))
            return false;
        w = saved;
        if (match(ap->get_arg(0), at->get_arg(1), depth, fidx, s, w, budget) &&
            match(ap->get_arg(1), at->get_arg(0), depth, fidx, s, w, budget))
            return true;
        w = saved;
        return false;
    }

    // Checks that p[F := w], beta-reduced, is the hypothesis h, so that
    // skipped occurrences of F agree with the witness.
    bool verify(expr* p, expr* h, unsigned fidx, expr* w, unsigned& budget) {
        used_vars uv;
        uv.process(p);
        for (unsigned i = 0; i < uv.get_max_found_var_idx_plus_1(); ++i)
            if (uv.get(i) && i != fidx)
                return false;
        expr_ref_vector subst(m);
        for (unsigned i = 0; i <= fidx; ++i)
            subst.push_back(i == fidx ? w : m.mk_var(i, m.mk_bool_sort()));
        var_subst vs(m, false);
        expr_ref inst = vs(p, subst.size(), subst.data());
        expr_ref hyp(h, m);
        th_rewriter rw(m);
        rw(inst);
        rw(hyp);
        expr_ref none(m.mk_true(), m);
        return match(inst, hyp, 0, UINT_MAX / 2, w->get_sort(), none, budget);
    }

    bool is_pattern(ptr_vector<expr> const& args, unsigned depth) {
        for (unsigned j = 0; j < args.size(); ++j) {
            if (!is_var(args[j]) || to_var(args[j])->get_idx() >= depth)
                return false;
            for (unsigned i = 0; i < j; ++i)
                if (args[i] == args[j])
                    return false;
        }
        return true;
    }

    // Builds lambda ys. t for distinct local variables ys covering the free
    // variables of t, provided the lambda has sort s. With fill, other local
    // variables of t are replaced by an argument of the same sort.
    bool abstract(ptr_vector<expr> const& args, expr* t, unsigned depth, sort* s, expr_ref& w, bool fill = false) {
        unsigned n = args.size();
        expr_ref_vector subst(m);
        subst.resize(depth);
        for (unsigned j = 0; j < n; ++j) {
            if (!is_var(args[j]) || to_var(args[j])->get_idx() >= depth || subst.get(to_var(args[j])->get_idx()))
                return false;
            subst[to_var(args[j])->get_idx()] = m.mk_var(n - 1 - j, args[j]->get_sort());
        }
        used_vars uv;
        uv.process(t);
        for (unsigned i = 0; i < uv.get_max_found_var_idx_plus_1(); ++i) {
            if (!uv.get(i) || (i < depth && subst.get(i)))
                continue;
            if (!fill || i >= depth)
                return false;
            for (unsigned j = 0; j < n && !subst.get(i); ++j)
                if (args[j]->get_sort() == uv.get(i))
                    subst[i] = m.mk_var(n - 1 - j, uv.get(i));
            if (!subst.get(i))
                return false;
        }
        for (unsigned i = 0; i < depth; ++i)
            if (!subst.get(i))
                subst[i] = m.mk_var(i, m.mk_bool_sort());
        var_subst vs(m, false);
        expr_ref r = vs(t, subst.size(), subst.data());
        for (unsigned j = n; j-- > 0;) {
            sort* srt = args[j]->get_sort();
            symbol x("x");
            r = m.mk_lambda(1, &srt, &x, r);
        }
        if (r->get_sort() != s)
            return false;
        w = r;
        IF_VERBOSE(3, verbose_stream() << "(tptp.match-witness " << mk_pp(w, m) << ")\n");
        return true;
    }

    expr_ref mk_pair_witness(expr* body, sort* s, sort* dom, ptr_vector<sort>& fresh) {
        static constexpr unsigned max_components = 4;
        sort* r = dom;
        while (a.is_array(r)) {
            for (unsigned j = 0; j < get_array_arity(r); ++j)
                fresh.push_back(get_array_domain(r, j));
            r = get_array_range(r);
        }
        if (r != get_array_range(s) || fresh.empty() || fresh.size() > max_components ||
            !observed_by_closed_functions(body, s)) {
            fresh.reset();
            return expr_ref(m);
        }
        // Under lambda f, fresh variable j (of num_fresh innermost binders) is
        // var(num_fresh - j), since f is var(0).
        unsigned num_fresh = fresh.size(), j = 0;
        expr_ref t(m.mk_var(0, dom), m);
        for (sort* level = dom; a.is_array(level); level = get_array_range(level)) {
            ptr_vector<expr> args;
            args.push_back(t);
            for (unsigned i = 0; i < get_array_arity(level); ++i, ++j)
                args.push_back(m.mk_var(num_fresh - j, fresh[j]));
            t = a.mk_select(args.size(), args.data());
        }
        symbol f("f");
        return expr_ref(m.mk_lambda(1, &dom, &f, t), m);
    }

    bool observed_by_closed_functions(expr* body, sort* s) {
        bool found = false;
        for (expr* t : subterms::all(expr_ref(body, m))) {
            if (!a.is_select(t) || !is_var(to_app(t)->get_arg(0)) || to_app(t)->get_arg(0)->get_sort() != s)
                continue;
            if (to_app(t)->get_num_args() != 2 || !is_lambda(to_app(t)->get_arg(1)) ||
                has_free_vars(to_app(t)->get_arg(1)))
                return false;
            found = true;
        }
        return found;
    }

    bool guards_variable(expr* body, sort* s, sort* dom) {
        for (expr* t : subterms::all(expr_ref(body, m)))
            if (a.is_select(t) && to_app(t)->get_num_args() == 2 && is_var(to_app(t)->get_arg(0)) &&
                to_app(t)->get_arg(0)->get_sort() == s && is_var(to_app(t)->get_arg(1)) &&
                to_app(t)->get_arg(1)->get_sort() == dom)
                return true;
        return false;
    }
};

// Vampire's injectivity rule: an axiom forall x y. f x = f y => x = y gives a
// fresh left inverse g with forall x. g (f x) = x. The extension is
// conservative since sorts are nonempty, and g is a closed witness for goals
// such as exists G. forall x. G (f x) = x.
class tptp_injectivity_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_inverses = 4;
    array_util a;
    obj_hashtable<expr> m_done;
    expr_ref_vector m_pinned;

    // The function F of an application F x of a closed function, as an array
    // select or an uninterpreted unary function.
    expr* function_of(expr* t, unsigned idx) {
        if (a.is_select(t) && to_app(t)->get_num_args() == 2) {
            expr* f = to_app(t)->get_arg(0);
            expr* x = to_app(t)->get_arg(1);
            if (is_var(x) && to_var(x)->get_idx() == idx && !has_free_vars(f) && get_array_arity(f->get_sort()) == 1)
                return f;
            return nullptr;
        }
        if (is_app(t) && to_app(t)->get_num_args() == 1 && is_uninterp(t)) {
            expr* x = to_app(t)->get_arg(0);
            if (is_var(x) && to_var(x)->get_idx() == idx)
                return t;
        }
        return nullptr;
    }

    void add_inverse(expr* f) {
        if (!is_forall(f) || to_quantifier(f)->get_num_decls() != 2 || m_done.size() >= max_inverses)
            return;
        quantifier* q = to_quantifier(f);
        sort* s = q->get_decl_sort(0);
        if (s != q->get_decl_sort(1))
            return;
        expr *body = q->get_expr(), *lhs, *rhs, *eq, *t1, *t2, *u, *v;
        if (!m.is_or(body, lhs, rhs))
            return;
        if (!m.is_not(lhs, eq))
            std::swap(lhs, rhs);
        if (!m.is_not(lhs, eq) || !m.is_eq(eq, t1, t2) || !m.is_eq(rhs, u, v))
            return;
        if (!is_var(u) || !is_var(v) || u == v || u->get_sort() != s)
            return;
        unsigned iu = to_var(u)->get_idx(), iv = to_var(v)->get_idx();
        expr* fu = function_of(t1, iu);
        expr* fv = function_of(t2, iv);
        if (!fu || !fv) {
            fu = function_of(t2, iu);
            fv = function_of(t1, iv);
        }
        if (!fu || !fv)
            return;
        // f is the array F, or the declaration of the unary application f(x).
        bool is_array_fn = a.is_select(t1);
        if (is_array_fn ? fu != fv : to_app(fu)->get_decl() != to_app(fv)->get_decl())
            return;
        // Key array functions by themselves and unary functions by an
        // application to a fixed variable.
        expr* key = is_array_fn ? fu : m.mk_app(to_app(fu)->get_decl(), m.mk_var(0, s));
        if (m_done.contains(key))
            return;
        m_pinned.push_back(key);
        m_done.insert(key);
        sort* range = is_array_fn ? get_array_range(fu->get_sort()) : fu->get_sort();
        sort* inv_sort = a.mk_array_sort(range, s);
        func_decl* inv = m.mk_fresh_func_decl("inv", 0, nullptr, inv_sort, false);
        m_fmls.model_trail().hide(inv);
        expr_ref x(m.mk_var(0, s), m);
        expr_ref fx(is_array_fn ? a.mk_select(fu, x) : m.mk_app(to_app(fu)->get_decl(), x.get()), m);
        expr_ref inv_fx(a.mk_select(m.mk_const(inv), fx), m);
        symbol name("x");
        expr_ref ax(m.mk_forall(1, &s, &name, m.mk_eq(inv_fx, x)), m);
        IF_VERBOSE(3, verbose_stream() << "(tptp.injective-inverse " << mk_pp(ax, m) << ")\n");
        m_fmls.add(dependent_expr(m, ax, nullptr, nullptr));
    }

    void visit(expr* f) {
        if (m.is_and(f)) {
            for (expr* arg : *to_app(f))
                visit(arg);
            return;
        }
        add_inverse(f);
    }

public:
    tptp_injectivity_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s), a(m), m_pinned(m) {}

    char const* name() const override { return "tptp-injectivity"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        unsigned tail = qtail();
        for (unsigned i = qhead(); i < tail; ++i)
            if (!m_fmls[i].dep())
                visit(m_fmls[i].fml());
    }
};

class tptp_projection_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_problem_size = 300;
public:
    tptp_projection_simplifier(ast_manager& m, dependent_expr_state& s) : dependent_expr_simplifier(m, s) {}
    char const* name() const override { return "tptp-projection"; }
    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        tptp_projection_cfg cfg(m);
        rewriter_tpl<tptp_projection_cfg> rw(m, false, cfg);
        th_rewriter rewrite(m);
        expr_ref r(m);
        proof_ref pr(m);
        // Projection instances help small puzzles; in large axiom libraries
        // (e.g. image definitions in set theory) they only perturb search.
        unsigned size = 0;
        for (unsigned i = qhead(); i < qtail(); ++i)
            size += get_num_exprs(m_fmls[i].fml());
        if (size > max_problem_size)
            return;
        for (unsigned i = qhead(); i < qtail(); ++i)
            if (!m_fmls[i].dep() && !has_free_vars(m_fmls[i].fml())) {
                cfg.add_fact(m_fmls[i].fml());
                cfg.add_hypothesis(m_fmls[i].fml());
            }
        for (unsigned i = qhead(); i < qtail(); ++i) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep() || !has_quantifiers(f) || has_free_vars(f))
                continue;
            rw(f, r, pr);
            if (r == f)
                continue;
            rewrite(r);
            // Beta-reducing an instance can equate lambdas, e.g.
            // (lambda G. G x x) = (lambda G. G y y), which the rewriter
            // expands by extensionality to forall G. G x x = G y y. One more
            // round gives such new universals their witnesses.
            rewriter_tpl<tptp_projection_cfg> rw2(m, false, cfg);
            expr_ref r2(m);
            rw2(r, r2, pr);
            if (r2 != r) {
                r = r2;
                rewrite(r);
            }
            m_fmls.update(i, dependent_expr(m, r, nullptr, m_fmls[i].dep()));
        }
    }
};

// A top-level universal whose variables occur only as arguments of built-in
// operators such as equality, e.g. the case split
// forall x. x = 1 or exists w. x = 1 + w, has no trigger: E-matching never
// instantiates it, while superposition provers use it by unifying x with any
// term. Top-level witnesses of equations, such as exists u. y = x + u, are
// Skolemized to fresh constants, which preserves satisfiability, and the
// universal is instantiated with these witnesses: they are known only
// through their equation, so the case split is what relates them to other
// terms.
class tptp_untriggered_instance_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_formulas = 32;
    static constexpr unsigned max_constants = 16;
    static constexpr unsigned max_instances = 32;

    // Does var(idx), at binder depth d, occur as an argument of an
    // uninterpreted function or array select in e?
    bool occurs_in_app(expr* e, unsigned idx, unsigned d, bool& occurs) {
        if (is_var(e)) {
            occurs |= to_var(e)->get_idx() == idx + d;
            return false;
        }
        if (is_quantifier(e)) {
            quantifier* q = to_quantifier(e);
            return occurs_in_app(q->get_expr(), idx, d + q->get_num_decls(), occurs);
        }
        app* a = to_app(e);
        bool basic = a->get_family_id() == m.get_basic_family_id();
        for (expr* arg : *a) {
            if (!basic && is_var(arg) && to_var(arg)->get_idx() == idx + d)
                return true;
            if (occurs_in_app(arg, idx, d, occurs))
                return true;
        }
        return false;
    }

    bool is_uninterpreted_sort(sort* s) const { return m.is_uninterp(s); }

    // f is universal over the decls of the result: forall q, or not (exists q).
    quantifier* as_universal(expr* f, bool& negated) {
        expr* g;
        negated = m.is_not(f, g);
        if (negated && is_exists(g))
            return to_quantifier(g);
        if (!negated && is_forall(f))
            return to_quantifier(f);
        return nullptr;
    }

    bool has_lambda(expr* e) {
        for (expr* t : subterms::all(expr_ref(e, m)))
            if (is_lambda(t))
                return true;
        return false;
    }

    bool is_untriggered(quantifier* q) {
        unsigned n = q->get_num_decls();
        if (n > 2 || get_num_exprs(q) > 512 || has_lambda(q->get_expr()))
            return false;
        for (unsigned k = 0; k < n; ++k) {
            bool occurs = false;
            if (!is_uninterpreted_sort(q->get_decl_sort(k)) || occurs_in_app(q->get_expr(), n - 1 - k, 0, occurs) || !occurs)
                return false;
        }
        return true;
    }

public:
    tptp_untriggered_instance_simplifier(ast_manager& m, dependent_expr_state& s) : dependent_expr_simplifier(m, s) {}

    char const* name() const override { return "tptp-untriggered-instance"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled() || qtail() - qhead() > max_formulas)
            return;
        obj_hashtable<sort> demand;
        unsigned_vector candidates;
        for (unsigned i : indices()) {
            if (m_fmls[i].dep())
                return;
            bool negated;
            quantifier* q = as_universal(m_fmls[i].fml(), negated);
            if (!q || !is_untriggered(q))
                continue;
            candidates.push_back(i);
            for (unsigned k = 0; k < q->get_num_decls(); ++k)
                demand.insert(q->get_decl_sort(k));
        }
        if (candidates.empty())
            return;
        // Skolemize top-level existentials over the demanded sorts; their
        // witnesses are the instantiation terms.
        var_subst subst(m);
        expr_ref_vector pinned(m);
        obj_map<sort, ptr_vector<expr>> constants;
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            expr* g;
            bool negated = m.is_not(f, g);
            quantifier* ex = nullptr;
            if (!negated && is_exists(f))
                ex = to_quantifier(f);
            else if (negated && is_forall(g))
                ex = to_quantifier(g);
            if (!ex || ex->get_num_decls() > 4)
                continue;
            // Only witnesses of equations such as exists u. y = x + u, whose
            // constant the case split can relate to other terms.
            expr* eq = ex->get_expr();
            if (negated && !m.is_not(eq, eq))
                continue;
            if (!m.is_eq(eq) || m.is_bool(to_app(eq)->get_arg(0)))
                continue;
            bool demanded = true;
            for (unsigned k = 0; k < ex->get_num_decls(); ++k)
                demanded &= demand.contains(ex->get_decl_sort(k));
            if (!demanded)
                continue;
            expr_ref_vector consts(m);
            for (unsigned k = 0; k < ex->get_num_decls(); ++k) {
                consts.push_back(m.mk_fresh_const(ex->get_decl_name(k).str(), ex->get_decl_sort(k)));
                pinned.push_back(consts.back());
                constants.insert_if_not_there(consts.back()->get_sort(), ptr_vector<expr>()).push_back(consts.back());
            }
            expr_ref body = subst(ex->get_expr(), consts);
            if (negated)
                body = m.mk_not(body);
            m_fmls.update(i, dependent_expr(m, body, nullptr, nullptr));
        }
        if (constants.empty())
            return;
        for (unsigned i : candidates) {
            bool negated;
            quantifier* q = as_universal(m_fmls[i].fml(), negated);
            unsigned n = q->get_num_decls();
            ptr_vector<ptr_vector<expr>> domains;
            unsigned total = 1;
            for (unsigned k = 0; k < n; ++k) {
                auto* entry = constants.find_core(q->get_decl_sort(k));
                if (!entry || entry->get_data().m_value.size() > max_constants) {
                    total = 0;
                    break;
                }
                domains.push_back(&entry->get_data().m_value);
                total *= domains.back()->size();
            }
            if (total == 0 || total > max_instances)
                continue;
            IF_VERBOSE(3, verbose_stream() << "(tptp.untriggered-instances " << total << ")\n");
            expr_ref_vector args(m);
            for (unsigned t = 0; t < total; ++t) {
                args.reset();
                for (unsigned k = 0, rest = t; k < n; ++k) {
                    args.push_back((*domains[k])[rest % domains[k]->size()]);
                    rest /= domains[k]->size();
                }
                expr_ref inst = subst(q->get_expr(), args);
                if (negated)
                    inst = m.mk_not(inst);
                m_fmls.add(dependent_expr(m, inst, nullptr, nullptr));
            }
        }
    }
};

// An equation between Boolean formulas whose sides agree up to pushing
// negations inward, e.g. (not exists A. P A and Q A) = (forall A. not P A or
// not Q A), is true; when one side agrees with the negation of the other,
// as for an alternative definition stated in negated form, it is false.
// Quantifier bodies are compared through matching binder structure, so bound
// variables coincide, and other atoms must be identical.
struct tptp_polarity_equivalence_cfg : public default_rewriter_cfg {
    ast_manager& m;
    tptp_polarity_equivalence_cfg(ast_manager& m) : m(m) {}

    // Decompose e^p (e if p, not e otherwise) as a conjunction or disjunction
    // of arguments with polarities.
    bool decompose(expr* e, bool p, bool& conj, ptr_buffer<expr>& args, bool_vector& pols) {
        expr *x, *y;
        if (m.is_and(e) || m.is_or(e)) {
            conj = m.is_and(e) ? p : !p;
            for (expr* arg : *to_app(e)) {
                args.push_back(arg);
                pols.push_back(p);
            }
            return true;
        }
        if (m.is_implies(e, x, y)) {
            conj = !p;
            args.push_back(x);
            pols.push_back(!p);
            args.push_back(y);
            pols.push_back(p);
            return true;
        }
        return false;
    }

    bool polar_equal(expr* a, bool pa, expr* b, bool pb) {
        expr* x;
        while (m.is_not(a, x)) { a = x; pa = !pa; }
        while (m.is_not(b, x)) { b = x; pb = !pb; }
        if (a == b)
            return pa == pb;
        if (is_quantifier(a) && is_quantifier(b)) {
            quantifier* qa = to_quantifier(a);
            quantifier* qb = to_quantifier(b);
            if (is_lambda(qa) || is_lambda(qb) || (is_forall(qa) == pa) != (is_forall(qb) == pb) ||
                qa->get_num_decls() != qb->get_num_decls())
                return false;
            for (unsigned i = 0; i < qa->get_num_decls(); ++i)
                if (qa->get_decl_sort(i) != qb->get_decl_sort(i))
                    return false;
            return polar_equal(qa->get_expr(), pa, qb->get_expr(), pb);
        }
        bool ca, cb;
        ptr_buffer<expr> as, bs;
        bool_vector ps, qs;
        if (!decompose(a, pa, ca, as, ps) || !decompose(b, pb, cb, bs, qs) || ca != cb || as.size() != bs.size())
            return false;
        for (unsigned i = 0; i < as.size(); ++i)
            if (!polar_equal(as[i], ps[i], bs[i], qs[i]))
                return false;
        return true;
    }

    br_status reduce_app(func_decl* f, unsigned num, expr* const* args, expr_ref& result, proof_ref& result_pr) {
        if (num != 2 || !m.is_eq(f) || !m.is_bool(args[0]) || args[0] == args[1] ||
            !has_quantifiers(args[0]) || !has_quantifiers(args[1]))
            return BR_FAILED;
        if (polar_equal(args[0], true, args[1], true))
            result = m.mk_true();
        else if (polar_equal(args[0], false, args[1], true))
            result = m.mk_false();
        else
            return BR_FAILED;
        IF_VERBOSE(3, verbose_stream() << "(tptp.polarity-equivalence " << (m.is_true(result) ? "true" : "false") << ")\n");
        return BR_DONE;
    }
};

class tptp_polarity_equivalence_simplifier : public dependent_expr_simplifier {
public:
    tptp_polarity_equivalence_simplifier(ast_manager& m, dependent_expr_state& s) : dependent_expr_simplifier(m, s) {}
    char const* name() const override { return "tptp-polarity-equivalence"; }
    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        tptp_polarity_equivalence_cfg cfg(m);
        rewriter_tpl<tptp_polarity_equivalence_cfg> rw(m, false, cfg);
        th_rewriter rewrite(m);
        expr_ref r(m);
        proof_ref pr(m);
        for (unsigned i = qhead(); i < qtail(); ++i) {
            expr* f = m_fmls[i].fml();
            if (!has_quantifiers(f))
                continue;
            rw(f, r, pr);
            if (r == f)
                continue;
            rewrite(r);
            m_fmls.update(i, dependent_expr(m, r, nullptr, m_fmls[i].dep()));
        }
    }
};

// A chain rule forall xs. not p(ts) or p(ss), whose hypothesis and
// conclusion each cover xs, gets only the backward trigger p(ss) from pattern
// inference when p(ts) matches its own conclusion, e.g. p(x, y) and
// p(f(x), y). It then never derives p(f(a), a) from a fact p(a, a). When
// another rule consumes p in one of several hypotheses, the chain's
// conclusions are demanded, and the rule is given both triggers so that it
// also chains forward. The chain grows by one term per instance, bounded by
// instance generations. Without a consumer, as in saturating
// counter-satisfiable problems, the rule is left alone.
// When the conclusion contains a lambda, e.g. p(j) -> p(lambda x. f(j x)),
// the inferred trigger is the conclusion, which E-matching cannot match
// against other lambda arguments of p. Such rules, at any depth of a
// formula and also when p is a variable bound outside (as in a conjecture
// over p), get the forward trigger p(j) alone. Instances are beta/eta-reduced,
// so p(lambda u. u) yields p(f) rather than a growing term.
class tptp_chain_trigger_simplifier : public dependent_expr_simplifier {
    array_util m_arrays;

    func_decl* head(expr* e) {
        while (m_arrays.is_select(e))
            e = to_app(e)->get_arg(0);
        if (!is_app(e) || to_app(e)->get_family_id() != null_family_id || to_app(e)->get_decl()->is_skolem())
            return nullptr;
        return to_app(e)->get_decl();
    }

    void literals(expr* body, ptr_vector<expr>& hyps, ptr_vector<expr>& concls) {
        expr* a;
        if (m.is_or(body)) {
            for (expr* arg : *to_app(body))
                literals(arg, hyps, concls);
        }
        else if (m.is_not(body, a))
            hyps.push_back(a);
        else
            concls.push_back(body);
    }

    bool covers(expr* e, unsigned n) {
        used_vars uv;
        uv(e);
        for (unsigned i = 0; i < n; ++i)
            if (!uv.contains(i))
                return false;
        return true;
    }

public:
    tptp_chain_trigger_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s), m_arrays(m) {}
    char const* name() const override { return "tptp-chain-trigger"; }
    void reduce() override {
        obj_hashtable<func_decl> consumed;
        ptr_vector<expr> hyps, concls;
        for (unsigned i = qhead(); i < qtail(); ++i) {
            expr* f = m_fmls[i].fml();
            if (!is_forall(f))
                continue;
            hyps.reset();
            concls.reset();
            literals(to_quantifier(f)->get_expr(), hyps, concls);
            if (hyps.size() < 2)
                continue;
            for (expr* h : hyps)
                if (func_decl* d = head(h))
                    consumed.insert(d);
        }
        for (unsigned i = qhead(); i < qtail(); ++i) {
            expr* f = m_fmls[i].fml();
            if (!is_forall(f) || to_quantifier(f)->get_num_patterns() > 0)
                continue;
            quantifier* q = to_quantifier(f);
            hyps.reset();
            concls.reset();
            literals(q->get_expr(), hyps, concls);
            if (hyps.size() != 1 || concls.size() != 1 || hyps[0] == concls[0] || !is_app(hyps[0]) || !is_app(concls[0]))
                continue;
            func_decl* d = head(hyps[0]);
            if (!d || d != head(concls[0]) || !consumed.contains(d))
                continue;
            unsigned n = q->get_num_decls();
            if (!covers(hyps[0], n) || !covers(concls[0], n))
                continue;
            app* forward = to_app(hyps[0]);
            app* backward = to_app(concls[0]);
            expr* pats[2] = { m.mk_pattern(1, &forward), m.mk_pattern(1, &backward) };
            expr_ref r(m.update_quantifier(q, 2, pats, 0, nullptr, q->get_expr()), m);
            IF_VERBOSE(3, verbose_stream() << "(tptp.chain-trigger " << d->get_name() << ")\n");
            m_fmls.update(i, dependent_expr(m, r, nullptr, m_fmls[i].dep()));
        }
        lambda_chain_cfg cfg(*this);
        rewriter_tpl<lambda_chain_cfg> rw(m, false, cfg);
        expr_ref r(m);
        proof_ref pr(m);
        for (unsigned i = qhead(); i < qtail(); ++i) {
            expr* f = m_fmls[i].fml();
            if (!has_quantifiers(f) || has_free_vars(f))
                continue;
            rw(f, r, pr);
            if (r != f)
                m_fmls.update(i, dependent_expr(m, r, nullptr, m_fmls[i].dep()));
        }
    }

private:
    expr* head_term(expr* e) {
        while (m_arrays.is_select(e))
            e = to_app(e)->get_arg(0);
        return e;
    }

    // Matches forall xs. not p(ts) or p(ss) where p(ss) contains a lambda
    // and p(ts) does not; p may be a constant or a variable bound outside.
    app* lambda_chain_hypothesis(quantifier* q, expr* body) {
        ptr_vector<expr> hyps, concls;
        literals(body, hyps, concls);
        if (hyps.size() != 1 || concls.size() != 1 || !m_arrays.is_select(hyps[0]) || !m_arrays.is_select(concls[0]))
            return nullptr;
        if (has_quantifiers(hyps[0]) || !has_quantifiers(concls[0]))
            return nullptr;
        expr* h = head_term(hyps[0]);
        if (h != head_term(concls[0]) || !(is_var(h) || (is_app(h) && to_app(h)->get_family_id() == null_family_id)))
            return nullptr;
        if (is_var(h) && to_var(h)->get_idx() < q->get_num_decls())
            return nullptr;
        if (!covers(hyps[0], q->get_num_decls()))
            return nullptr;
        // The hypothesis applies p to bound variables only, and one of them
        // is wrapped by a lambda of the conclusion: a step p(j) -> p(F[j]).
        unsigned n = q->get_num_decls();
        for (expr* e = hyps[0]; m_arrays.is_select(e); e = to_app(e)->get_arg(0))
            for (unsigned i = 1; i < to_app(e)->get_num_args(); ++i)
                if (!is_var(to_app(e)->get_arg(i)) || to_var(to_app(e)->get_arg(i))->get_idx() >= n)
                    return nullptr;
        if (!wraps_bound_variable(concls[0], n))
            return nullptr;
        return to_app(hyps[0]);
    }

    // Some variable bound by the enclosing rule (index < n, shifted by the
    // binders above it) occurs under a lambda in e.
    bool wraps_bound_variable(expr* e, unsigned n) {
        for (expr* t : subterms::all(expr_ref(e, m))) {
            if (!is_lambda(t))
                continue;
            quantifier* l = to_quantifier(t);
            used_vars uv;
            uv(l->get_expr());
            unsigned k = l->get_num_decls();
            for (unsigned i = k; i < uv.get_max_found_var_idx_plus_1(); ++i)
                if (uv.contains(i) && i - k < n)
                    return true;
        }
        return false;
    }

    struct lambda_chain_cfg : public default_rewriter_cfg {
        tptp_chain_trigger_simplifier& s;
        lambda_chain_cfg(tptp_chain_trigger_simplifier& s) : s(s) {}
        bool reduce_quantifier(quantifier* q, expr* body, expr* const*, expr* const*, expr_ref& result, proof_ref&) {
            if (!is_forall(q) || q->get_num_patterns() > 0)
                return false;
            app* forward = s.lambda_chain_hypothesis(q, body);
            if (!forward)
                return false;
            expr* pat = s.m.mk_pattern(1, &forward);
            result = s.m.update_quantifier(q, 1, &pat, 0, nullptr, body);
            IF_VERBOSE(3, verbose_stream() << "(tptp.chain-trigger " << q->get_decl_name(0) << " :lambda)\n");
            return true;
        }
    };
};

// A sort S is a singleton when an axiom forall x y : S. x = y, or
// forall x : S. x = t for a closed t, holds at a conjunctive top-level
// position, such as the hypothesis of a negated conjecture. By
// extensionality, every function sort A -> S is then a singleton too. Each
// term of a singleton sort, including bound variables and lambdas, is
// replaced by one constant of its sort: in every model of the input, they
// all denote the same element, so the result is equisatisfiable. A copy of
// each axiom is kept so that models of the result have singleton sorts as
// well. This exposes that, for example, all functions $i > $i are equal
// when $i has one element, which needs extensionality and instantiation
// otherwise.
class tptp_singleton_sort_simplifier : public dependent_expr_simplifier {
    array_util a;
    bool m_allow_surjective = false;
    obj_hashtable<sort> m_base;
    obj_map<sort, expr*> m_rep;
    expr_ref_vector m_pinned;
    ptr_vector<expr> m_axioms;

    bool is_singleton(sort* s) {
        while (a.is_array(s))
            s = get_array_range(s);
        return m_base.contains(s);
    }

    // A surjection S -> (S -> S) forces S to be a singleton by
    // diagonalization with two distinct values.
    sort* surjective_endofunctions(quantifier* q) {
        if (q->get_num_decls() != 1)
            return nullptr;
        sort* fun = q->get_decl_sort(0);
        if (!a.is_array(fun) || get_array_arity(fun) != 1)
            return nullptr;
        sort* s = get_array_domain(fun, 0);
        if (!m.is_uninterp(s) || get_array_range(fun) != s)
            return nullptr;
        expr *l, *r;
        if (!m.is_eq(q->get_expr(), l, r))
            return nullptr;
        if (is_var(r) && !is_var(l))
            std::swap(l, r);
        if (!is_var(l) || to_var(l)->get_idx() != 0 || !a.is_select(r))
            return nullptr;
        app* encoded = to_app(r);
        if (encoded->get_num_args() != 2 || has_free_vars(encoded->get_arg(0)) ||
            !a.is_select(encoded->get_arg(1)))
            return nullptr;
        app* index = to_app(encoded->get_arg(1));
        if (index->get_num_args() != 2 || has_free_vars(index->get_arg(0)) ||
            index->get_arg(1) != l)
            return nullptr;
        return s;
    }

    // The sort S of forall x y : S. x = y or forall x : S. x = t.
    sort* singleton_axiom(expr* e) {
        if (!is_forall(e))
            return nullptr;
        quantifier* q = to_quantifier(e);
        if (m_allow_surjective)
            if (sort* s = surjective_endofunctions(q))
                return s;
        unsigned n = q->get_num_decls();
        expr *l, *r;
        if (!m.is_eq(q->get_expr(), l, r))
            return nullptr;
        if (is_var(r) && !is_var(l))
            std::swap(l, r);
        if (!is_var(l) || to_var(l)->get_idx() >= n)
            return nullptr;
        sort* s = l->get_sort();
        if (!m.is_uninterp(s))
            return nullptr;
        if (is_var(r) && to_var(r)->get_idx() < n && r != l)
            return s;
        if (n == 1 && !has_free_vars(r))
            return s;
        return nullptr;
    }

    // Singleton axioms at conjunctive positions; no allocation.
    void find_axioms() {
        expr_mark pos_seen, neg_seen;
        ptr_vector<expr> todo;
        svector<bool> pols;
        for (unsigned i : indices()) {
            todo.push_back(m_fmls[i].fml());
            pols.push_back(true);
        }
        while (!todo.empty()) {
            expr* e = todo.back();
            bool pos = pols.back();
            todo.pop_back();
            pols.pop_back();
            expr_mark& seen = pos ? pos_seen : neg_seen;
            if (seen.is_marked(e))
                continue;
            seen.mark(e, true);
            auto push = [&](expr* t, bool p) { todo.push_back(t); pols.push_back(p); };
            expr *x, *y;
            if (pos) {
                if (sort* s = singleton_axiom(e)) {
                    if (!m_base.contains(s))
                        m_axioms.push_back(e);
                    m_base.insert(s);
                    continue;
                }
            }
            if (m.is_not(e, x))
                push(x, !pos);
            else if (pos && m.is_and(e)) {
                for (expr* arg : *to_app(e))
                    push(arg, true);
            }
            else if (!pos && m.is_or(e)) {
                for (expr* arg : *to_app(e))
                    push(arg, false);
            }
            else if (!pos && m.is_implies(e, x, y)) {
                push(x, true);
                push(y, false);
            }
            else if (is_quantifier(e) && !is_lambda(e))
                push(to_quantifier(e)->get_expr(), pos);
        }
    }

    struct cfg : public default_rewriter_cfg {
        tptp_singleton_sort_simplifier& s;
        cfg(tptp_singleton_sort_simplifier& s) : s(s) {}
        bool get_subst(expr* e, expr*& t, proof*& pr) {
            if (s.m.is_bool(e) || !s.is_singleton(e->get_sort()))
                return false;
            expr* rep = nullptr;
            if (!s.m_rep.find(e->get_sort(), rep)) {
                rep = s.m.mk_fresh_const("one", e->get_sort());
                s.m_pinned.push_back(rep);
                s.m_rep.insert(e->get_sort(), rep);
            }
            if (rep == e)
                return false;
            t = rep;
            pr = nullptr;
            return true;
        }
    };

public:
    tptp_singleton_sort_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s), a(m), m_pinned(m) {}

    char const* name() const override { return "tptp-singleton-sort"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled() || qhead() != 0 || !m_base.empty())
            return;
        unsigned size = 0;
        for (unsigned i : indices()) {
            if (m_fmls[i].dep())
                return;
            size += get_num_exprs(m_fmls[i].fml());
        }
        m_allow_surjective = size <= 300;
        find_axioms();
        if (m_base.empty())
            return;
        expr_ref_vector axioms(m);
        for (expr* ax : m_axioms)
            axioms.push_back(ax);
        IF_VERBOSE(3, verbose_stream() << "(tptp.singleton-sorts " << m_base.size() << ")\n");
        cfg c(*this);
        rewriter_tpl<cfg> rw(m, false, c);
        th_rewriter simp(m);
        expr_ref r(m);
        for (unsigned i : indices()) {
            rw(m_fmls[i].fml(), r);
            if (r != m_fmls[i].fml()) {
                simp(r);
                m_fmls.update(i, dependent_expr(m, r, nullptr, nullptr));
            }
        }
        for (expr* ax : axioms)
            m_fmls.add(dependent_expr(m, ax, nullptr, nullptr));
    }
};

// A quantifier forall V. phi over a predicate V equals
// (forall V. phi) and phi[V := L] for any term L whose free variables are
// bound outside of it, and exists V. phi equals (exists V. phi) or
// phi[V := L]. Comprehension instances, such as V := lambda x. Y x & Z x for
// the intersection in a goal X = (lambda x. Y x & Z x), are what
// superposition provers find by unification with the lambda; E-matching on
// V's applications does not build them. Each predicate quantifier at an
// effectively universal position, including either side of an iff, is
// instantiated in place with the small quantifier-free lambdas of its sort in
// the same formula whose free variables are bound around it. It is also
// instantiated with the complements lambda y. ~ Q y of the predicates Q of
// its sort bound around it that become Skolem constants, as in
// well-founded induction, where the minimal element of the complement of
// the goal predicate refutes the goal. Sites, including those that bind
// several variables, are finally instantiated with the witness sets
// lambda x. B of closed formulas exists x. B that become Skolem constants,
// such as lambda x. s x & ~ P x for a negated goal forall x. s x => P x.
// The match is checked without allocation; the rewrite is an equivalence.
class tptp_lambda_instance_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_steps = 100000;
    static constexpr unsigned max_lambda_size = 32;
    static constexpr unsigned max_instances = 8;
    static constexpr unsigned max_witnesses = 4;
    using binder = std::pair<quantifier*, unsigned>;
    struct lam {
        quantifier* e;
        svector<binder> ctx;
    };
    struct site {
        svector<binder> ctx;
        unsigned visits = 0;
        bool universal = false;
        // Only at universal positions, not under an iff, equation or lambda.
        bool strict = true;
    };
    // A closed formula exists x. B, or forall x. B at a negative position,
    // with B small and quantifier-free: its witness set lambda x. B, or
    // lambda x. ~ B, such as the counterexamples of a goal.
    struct witness {
        quantifier* q;
        bool neg;
    };
    array_util a;
    vector<lam> m_lambdas;
    obj_map<quantifier, unsigned> m_site_index;
    vector<site> m_sites;
    unsigned m_steps = 0;
    // Per quantifier: (index of the instantiated decl, instance).
    obj_map<quantifier, svector<std::pair<unsigned, expr*>>> m_instances;
    // Quantifiers that are effectively existential, whose variables become
    // Skolem constants.
    obj_hashtable<quantifier> m_skolem;
    bool m_collect = false;
    std::shared_ptr<tptp_goal_info> m_info;
    vector<witness> m_witnesses;
    expr_ref_vector m_witness_lambdas;
    expr_ref_vector m_pinned;

    static bool is_predicate(array_util& a, ast_manager& m, sort* s) {
        return a.is_array(s) && get_array_arity(s) == 1 && m.is_bool(get_array_range(s));
    }

    bool has_predicate_decl(quantifier* q) {
        for (unsigned k = 0; k < q->get_num_decls(); ++k)
            if (is_predicate(a, m, q->get_decl_sort(k)))
                return true;
        return false;
    }

    // Whether e mentions constants, all of the conjecture or introduced by
    // preprocessing, so that a witness set of e is about the goal rather
    // than about the axioms.
    bool about_goal(expr* e) {
        if (!m_info)
            return false;
        unsigned found = 0;
        ptr_buffer<expr> todo;
        ptr_addr_hashtable<expr> seen;
        todo.push_back(e);
        while (!todo.empty()) {
            expr* t = todo.back();
            todo.pop_back();
            if (seen.contains(t))
                continue;
            seen.insert(t);
            if (is_uninterp_const(t)) {
                if (!m_info->about_goal(to_app(t)->get_decl()))
                    return false;
                ++found;
            }
            else if (is_app(t))
                for (expr* arg : *to_app(t))
                    todo.push_back(arg);
        }
        return found > 0;
    }

    // mask: 1 for positive, 2 for negative occurrences.
    void walk(expr* e, unsigned mask, svector<binder>& ctx) {
        if (++m_steps > max_steps || is_var(e))
            return;
        if (is_quantifier(e)) {
            quantifier* q = to_quantifier(e);
            if (is_lambda(q)) {
                if (is_predicate(a, m, q->get_sort()) && m_lambdas.size() < 64)
                    m_lambdas.push_back({q, ctx});
                mask = 3;
            }
            else if (has_predicate_decl(q)) {
                unsigned idx;
                if (!m_site_index.find(q, idx)) {
                    idx = m_sites.size();
                    m_sites.push_back(site());
                    m_site_index.insert(q, idx);
                }
                site& s = m_sites[idx];
                s.ctx = ctx;
                ++s.visits;
                s.universal |= (is_forall(q) && (mask & 1)) || (is_exists(q) && (mask & 2));
                s.strict &= (is_forall(q) && mask == 1) || (is_exists(q) && mask == 2);
            }
            bool skolem = (is_exists(q) && mask == 1) || (is_forall(q) && mask == 2);
            if (skolem)
                m_skolem.insert(q);
            if (m_collect && skolem && ctx.empty() && q->get_num_decls() == 1 &&
                !m.is_bool(q->get_decl_sort(0)) && !a.is_array(q->get_decl_sort(0)) &&
                m_witnesses.size() < max_witnesses && !has_quantifiers(q->get_expr()) &&
                get_num_exprs(q->get_expr()) <= max_lambda_size && about_goal(q->get_expr())) {
                bool dup = false;
                for (auto const& w : m_witnesses)
                    dup |= w.q == q;
                if (!dup) {
                    m_witnesses.push_back({q, is_forall(q)});
                    m_pinned.push_back(q);
                }
            }
            for (unsigned k = 0; k < q->get_num_decls(); ++k)
                ctx.push_back({q, k});
            walk(q->get_expr(), mask, ctx);
            ctx.shrink(ctx.size() - q->get_num_decls());
            return;
        }
        app* t = to_app(e);
        unsigned flip = ((mask & 1) << 1) | ((mask & 2) >> 1);
        if (m.is_not(t))
            walk(t->get_arg(0), flip, ctx);
        else if (m.is_and(t) || m.is_or(t)) {
            for (expr* arg : *t)
                walk(arg, mask, ctx);
        }
        else if (m.is_implies(t)) {
            walk(t->get_arg(0), flip, ctx);
            walk(t->get_arg(1), mask, ctx);
        }
        else {
            for (expr* arg : *t)
                walk(arg, 3, ctx);
        }
    }

    // Whether var idx occurs in e only as the head of applications, as
    // predicates used as sets do. Variables in equations such as
    // P = lambda x. t get their instances from the equation. Conservative
    // when the budget runs out.
    bool only_applied(expr* e, unsigned idx, unsigned& budget) {
        if (budget == 0)
            return false;
        --budget;
        if (is_var(e))
            return to_var(e)->get_idx() != idx;
        if (is_quantifier(e)) {
            quantifier* q = to_quantifier(e);
            return only_applied(q->get_expr(), idx + q->get_num_decls(), budget);
        }
        app* t = to_app(e);
        unsigned i = 0;
        if (a.is_select(t) && is_var(t->get_arg(0)))
            i = 1;
        for (; i < t->get_num_args(); ++i)
            if (!only_applied(t->get_arg(i), idx, budget))
                return false;
        return true;
    }

    // A lambda body that only applies a term to the bound variable is an
    // eta-expansion, which E-matching and the projection witnesses cover.
    static bool is_eta(array_util& a, quantifier* l) {
        expr* b = l->get_expr();
        return a.is_select(b) && to_app(b)->get_num_args() == 2 && is_var(to_app(b)->get_arg(1)) &&
            to_var(to_app(b)->get_arg(1))->get_idx() == 0;
    }

    // The new index, at the site, of each free variable of l, or false.
    bool remap(lam const& l, site const& s, unsigned_vector& idx, unsigned& max_free) {
        expr_free_vars fv;
        fv(l.e);
        max_free = 0;
        idx.reset();
        for (unsigned i = 0; i < fv.size(); ++i) {
            idx.push_back(UINT_MAX);
            if (!fv.contains(i))
                continue;
            if (i >= l.ctx.size())
                return false;
            binder b = l.ctx[l.ctx.size() - 1 - i];
            unsigned p = s.ctx.size();
            for (unsigned k = 0; k < s.ctx.size(); ++k)
                if (s.ctx[k] == b)
                    p = k;
            if (p == s.ctx.size())
                return false;
            idx[i] = s.ctx.size() - 1 - p;
            max_free = i + 1;
        }
        return true;
    }

    struct cfg : public default_rewriter_cfg {
        tptp_lambda_instance_simplifier& s;
        cfg(tptp_lambda_instance_simplifier& s) : s(s) {}
        bool reduce_quantifier(quantifier* old_q, expr* new_body, expr* const* new_patterns,
                               expr* const* new_no_patterns, expr_ref& result, proof_ref& result_pr) {
            auto* lams = s.m_instances.find_core(old_q);
            if (!lams)
                return false;
            ast_manager& m = s.m;
            expr_ref q2(m.update_quantifier(old_q, old_q->get_num_patterns(), new_patterns,
                                            old_q->get_num_no_patterns(), new_no_patterns, new_body), m);
            expr_ref_vector parts(m);
            parts.push_back(q2);
            var_subst subst(m, false);
            th_rewriter rw(m);
            // Decl k (var n-1-k) becomes L, which is closed unless n = 1. The
            // other decls stay bound by a quantifier over n-1 decls, and the
            // variables bound around the quantifier move down by one, which
            // var_subst does only for bound variables.
            unsigned n = old_q->get_num_decls();
            expr_free_vars fv;
            fv(new_body);
            for (auto [k, L] : lams->get_data().m_value) {
                expr_ref_vector args(m);
                for (unsigned j = 0; j < std::max(n, fv.size()); ++j) {
                    if (j < n) {
                        unsigned d = n - 1 - j;
                        if (d == k)
                            args.push_back(L);
                        else
                            args.push_back(m.mk_var(n - 2 - (d < k ? d : d - 1), old_q->get_decl_sort(d)));
                    }
                    else
                        args.push_back(fv.contains(j) ? (expr*)m.mk_var(j - 1, fv[j]) : (expr*)m.mk_true());
                }
                expr_ref inst = subst(new_body, args.size(), args.data());
                if (n > 1) {
                    ptr_buffer<sort> sorts;
                    buffer<symbol> names;
                    for (unsigned d = 0; d < n; ++d) {
                        if (d == k)
                            continue;
                        sorts.push_back(old_q->get_decl_sort(d));
                        names.push_back(old_q->get_decl_name(d));
                    }
                    inst = m.mk_quantifier(old_q->get_kind(), sorts.size(), sorts.data(), names.data(), inst);
                }
                rw(inst);
                parts.push_back(inst);
            }
            result = is_forall(old_q) ? mk_and(parts) : mk_or(parts);
            result_pr = nullptr;
            return true;
        }
    };

public:
    tptp_lambda_instance_simplifier(ast_manager& m, dependent_expr_state& s, std::shared_ptr<tptp_goal_info> info) :
        dependent_expr_simplifier(m, s), a(m), m_info(std::move(info)), m_witness_lambdas(m), m_pinned(m) {}

    void add_instance(quantifier* q, unsigned d, expr* L) {
        auto& v = m_instances.insert_if_not_there(q, svector<std::pair<unsigned, expr*>>());
        for (auto const& [d2, L2] : v)
            if (d2 == d && L2 == L)
                return;
        v.push_back({d, L});
    }

    expr* witness_lambda(unsigned w) {
        while (m_witness_lambdas.size() <= w)
            m_witness_lambdas.push_back(nullptr);
        if (!m_witness_lambdas.get(w)) {
            quantifier* q = m_witnesses[w].q;
            sort* s = q->get_decl_sort(0);
            symbol n = q->get_decl_name(0);
            expr_ref body(q->get_expr(), m);
            if (m_witnesses[w].neg)
                body = m.mk_not(body);
            expr_ref L(m.mk_lambda(1, &s, &n, body), m);
            m_witness_lambdas.set(w, L);
            m_pinned.push_back(L);
        }
        return m_witness_lambdas.get(w);
    }

    char const* name() const override { return "tptp-lambda-instance"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled() || qhead() != 0)
            return;
        // Witness sets are closed, so they are collected from all formulas.
        m_witnesses.reset();
        m_witness_lambdas.reset();
        m_collect = true;
        for (unsigned i : indices()) {
            if (m_fmls[i].dep())
                return;
            expr* f = m_fmls[i].fml();
            if (!has_quantifiers(f))
                continue;
            m_lambdas.reset();
            m_sites.reset();
            m_site_index.reset();
            m_skolem.reset();
            m_steps = 0;
            svector<binder> ctx;
            walk(f, 1, ctx);
        }
        m_collect = false;
        for (unsigned i : indices()) {
            if (m_fmls[i].dep())
                return;
            expr* f = m_fmls[i].fml();
            if (!has_quantifiers(f))
                continue;
            m_lambdas.reset();
            m_sites.reset();
            m_site_index.reset();
            m_instances.reset();
            m_steps = 0;
            m_skolem.reset();
            svector<binder> ctx;
            walk(f, 1, ctx);
            if (m_steps > max_steps || m_sites.empty())
                continue;
            // Which lambdas instantiate which sites, without allocation.
            vector<std::pair<unsigned, unsigned>> matches;
            // Complement instances V := lambda y. ~ Q y, Vampire's primitive
            // instantiation with negation, for each predicate Q of the
            // site's sort bound around it that becomes a Skolem constant:
            // (site, position of Q's binder in the site's context).
            vector<std::pair<unsigned, unsigned>> complements;
            unsigned_vector idx;
            unsigned max_free;
            for (unsigned k = 0; k < m_sites.size(); ++k) {
                site const& s = m_sites[k];
                if (!s.universal || s.visits != 1)
                    continue;
                quantifier* q = nullptr;
                for (auto const& kv : m_site_index)
                    if (kv.m_value == k)
                        q = kv.m_key;
                if (!q || q->get_num_decls() != 1)
                    continue;
                unsigned budget = 10000;
                bool applied = false;
                for (unsigned p = 0; p < s.ctx.size() && complements.size() < max_instances; ++p) {
                    binder b = s.ctx[p];
                    if (!m_skolem.contains(b.first) || b.first->get_decl_sort(b.second) != q->get_decl_sort(0))
                        continue;
                    if (!applied && !(applied = only_applied(q->get_expr(), 0, budget)))
                        break;
                    complements.push_back({k, p});
                }
            }
            for (unsigned j = 0; j < m_lambdas.size(); ++j) {
                lam const& l = m_lambdas[j];
                // Impredicative lambdas, whose bodies quantify, as partial
                // applications of definitions do, unfold the quantifier again.
                if (is_eta(a, l.e) || get_num_exprs(l.e) > max_lambda_size ||
                    has_quantifiers(l.e->get_expr()))
                    continue;
                for (unsigned k = 0; k < m_sites.size() && matches.size() < max_instances; ++k) {
                    site const& s = m_sites[k];
                    if (!s.universal || s.visits != 1)
                        continue;
                    quantifier* q = nullptr;
                    for (auto const& kv : m_site_index)
                        if (kv.m_value == k)
                            q = kv.m_key;
                    if (!q || q->get_num_decls() != 1 || q->get_decl_sort(0) != l.e->get_sort())
                        continue;
                    if (!remap(l, s, idx, max_free))
                        continue;
                    matches.push_back({j, k});
                }
            }
            // Witness sets of the sites' predicate sorts, for each decl that
            // is only applied.
            svector<std::tuple<unsigned, unsigned, unsigned>> witness_matches;
            for (unsigned k = 0; k < m_sites.size() && !m_witnesses.empty(); ++k) {
                site const& s = m_sites[k];
                if (!s.universal || !s.strict || s.visits != 1)
                    continue;
                quantifier* q = nullptr;
                for (auto const& kv : m_site_index)
                    if (kv.m_value == k)
                        q = kv.m_key;
                if (!q)
                    continue;
                unsigned n = q->get_num_decls();
                for (unsigned d = 0; d < n; ++d) {
                    sort* ps = q->get_decl_sort(d);
                    if (!is_predicate(a, m, ps))
                        continue;
                    unsigned budget = 10000;
                    bool applied = false, tested = false;
                    for (unsigned w = 0; w < m_witnesses.size() && witness_matches.size() < max_instances; ++w) {
                        if (get_array_domain(ps, 0) != m_witnesses[w].q->get_decl_sort(0))
                            continue;
                        if (!tested) {
                            tested = true;
                            applied = only_applied(q->get_expr(), n - 1 - d, budget);
                        }
                        if (!applied)
                            break;
                        witness_matches.push_back({k, d, w});
                    }
                }
            }
            if (matches.empty() && complements.empty() && witness_matches.empty())
                continue;
            var_subst vs(m, false);
            unsigned num_inst = 0;
            for (auto [k, p] : complements) {
                site const& s = m_sites[k];
                quantifier* q = nullptr;
                for (auto const& kv : m_site_index)
                    if (kv.m_value == k)
                        q = kv.m_key;
                sort* ps = q->get_decl_sort(0);
                sort* dom = get_array_domain(ps, 0);
                symbol y("y");
                expr_ref Q(m.mk_var(s.ctx.size() - p, ps), m);
                expr_ref y0(m.mk_var(0, dom), m);
                expr_ref app(a.mk_select(Q, y0), m);
                expr_ref body(m.mk_not(app), m);
                expr_ref L(m.mk_lambda(1, &dom, &y, body), m);
                m_pinned.push_back(L);
                add_instance(q, 0, L);
                ++num_inst;
                IF_VERBOSE(3, verbose_stream() << "(tptp.lambda-instance " << q->get_decl_name(0) << " " << mk_pp(L, m) << ")\n");
            }
            for (auto [j, k] : matches) {
                lam const& l = m_lambdas[j];
                site const& s = m_sites[k];
                quantifier* q = nullptr;
                for (auto const& kv : m_site_index)
                    if (kv.m_value == k)
                        q = kv.m_key;
                remap(l, s, idx, max_free);
                expr_ref_vector sub(m);
                for (unsigned i = 0; i < max_free; ++i) {
                    if (idx[i] == UINT_MAX)
                        sub.push_back(m.mk_true());
                    else
                        sub.push_back(m.mk_var(idx[i], l.ctx[l.ctx.size() - 1 - i].first->get_decl_sort(l.ctx[l.ctx.size() - 1 - i].second)));
                }
                expr_ref L(l.e, m);
                if (max_free > 0)
                    L = vs(l.e, sub.size(), sub.data());
                m_pinned.push_back(L);
                add_instance(q, 0, L);
                ++num_inst;
                IF_VERBOSE(3, verbose_stream() << "(tptp.lambda-instance " << q->get_decl_name(0) << " " << mk_pp(L, m) << ")\n");
            }
            for (auto [k, d, w] : witness_matches) {
                quantifier* q = nullptr;
                for (auto const& kv : m_site_index)
                    if (kv.m_value == k)
                        q = kv.m_key;
                expr* L = witness_lambda(w);
                add_instance(q, d, L);
                ++num_inst;
                IF_VERBOSE(3, verbose_stream() << "(tptp.lambda-instance " << q->get_decl_name(d) << " " << mk_pp(L, m) << ")\n");
            }
            cfg c(*this);
            rewriter_tpl<cfg> rw(m, false, c);
            expr_ref r(m);
            rw(f, r);
            if (r != f)
                m_fmls.update(i, dependent_expr(m, r, nullptr, nullptr));
        }
        m_instances.reset();
        m_witnesses.reset();
        m_witness_lambdas.reset();
    }
};

// Uninterpreted constants of function sort A1 -> .. -> An -> B that occur
// only as heads of full applications c a1 .. an are first-order symbols in
// curried array clothing. Replacing each full application by f_c(a1, .., an)
// for a fresh function f_c is an equisatisfiable renaming: a model of the
// result gives c := lambda xs. f_c(xs). E-matching and MBQI work on
// uninterpreted functions directly instead of nested array selects, which
// matters for first-order problems stated in THF, such as Schubert's
// steamroller. The pass applies only when the whole problem is first-order
// in this sense.
class tptp_uncurry_simplifier : public dependent_expr_simplifier {
    array_util a;
    obj_map<func_decl, func_decl*> m_fo;
    func_decl_ref_vector m_pinned;

    // The number of select layers of s and its flattened domain.
    static bool layers(array_util& a, sort* s, ptr_vector<sort>& doms, unsigned& depth, sort*& range) {
        depth = 0;
        while (a.is_array(s)) {
            for (unsigned j = 0; j < get_array_arity(s); ++j)
                doms.push_back(get_array_domain(s, j));
            s = get_array_range(s);
            ++depth;
        }
        range = s;
        return depth > 0;
    }

    static bool is_candidate(array_util& a, expr* e) {
        return is_app(e) && to_app(e)->get_num_args() == 0 && to_app(e)->get_family_id() == null_family_id &&
            a.is_array(e->get_sort());
    }

    // The head of a chain of selects, its arguments in application order and
    // the number of layers.
    static expr* peel(array_util& a, expr* e, ptr_vector<expr>& args, unsigned& depth) {
        ptr_vector<app> chain;
        depth = 0;
        while (a.is_select(e)) {
            chain.push_back(to_app(e));
            e = to_app(e)->get_arg(0);
            ++depth;
        }
        args.reset();
        for (unsigned i = chain.size(); i-- > 0;)
            for (unsigned j = 1; j < chain[i]->get_num_args(); ++j)
                args.push_back(chain[i]->get_arg(j));
        return e;
    }

    unsigned full_depth(func_decl* c) {
        ptr_vector<sort> doms;
        unsigned depth;
        sort* range;
        layers(a, c->get_range(), doms, depth, range);
        return depth;
    }

    // Marks constants that occur other than as heads of full applications and
    // collects the sorts of bound variables.
    void collect(expr* root, obj_hashtable<func_decl>& seen, obj_hashtable<func_decl>& bad, obj_hashtable<sort>& var_sorts,
                 obj_hashtable<quantifier> const& skolemized) {
        expr_mark visited;
        ptr_vector<expr> todo, args;
        todo.push_back(root);
        while (!todo.empty()) {
            expr* e = todo.back();
            todo.pop_back();
            if (visited.is_marked(e))
                continue;
            visited.mark(e, true);
            if (is_quantifier(e)) {
                quantifier* q = to_quantifier(e);
                if (!skolemized.contains(q))
                    for (unsigned i = 0; i < q->get_num_decls(); ++i)
                        var_sorts.insert(q->get_decl_sort(i));
                todo.push_back(q->get_expr());
                for (unsigned i = 0; i < q->get_num_patterns(); ++i)
                    todo.push_back(q->get_pattern(i));
                for (unsigned i = 0; i < q->get_num_no_patterns(); ++i)
                    todo.push_back(q->get_no_pattern(i));
                continue;
            }
            if (!is_app(e))
                continue;
            if (a.is_select(e)) {
                unsigned depth;
                expr* head = peel(a, e, args, depth);
                if (is_candidate(a, head) && depth == full_depth(to_app(head)->get_decl())) {
                    seen.insert(to_app(head)->get_decl());
                    todo.append(args);
                    continue;
                }
            }
            if (is_candidate(a, e))
                bad.insert(to_app(e)->get_decl());
            for (expr* arg : *to_app(e))
                todo.push_back(arg);
        }
    }

    // Function variables of quantifiers that preprocessing Skolemizes anyway,
    // such as P in ![X]: ?[P: a > $o]: .. P @ X .., become first-order
    // Skolem functions f(X, y) when P only occurs fully applied, so that the
    // problem stays first-order. Only quantifiers reachable through Boolean
    // connectives and quantifiers, with an effectively existential polarity,
    // are selected; this check does not allocate.
    struct sk_entry {
        bool kept;
        sort* s;
        func_decl* sk;
    };
    svector<sk_entry> m_ctx;
    std::vector<obj_map<expr, expr*>> m_cache;
    expr_ref_vector m_cache_pin;
    obj_hashtable<quantifier> m_skolemized;
    bool m_skolem_failed = false;

    unsigned select_depth(sort* s) {
        unsigned d = 0;
        for (; a.is_array(s); s = get_array_range(s))
            ++d;
        return d;
    }

    bool only_applied(quantifier* q) {
        unsigned n = q->get_num_decls();
        auto is_target = [&](expr* e, unsigned d) {
            if (!is_var(e))
                return false;
            unsigned idx = to_var(e)->get_idx();
            return idx >= d && idx < d + n && a.is_array(e->get_sort());
        };
        svector<std::pair<expr*, unsigned>> todo;
        std::set<std::pair<unsigned, unsigned>> seen;
        ptr_vector<expr> args;
        todo.push_back({q->get_expr(), 0});
        while (!todo.empty()) {
            auto [e, d] = todo.back();
            todo.pop_back();
            if (!seen.insert({e->get_id(), d}).second)
                continue;
            if (is_target(e, d))
                return false;
            if (is_var(e))
                continue;
            if (is_quantifier(e)) {
                quantifier* r = to_quantifier(e);
                if (r->get_num_patterns() > 0 || r->get_num_no_patterns() > 0)
                    return false;
                todo.push_back({r->get_expr(), d + r->get_num_decls()});
                continue;
            }
            if (a.is_select(e)) {
                unsigned depth;
                expr* head = peel(a, e, args, depth);
                if (is_target(head, d)) {
                    if (depth != select_depth(head->get_sort()))
                        return false;
                    for (expr* x : args)
                        todo.push_back({x, d});
                    continue;
                }
            }
            for (expr* arg : *to_app(e))
                todo.push_back({arg, d});
        }
        return true;
    }

    void find_skolemizable() {
        m_skolemized.reset();
        obj_hashtable<quantifier> other;
        expr_mark pos_seen, neg_seen;
        ptr_vector<expr> todo;
        svector<bool> pols;
        for (unsigned i : indices()) {
            todo.push_back(m_fmls[i].fml());
            pols.push_back(true);
        }
        while (!todo.empty()) {
            expr* e = todo.back();
            bool pos = pols.back();
            todo.pop_back();
            pols.pop_back();
            expr_mark& seen = pos ? pos_seen : neg_seen;
            if (seen.is_marked(e))
                continue;
            seen.mark(e, true);
            expr *x, *y;
            auto push = [&](expr* t, bool p) { todo.push_back(t); pols.push_back(p); };
            if (m.is_not(e, x))
                push(x, !pos);
            else if (m.is_implies(e, x, y)) {
                push(x, !pos);
                push(y, pos);
            }
            else if (m.is_and(e) || m.is_or(e)) {
                for (expr* arg : *to_app(e))
                    push(arg, pos);
            }
            else if (is_quantifier(e) && !is_lambda(e)) {
                quantifier* q = to_quantifier(e);
                bool has_array = false, first_order = true;
                for (unsigned i = 0; i < q->get_num_decls(); ++i) {
                    sort* s = q->get_decl_sort(i);
                    has_array |= a.is_array(s);
                    ptr_vector<sort> doms;
                    unsigned depth;
                    sort* range;
                    layers(a, s, doms, depth, range);
                    doms.push_back(range);
                    for (sort* d : doms)
                        first_order &= !a.is_array(d) && !m.has_type_var(d);
                }
                if (has_array) {
                    if (first_order && is_exists(q) == pos && q->get_num_patterns() == 0 &&
                        q->get_num_no_patterns() == 0 && only_applied(q))
                        m_skolemized.insert(q);
                    else
                        other.insert(q);
                }
                push(q->get_expr(), pos);
            }
        }
        // A quantifier shared between positions of both polarities stays.
        for (quantifier* q : other)
            m_skolemized.remove(q);
    }

    // The new de Bruijn index of the binder with original index i.
    unsigned new_index(unsigned i) {
        unsigned r = 0, sz = m_ctx.size();
        for (unsigned j = 0; j < i; ++j)
            if (m_ctx[sz - 1 - j].kept)
                ++r;
        return r;
    }

    // The kept binders outside the binder with original index i, outermost first.
    void skolem_args(unsigned i, expr_ref_vector& args) {
        unsigned sz = m_ctx.size();
        for (unsigned j = sz; j-- > i + 1;)
            if (m_ctx[sz - 1 - j].kept)
                args.push_back(m.mk_var(new_index(j), m_ctx[sz - 1 - j].s));
    }

    expr_ref skolemize(expr* e, int pol) {
        expr_ref r(e, m);
        if (m_skolem_failed)
            return r;
        unsigned slot = m_cache.size() - 3 + (pol + 1);
        expr* cached = nullptr;
        if (m_cache[slot].find(e, cached))
            return expr_ref(cached, m);
        if (is_var(e)) {
            unsigned i = to_var(e)->get_idx();
            if (i >= m_ctx.size()) {
                m_skolem_failed = true;
                return r;
            }
            sk_entry const& en = m_ctx[m_ctx.size() - 1 - i];
            if (en.kept)
                r = m.mk_var(new_index(i), e->get_sort());
            else if (a.is_array(e->get_sort()))
                m_skolem_failed = true;
            else {
                expr_ref_vector args(m);
                skolem_args(i, args);
                r = m.mk_app(en.sk, args.size(), args.data());
            }
        }
        else if (is_quantifier(e)) {
            quantifier* q = to_quantifier(e);
            bool elim = m_skolemized.contains(q);
            if (elim && pol != (is_exists(q) ? 1 : -1)) {
                m_skolem_failed = true;
                return r;
            }
            ptr_vector<sort> outer;
            for (sk_entry const& en : m_ctx)
                if (en.kept)
                    outer.push_back(en.s);
            unsigned n = q->get_num_decls();
            for (unsigned k = 0; k < n; ++k) {
                sort* s = q->get_decl_sort(k);
                func_decl* sk = nullptr;
                if (elim) {
                    ptr_vector<sort> dom(outer);
                    unsigned depth;
                    sort* range = s;
                    if (a.is_array(s))
                        layers(a, s, dom, depth, range);
                    sk = m.mk_fresh_func_decl(q->get_decl_name(k), symbol::null, dom.size(), dom.data(), range, false);
                    m_pinned.push_back(sk);
                }
                m_ctx.push_back({!elim, s, sk});
            }
            for (unsigned j = 0; j < 3; ++j)
                m_cache.push_back(obj_map<expr, expr*>());
            expr_ref body = skolemize(q->get_expr(), is_lambda(q) ? 0 : pol);
            if (elim)
                r = body;
            else {
                expr_ref_vector pats(m), nopats(m);
                for (unsigned i = 0; i < q->get_num_patterns(); ++i)
                    pats.push_back(skolemize(q->get_pattern(i), 0));
                for (unsigned i = 0; i < q->get_num_no_patterns(); ++i)
                    nopats.push_back(skolemize(q->get_no_pattern(i), 0));
                r = m.update_quantifier(q, pats.size(), pats.data(), nopats.size(), nopats.data(), body);
            }
            m_cache.resize(m_cache.size() - 3);
            m_ctx.shrink(m_ctx.size() - n);
        }
        else {
            app* t = to_app(e);
            ptr_vector<expr> flat;
            unsigned depth;
            expr* head = a.is_select(t) ? peel(a, t, flat, depth) : nullptr;
            if (head && is_var(head) && to_var(head)->get_idx() < m_ctx.size() &&
                !m_ctx[m_ctx.size() - 1 - to_var(head)->get_idx()].kept) {
                unsigned i = to_var(head)->get_idx();
                if (depth != select_depth(head->get_sort())) {
                    m_skolem_failed = true;
                    return r;
                }
                expr_ref_vector args(m);
                skolem_args(i, args);
                for (expr* x : flat)
                    args.push_back(skolemize(x, 0));
                r = m.mk_app(m_ctx[m_ctx.size() - 1 - i].sk, args.size(), args.data());
            }
            else {
                expr_ref_vector args(m);
                bool changed = false;
                for (unsigned k = 0; k < t->get_num_args(); ++k) {
                    int p = 0;
                    if (m.is_not(t))
                        p = -pol;
                    else if (m.is_implies(t))
                        p = k == 0 ? -pol : pol;
                    else if (m.is_and(t) || m.is_or(t))
                        p = pol;
                    args.push_back(skolemize(t->get_arg(k), p));
                    changed |= args.back() != t->get_arg(k);
                }
                if (changed)
                    r = m.mk_app(t->get_decl(), args.size(), args.data());
            }
        }
        m_cache_pin.push_back(r);
        m_cache[slot].insert(e, r);
        return r;
    }

    struct cfg : public default_rewriter_cfg {
        tptp_uncurry_simplifier& s;
        cfg(tptp_uncurry_simplifier& s) : s(s) {}
        br_status reduce_app(func_decl* f, unsigned n, expr* const* args, expr_ref& result, proof_ref&) {
            if (!s.a.is_select(f))
                return BR_FAILED;
            expr_ref sel(s.m.mk_app(f, n, args), s.m);
            ptr_vector<expr> flat;
            unsigned depth;
            expr* head = peel(s.a, sel, flat, depth);
            func_decl* g = nullptr;
            if (!is_candidate(s.a, head) || !s.m_fo.find(to_app(head)->get_decl(), g) ||
                depth != s.full_depth(to_app(head)->get_decl()))
                return BR_FAILED;
            result = s.m.mk_app(g, flat.size(), flat.data());
            return BR_DONE;
        }
    };

public:
    tptp_uncurry_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s), a(m), m_pinned(m), m_cache_pin(m) {}

    char const* name() const override { return "tptp-uncurry"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled() || qhead() != 0)
            return;
        for (unsigned i : indices())
            if (m_fmls[i].dep())
                return;
        m_skolem_failed = false;
        find_skolemizable();
        obj_hashtable<func_decl> seen, bad;
        obj_hashtable<sort> var_sorts;
        for (unsigned i : indices())
            collect(m_fmls[i].fml(), seen, bad, var_sorts, m_skolemized);
        // Only first-order problems in curried clothing are uncurried. Bound
        // variables of function sort, such as P in ?[P:i>i>o]: .. P .., take
        // constants and their partial applications as instances, and mixing
        // uninterpreted functions with them or with curried constants
        // hampers the array-based instantiation, trigger selection and model
        // construction.
        if (!bad.empty())
            return;
        for (sort* v : var_sorts)
            if (a.is_array(v) || m.has_type_var(v))
                return;
        // Instances of polymorphic constants stay curried since axioms
        // instantiated later in the core refer to them. Constants with
        // higher-order arguments, as in eps @ (^[X]: ..), stay within reach of
        // the array-based instantiation.
        auto keep_curried = [&](func_decl* c) {
            if (c->is_polymorphic())
                return true;
            ptr_vector<sort> doms;
            unsigned depth;
            sort* range;
            layers(a, c->get_range(), doms, depth, range);
            for (sort* d : doms)
                if (a.is_array(d))
                    return true;
            return false;
        };
        m_fo.reset();
        for (func_decl* c : seen)
            if (keep_curried(c))
                return;
        // Skolemizing alone only renames what the core Skolemizes anyway; it
        // pays off when the curried constants also become first-order.
        if (!m_skolemized.empty() && !seen.empty()) {
            expr_ref_vector skolemized(m);
            for (unsigned i : indices()) {
                m_ctx.reset();
                m_cache.clear();
                m_cache.resize(3);
                skolemized.push_back(skolemize(m_fmls[i].fml(), 1));
            }
            m_cache.clear();
            m_cache_pin.reset();
            if (m_skolem_failed)
                return;
            IF_VERBOSE(3, verbose_stream() << "(tptp.uncurry :skolemized " << m_skolemized.size() << ")\n");
            unsigned j = 0;
            for (unsigned i : indices()) {
                if (skolemized.get(j) != m_fmls[i].fml())
                    m_fmls.update(i, dependent_expr(m, skolemized.get(j), nullptr, nullptr));
                ++j;
            }
        }
        for (func_decl* c : seen) {
            ptr_vector<sort> doms;
            unsigned depth;
            sort* range;
            layers(a, c->get_range(), doms, depth, range);
            func_decl* g = m.mk_fresh_func_decl(c->get_name(), symbol::null, doms.size(), doms.data(), range, false);
            m_pinned.push_back(c);
            m_pinned.push_back(g);
            m_fo.insert(c, g);
        }
        if (m_fo.empty())
            return;
        IF_VERBOSE(3, verbose_stream() << "(tptp.uncurry " << m_fo.size() << ")\n");
        cfg c(*this);
        rewriter_tpl<cfg> rw(m, false, c);
        expr_ref r(m);
        for (unsigned i : indices()) {
            rw(m_fmls[i].fml(), r);
            if (r != m_fmls[i].fml())
                m_fmls.update(i, dependent_expr(m, r, nullptr, nullptr));
        }
        for (auto const& kv : m_fo) {
            func_decl* c = kv.m_key;
            func_decl* g = kv.m_value;
            ptr_vector<sort> doms;
            unsigned depth;
            sort* range;
            layers(a, c->get_range(), doms, depth, range);
            unsigned n = doms.size();
            expr_ref_vector vars(m);
            for (unsigned i = 0; i < n; ++i)
                vars.push_back(m.mk_var(n - 1 - i, doms[i]));
            expr_ref fo(m.mk_app(g, vars.size(), vars.data()), m);
            // c := lambda xs. f_c(xs), with one lambda per select layer.
            expr_ref def(fo);
            ptr_vector<sort> levels;
            for (sort* l = c->get_range(); a.is_array(l); l = get_array_range(l))
                levels.push_back(l);
            for (unsigned j = levels.size(); j-- > 0;) {
                sort* l = levels[j];
                unsigned k = get_array_arity(l);
                svector<symbol> names(k, symbol("x"));
                ptr_vector<sort> ds;
                for (unsigned i = 0; i < k; ++i)
                    ds.push_back(get_array_domain(l, i));
                def = m.mk_lambda(k, ds.data(), names.data(), def);
            }
            m_fmls.model_trail().push(c, def, nullptr, {});
        }
    }
};

// Bounded hyperresolution over the ground Horn fragment. Rules are clauses
// forall xs. not h1 or .. or not hk [or c] and ground literals; hypotheses are
// matched against derived ground atoms, and instantiated conclusions are
// added when their argument depth stays within the depth used by the rules,
// which bounds chains such as p(x, y) -> p(f(x), y). When a rule without
// conclusion (a goal) fires, the derived atoms, all consequences of the
// input, are asserted so that the core refutes the goal by ground
// instantiation instead of searching through E-matching generations.
class tptp_horn_saturation_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_rounds = 16;
    static constexpr unsigned max_facts = 2000;
    static constexpr unsigned max_steps = 200000;
    static constexpr unsigned max_problem_size = 4000;

    struct rule {
        ptr_vector<expr> hyps;
        expr* concl = nullptr;
        unsigned num_vars = 0;
    };

    array_util m_arrays;
    vector<rule> m_rules;
    expr_ref_vector m_facts;
    obj_hashtable<expr> m_fact_set;
    obj_map<ast, ptr_vector<expr>*> m_index;
    scoped_ptr_vector<ptr_vector<expr>> m_buckets;
    expr_ref_vector m_subst;
    unsigned_vector m_trail;
    expr_ref_vector m_pending;
    unsigned m_steps = 0;
    unsigned m_max_depth = 0;
    bool m_refuted = false;

    ast* head(expr* e, ptr_vector<expr>& args) {
        args.reset();
        while (m_arrays.is_select(e) && to_app(e)->get_num_args() == 2) {
            args.push_back(to_app(e)->get_arg(1));
            e = to_app(e)->get_arg(0);
        }
        args.reverse();
        if (!is_app(e) || to_app(e)->get_family_id() != null_family_id)
            return nullptr;
        if (args.empty()) {
            if (to_app(e)->get_num_args() == 0)
                return nullptr;
            args.append(to_app(e)->get_num_args(), to_app(e)->get_args());
        }
        return to_app(e)->get_decl();
    }

    bool is_atom(expr* e) {
        ptr_vector<expr> args;
        return m.is_bool(e) && head(e, args) != nullptr;
    }

    unsigned arg_depth(expr* e) {
        ptr_vector<expr> args;
        head(e, args);
        unsigned d = 0;
        for (expr* a : args)
            d = std::max(d, get_depth(a));
        return d;
    }

    bool add_rule(expr* body, unsigned num_vars) {
        rule r;
        r.num_vars = num_vars;
        ptr_buffer<expr> lits;
        if (m.is_or(body))
            lits.append(to_app(body)->get_num_args(), to_app(body)->get_args());
        else
            lits.push_back(body);
        for (expr* l : lits) {
            expr* a = nullptr;
            if (m.is_not(l, a) && is_atom(a))
                r.hyps.push_back(a);
            else if (m.is_not(l, a) && m.is_and(a) && all_of(*to_app(a), [&](expr* h) { return is_atom(h); }))
                r.hyps.append(to_app(a)->get_num_args(), to_app(a)->get_args());
            else if (is_atom(l) && !r.concl)
                r.concl = l;
            else
                return false;
        }
        if (r.hyps.empty())
            return false;
        if (r.concl) {
            // Conclusions must be determined by the hypotheses.
            used_vars hv, cv;
            for (expr* h : r.hyps)
                hv.process(h);
            cv(r.concl);
            for (unsigned i = 0; i < cv.get_max_found_var_idx_plus_1(); ++i)
                if (cv.contains(i) && !hv.contains(i))
                    return false;
            m_max_depth = std::max(m_max_depth, arg_depth(r.concl));
        }
        for (expr* h : r.hyps)
            m_max_depth = std::max(m_max_depth, arg_depth(h));
        m_rules.push_back(r);
        return true;
    }

    void add_fact(expr* f) {
        if (m_fact_set.contains(f) || m_facts.size() >= max_facts)
            return;
        ptr_vector<expr> args;
        ast* h = head(f, args);
        m_facts.push_back(f);
        m_fact_set.insert(f);
        ptr_vector<expr>* b = nullptr;
        if (!m_index.find(h, b)) {
            b = alloc(ptr_vector<expr>);
            m_buckets.push_back(b);
            m_index.insert(h, b);
        }
        b->push_back(f);
    }

    bool match(expr* p, expr* t) {
        if (is_var(p)) {
            unsigned idx = to_var(p)->get_idx();
            if (m_subst.get(idx))
                return m_subst.get(idx) == t;
            m_subst.set(idx, t);
            m_trail.push_back(idx);
            return true;
        }
        if (is_ground(p) || !is_app(p) || !is_app(t))
            return p == t;
        app* a = to_app(p);
        app* b = to_app(t);
        if (a->get_decl() != b->get_decl() || a->get_num_args() != b->get_num_args())
            return false;
        for (unsigned i = 0; i < a->get_num_args(); ++i)
            if (!match(a->get_arg(i), b->get_arg(i)))
                return false;
        return true;
    }

    void join(rule const& r, unsigned i) {
        if (m_refuted || ++m_steps > max_steps)
            return;
        if (i == r.hyps.size()) {
            if (!r.concl) {
                m_refuted = true;
                return;
            }
            var_subst sub(m, false);
            expr_ref c = sub(r.concl, m_subst.size(), m_subst.data());
            if (is_ground(c) && arg_depth(c) <= m_max_depth && !m_fact_set.contains(c))
                m_pending.push_back(c);
            return;
        }
        ptr_vector<expr> args;
        ptr_vector<expr>* b = nullptr;
        if (!m_index.find(head(r.hyps[i], args), b))
            return;
        for (unsigned j = 0, sz = b->size(); j < sz && !m_refuted; ++j) {
            unsigned mark = m_trail.size();
            if (match(r.hyps[i], (*b)[j]))
                join(r, i + 1);
            for (unsigned k = m_trail.size(); k-- > mark; )
                m_subst.set(m_trail[k], nullptr);
            m_trail.shrink(mark);
        }
    }

    void seed_instances(quantifier* q, expr_ref_vector const& terms, unsigned i) {
        if (++m_steps > max_steps)
            return;
        if (i == q->get_num_decls()) {
            var_subst sub(m);
            expr_ref fact = sub(q->get_expr(), m_subst);
            if (is_ground(fact)) {
                m_max_depth = std::max(m_max_depth, arg_depth(fact));
                add_fact(fact);
            }
            return;
        }
        for (expr* t : terms)
            if (t->get_sort() == q->get_decl_sort(i)) {
                m_subst.set(i, t);
                seed_instances(q, terms, i + 1);
            }
    }

    // With no ground facts, try instances of universal unit clauses at
    // subterms of a negative goal. A fresh constant names the counterexample
    // of an asserted existential; neither it nor its instances escape unless
    // saturation proves a contradiction.
    bool seed_from_goal(expr* goal, ptr_vector<quantifier> const& units, expr_ref& pinned) {
        expr* atom = nullptr;
        expr* body = nullptr;
        quantifier* ex = nullptr;
        if (is_exists(goal)) {
            ex = to_quantifier(goal);
            if (!m.is_not(ex->get_expr(), atom))
                return false;
        }
        else if (m.is_not(goal, body) && is_forall(body)) {
            ex = to_quantifier(body);
            atom = ex->get_expr();
        }
        else if (!m.is_not(goal, atom))
            return false;
        if (!is_atom(atom) || (ex && ex->get_num_decls() > 3))
            return false;
        pinned = atom;
        if (ex) {
            expr_ref_vector args(m);
            for (unsigned i = 0; i < ex->get_num_decls(); ++i)
                args.push_back(m.mk_fresh_const("horn", ex->get_decl_sort(i)));
            var_subst sub(m);
            pinned = sub(atom, args);
        }
        if (!is_ground(pinned))
            return false;
        expr_ref_vector terms(m);
        for (expr* t : subterms::all(pinned))
            if (!m.is_bool(t) && !m_arrays.is_array(t->get_sort()) && !terms.contains(t)) {
                if (terms.size() == 4)
                    return false;
                terms.push_back(t);
            }
        for (quantifier* q : units) {
            m_subst.resize(q->get_num_decls());
            seed_instances(q, terms, 0);
        }
        if (m_facts.empty())
            return false;
        rule r;
        r.hyps.push_back(pinned);
        m_rules.push_back(r);
        return true;
    }

public:
    tptp_horn_saturation_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s), m_arrays(m), m_facts(m), m_subst(m), m_pending(m) {}
    char const* name() const override { return "tptp-horn-saturation"; }
    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        m_rules.reset();
        m_facts.reset();
        m_fact_set.reset();
        m_index.reset();
        m_buckets.reset();
        m_steps = 0;
        m_max_depth = 0;
        m_refuted = false;
        unsigned size = 0;
        for (unsigned i = qhead(); i < qtail(); ++i)
            size += get_num_exprs(m_fmls[i].fml());
        if (size > max_problem_size)
            return;
        ptr_vector<quantifier> units;
        ptr_vector<expr> goals;
        for (unsigned i = qhead(); i < qtail(); ++i) {
            expr* f = m_fmls[i].fml();
            expr* a = nullptr;
            if (m_fmls[i].dep() || has_free_vars(f))
                continue;
            if (is_forall(f)) {
                quantifier* q = to_quantifier(f);
                if (q->get_num_decls() <= 3 && is_atom(q->get_expr()) && units.size() < 8)
                    units.push_back(q);
                else
                    add_rule(q->get_expr(), q->get_num_decls());
            }
            else if (m.is_not(f, a) && is_exists(a)) {
                expr_ref body(m.mk_not(to_quantifier(a)->get_expr()), m);
                add_rule(body, to_quantifier(a)->get_num_decls());
            }
            else if (is_ground(f) && is_atom(f))
                add_fact(f);
            else if (m.is_not(f, a) && is_ground(a) && is_atom(a)) {
                rule r;
                r.hyps.push_back(a);
                m_rules.push_back(r);
            }
            if (is_exists(f) || m.is_not(f))
                goals.push_back(f);
        }
        expr_ref pinned(m);
        bool seeded = false;
        if (m_facts.empty() && !units.empty() && !m_rules.empty())
            for (expr* goal : goals)
                if ((seeded = seed_from_goal(goal, units, pinned)))
                    break;
        bool has_goal = any_of(m_rules, [](rule const& r) { return !r.concl; });
        if (!has_goal || m_facts.empty())
            return;
        unsigned num_input = m_facts.size();
        for (unsigned round = 0; round < max_rounds && !m_refuted && m_steps <= max_steps; ++round) {
            unsigned before = m_facts.size();
            for (rule const& r : m_rules) {
                m_subst.reset();
                m_subst.resize(r.num_vars);
                m_trail.reset();
                m_pending.reset();
                join(r, 0);
                for (expr* c : m_pending)
                    add_fact(c);
                if (m_refuted)
                    break;
            }
            if (m_facts.size() == before)
                break;
        }
        if (!m_refuted)
            return;
        if (seeded) {
            IF_VERBOSE(3, verbose_stream() << "(tptp.horn-goal-seeds)\n");
            m_fmls.add(dependent_expr(m, m.mk_false(), nullptr, nullptr));
            return;
        }
        IF_VERBOSE(3, verbose_stream() << "(tptp.horn-saturation :derived " << (m_facts.size() - num_input) << ")\n");
        for (unsigned i = num_input; i < m_facts.size(); ++i)
            m_fmls.add(dependent_expr(m, m_facts.get(i), nullptr, nullptr));
    }
};

// forall xs. C or (forall ys. P and forall zs. Q) is equivalent to the clauses
// forall xs ys. C or P and forall xs zs. C or Q. Triggers of the outer
// quantifier cannot use terms under the nested universals, so the split is
// applied when some x occurs only there, or when a nested body has a single
// term mentioning all of xs and its own variables, which then becomes a
// trigger of the split clause.
class tptp_nested_universal_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_decls = 8;
    static constexpr unsigned max_clauses = 8;

    // c is forall ys. P under n outer variables: does P contain a term outside
    // further binders whose free variables include all outer and inner ones?
    bool has_covering_term(expr* c, unsigned n) {
        if (!is_forall(c))
            return false;
        quantifier* q = to_quantifier(c);
        unsigned total = n + q->get_num_decls();
        if (total > max_decls)
            return false;
        ptr_vector<expr> todo;
        todo.push_back(q->get_expr());
        expr_mark visited;
        while (!todo.empty()) {
            expr* e = todo.back();
            todo.pop_back();
            if (visited.is_marked(e) || !is_app(e))
                continue;
            visited.mark(e, true);
            app* a = to_app(e);
            // Boolean atoms such as membership make broad triggers; a covering
            // non-Boolean term is typically the left side of a recursion equation.
            if (a->get_family_id() != m.get_basic_family_id() && !m.is_bool(a)) {
                expr_free_vars vars(a);
                bool all = true;
                for (unsigned j = 0; j < total && all; ++j)
                    all = vars.contains(j);
                if (all)
                    return true;
            }
            for (expr* arg : *a)
                todo.push_back(arg);
        }
        return false;
    }

    bool split(quantifier* q, expr_ref_vector& result) {
        unsigned n = q->get_num_decls();
        expr* body = q->get_expr();
        ptr_vector<expr> disjuncts;
        if (m.is_or(body))
            disjuncts.append(to_app(body)->get_num_args(), to_app(body)->get_args());
        else
            disjuncts.push_back(body);
        unsigned chosen = disjuncts.size();
        for (unsigned j = 0; j < disjuncts.size(); ++j) {
            expr* d = disjuncts[j];
            // Merging a single nested universal into its parent only changes
            // which triggers are inferred; Z3 handles that case already.
            bool nested = m.is_and(d) &&
                std::any_of(to_app(d)->begin(), to_app(d)->end(), [](expr* c) { return is_forall(c); });
            if (!nested)
                continue;
            if (chosen != disjuncts.size())
                return false;
            chosen = j;
        }
        if (chosen == disjuncts.size())
            return false;
        ptr_vector<expr> conjuncts;
        expr* d = disjuncts[chosen];
        conjuncts.append(to_app(d)->get_num_args(), to_app(d)->get_args());
        if (conjuncts.size() > max_clauses)
            return false;
        // Variables visible outside the nested universals.
        expr_free_vars visible;
        for (unsigned j = 0; j < disjuncts.size(); ++j)
            if (j != chosen)
                visible.accumulate(disjuncts[j]);
        for (expr* c : conjuncts)
            if (!is_forall(c))
                visible.accumulate(c);
        bool hidden = false;
        for (unsigned j = 0; j < n && !hidden; ++j)
            hidden = !visible.contains(j);
        if (!hidden && !std::any_of(conjuncts.begin(), conjuncts.end(), [&](expr* c) { return has_covering_term(c, n); }))
            return false;
        var_shifter shift(m);
        for (expr* c : conjuncts) {
            unsigned k = is_forall(c) ? to_quantifier(c)->get_num_decls() : 0;
            if (n + k > max_decls)
                return false;
            expr_ref_vector clause(m);
            for (unsigned j = 0; j < disjuncts.size(); ++j) {
                if (j == chosen)
                    continue;
                expr_ref shifted(m);
                shift(disjuncts[j], k, shifted);
                clause.push_back(shifted);
            }
            clause.push_back(k ? to_quantifier(c)->get_expr() : c);
            sort_ref_vector sorts(m);
            svector<symbol> names;
            for (unsigned j = 0; j < n; ++j) {
                sorts.push_back(q->get_decl_sort(j));
                names.push_back(q->get_decl_name(j));
            }
            for (unsigned j = 0; j < k; ++j) {
                sorts.push_back(to_quantifier(c)->get_decl_sort(j));
                names.push_back(to_quantifier(c)->get_decl_name(j));
            }
            result.push_back(m.mk_forall(n + k, sorts.data(), names.data(), mk_or(clause)));
        }
        return true;
    }

public:
    tptp_nested_universal_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s) {}
    char const* name() const override { return "tptp-nested-universal"; }
    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        unsigned tail = qtail();
        for (unsigned i = qhead(); i < tail; ++i) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep() || !is_forall(f) || get_num_exprs(f) > 4096)
                continue;
            expr_ref_vector clauses(m);
            if (!split(to_quantifier(f), clauses))
                continue;
            IF_VERBOSE(3, verbose_stream() << "(tptp.nested-universal-split " << clauses.size() << ")\n");
            m_fmls.update(i, dependent_expr(m, clauses.get(0), nullptr, nullptr));
            for (unsigned j = 1; j < clauses.size(); ++j)
                m_fmls.add(dependent_expr(m, clauses.get(j), nullptr, nullptr));
        }
    }
};

// A top-level universal over a function sort is instantiated with the function
// witnesses of top-level existentials of that sort. Existentials are Skolemized
// to constants, and with choice, forall y. exists x. phi becomes
// forall y. phi[F y] for a fresh function constant F. Both steps preserve
// satisfiability; they run only when a universal can use the witness.
class tptp_function_witness_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_witnesses = 4;
    static constexpr unsigned max_formulas = 12;
    bool m_choice;
    array_util m_array;
    obj_hashtable<sort> m_demand;
    obj_map<sort, ptr_vector<expr>> m_witnesses;
    expr_ref_vector m_pinned;

    // f is universal over decls of q: forall q, or not (exists q).
    quantifier* as_universal(expr* f, bool& negated) {
        expr* g;
        negated = m.is_not(f, g);
        if (negated && is_exists(g))
            return to_quantifier(g);
        if (!negated && is_forall(f))
            return to_quantifier(f);
        return nullptr;
    }

    void collect_demand(expr* f) {
        expr *a, *b;
        if (m.is_and(f)) {
            for (expr* arg : *to_app(f))
                collect_demand(arg);
            return;
        }
        if (m.is_not(f, a) && m.is_or(a)) {
            for (expr* arg : *to_app(a))
                collect_demand(expr_ref(m.mk_not(arg), m));
            return;
        }
        if (m.is_not(f, a) && m.is_not(a, b)) {
            collect_demand(b);
            return;
        }
        bool negated;
        if (quantifier* q = as_universal(f, negated))
            for (unsigned i = 0; i < q->get_num_decls(); ++i)
                if (m_array.is_array(q->get_decl_sort(i)))
                    m_demand.insert(q->get_decl_sort(i));
    }

    void add_witness(expr* w) {
        sort* s = w->get_sort();
        auto& ws = m_witnesses.insert_if_not_there(s, ptr_vector<expr>());
        if (ws.size() < max_witnesses) {
            m_pinned.push_back(w);
            ws.push_back(w);
        }
    }

    bool has_demand(quantifier* q) {
        for (unsigned i = 0; i < q->get_num_decls(); ++i)
            if (m_demand.contains(q->get_decl_sort(i)))
                return true;
        return false;
    }

    // Is there a function witness of a demanded sort below the top-level existentials of f?
    bool yields_witness(expr* f) {
        expr* a;
        if (m.is_and(f)) {
            for (expr* arg : *to_app(f))
                if (yields_witness(arg))
                    return true;
            return false;
        }
        if (is_exists(f))
            return has_demand(to_quantifier(f)) || yields_witness(to_quantifier(f)->get_expr());
        if (m.is_not(f, a) && is_forall(a))
            return false;
        if (m_choice && is_forall(f) && is_exists(to_quantifier(f)->get_expr())) {
            quantifier* q = to_quantifier(f);
            quantifier* ex = to_quantifier(q->get_expr());
            ptr_vector<sort> domain;
            for (unsigned i = 0; i < q->get_num_decls(); ++i)
                domain.push_back(q->get_decl_sort(i));
            for (unsigned i = 0; i < ex->get_num_decls(); ++i)
                if (m_demand.contains(m_array.mk_array_sort(domain.size(), domain.data(), ex->get_decl_sort(i))))
                    return true;
        }
        return false;
    }

    expr_ref skolemize(expr* f) {
        expr_ref result(f, m);
        if (m.is_and(f)) {
            expr_ref_vector args(m);
            for (expr* arg : *to_app(f))
                args.push_back(skolemize(arg));
            return expr_ref(m.mk_and(args), m);
        }
        if (is_exists(f)) {
            quantifier* q = to_quantifier(f);
            expr_ref_vector consts(m);
            for (unsigned i = 0; i < q->get_num_decls(); ++i) {
                consts.push_back(m.mk_fresh_const(q->get_decl_name(i).str(), q->get_decl_sort(i)));
                if (m_demand.contains(q->get_decl_sort(i)))
                    add_witness(consts.back());
            }
            var_subst subst(m);
            return skolemize(subst(q->get_expr(), consts));
        }
        if (m_choice && is_forall(f) && is_exists(to_quantifier(f)->get_expr())) {
            quantifier* q = to_quantifier(f);
            quantifier* ex = to_quantifier(q->get_expr());
            unsigned n = q->get_num_decls(), k = ex->get_num_decls();
            ptr_vector<sort> domain;
            for (unsigned i = 0; i < n; ++i)
                domain.push_back(q->get_decl_sort(i));
            bool relevant = false;
            expr_ref_vector functions(m), applications(m);
            for (unsigned i = 0; i < k; ++i) {
                sort* fs = m_array.mk_array_sort(n, domain.data(), ex->get_decl_sort(i));
                functions.push_back(m.mk_fresh_const(ex->get_decl_name(i).str(), fs));
                relevant |= m_demand.contains(fs);
            }
            if (!relevant)
                return result;
            // Outer variables keep their indices, now relative to the outer binder.
            ptr_buffer<expr> args;
            for (unsigned i = 0; i < k; ++i) {
                args.reset();
                args.push_back(functions.get(i));
                for (unsigned j = 0; j < n; ++j)
                    args.push_back(m.mk_var(n - 1 - j, domain[j]));
                applications.push_back(m_array.mk_select(args.size(), args.data()));
                add_witness(functions.get(i));
            }
            // Inner variables become applications; outer variables drop below the removed binder.
            expr_ref_vector subst_args(m);
            for (unsigned i = 0; i < k; ++i)
                subst_args.push_back(applications.get(k - 1 - i));
            for (unsigned i = 0; i < n; ++i)
                subst_args.push_back(m.mk_var(i, domain[n - 1 - i]));
            var_subst subst(m, false);
            expr_ref body = subst(ex->get_expr(), subst_args);
            return expr_ref(m.update_quantifier(q, body), m);
        }
        return result;
    }

    void add_instances(expr* f) {
        expr* a;
        if (m.is_and(f)) {
            for (expr* arg : *to_app(f))
                add_instances(arg);
            return;
        }
        if (m.is_not(f, a) && m.is_or(a)) {
            for (expr* arg : *to_app(a))
                add_instances(expr_ref(m.mk_not(arg), m));
            return;
        }
        bool negated;
        quantifier* q = as_universal(f, negated);
        if (!q)
            return;
        unsigned n = q->get_num_decls();
        for (unsigned i = 0; i < n; ++i) {
            auto* entry = m_witnesses.find_core(q->get_decl_sort(i));
            if (!entry)
                continue;
            for (expr* w : entry->get_data().m_value) {
                // Keep the other decls bound, renumbered without decl i.
                expr_ref_vector args(m);
                ptr_vector<sort> sorts;
                svector<symbol> names;
                for (unsigned j = 0; j < n; ++j)
                    if (j != i) {
                        sorts.push_back(q->get_decl_sort(j));
                        names.push_back(q->get_decl_name(j));
                    }
                for (unsigned j = 0, pos = 0; j < n; ++j)
                    args.push_back(j == i ? w : m.mk_var(sorts.size() - 1 - pos++, q->get_decl_sort(j)));
                var_subst subst(m, true);
                expr_ref body = subst(q->get_expr(), args);
                expr_ref inst(body, m);
                if (!sorts.empty())
                    inst = m.mk_quantifier(q->get_kind(), sorts.size(), sorts.data(), names.data(), body,
                                           q->get_weight());
                if (negated)
                    inst = m.mk_not(inst);
                m_fmls.add(dependent_expr(m, inst, nullptr, nullptr));
            }
        }
    }

public:
    tptp_function_witness_simplifier(ast_manager& m, dependent_expr_state& s, bool choice) :
        dependent_expr_simplifier(m, s), m_choice(choice), m_array(m), m_pinned(m) {}

    char const* name() const override { return "tptp-function-witness"; }

    void reduce() override {
        // Library-sized inputs get witnesses (e.g. pair projections) that flood E-matching.
        if (proofs_enabled() || m.proofs_enabled() || qtail() - qhead() > max_formulas)
            return;
        m_demand.reset();
        m_witnesses.reset();
        m_pinned.reset();
        for (unsigned i : indices()) {
            if (m_fmls[i].dep())
                return;
            collect_demand(m_fmls[i].fml());
        }
        if (m_demand.empty())
            return;
        unsigned head = qhead(), tail = qtail();
        for (unsigned i = head; i < tail; ++i) {
            expr* f = m_fmls[i].fml();
            if (!yields_witness(f))
                continue;
            expr_ref g = skolemize(f);
            if (g != f)
                m_fmls.update(i, dependent_expr(m, g, nullptr, nullptr));
        }
        if (m_witnesses.empty())
            return;
        for (unsigned i = head; i < tail; ++i)
            add_instances(m_fmls[i].fml());
    }
};

// Leibniz instances for predicate variables applied to universally bound
// variables. For forall P : T -> Bool. Phi where Phi contains P(y) with y
// bound universally inside Phi, the instance P := (fun z => z != w) for a
// fresh universal w makes P(y) false at y := w, which exposes the remaining
// literals as facts about w. A negative occurrence uses P := (fun z => z = w).
// The opposite literal must apply P to a non-variable term t, so that the
// instance yields an equation w = t; induction over a relation such as
// membership, where P is only applied to variables, gives no such equation.
// This is the Leibniz equality elimination step of superposition provers;
// for an induction axiom it yields the case analysis "w is a base element or
// a successor".
class tptp_leibniz_variable_simplifier : public dependent_expr_simplifier {
    array_util m_array;
    unsigned m_outer = 0;

    expr_ref expose_universal(expr* f) {
        expr *outer, *inner;
        if (!m.is_not(f, outer) || !is_exists(outer) ||
            !m.is_not(to_quantifier(outer)->get_expr(), inner) || !is_forall(inner))
            return expr_ref(f, m);

        // not (exists x. not (forall y. B)) is forall x y. B.
        // Concatenating the binders preserves the de Bruijn indices in B.
        ptr_vector<sort> sorts;
        svector<symbol> names;
        for (expr* e : {outer, inner}) {
            quantifier* q = to_quantifier(e);
            for (unsigned i = 0; i < q->get_num_decls(); ++i) {
                sorts.push_back(q->get_decl_sort(i));
                names.push_back(q->get_decl_name(i));
            }
        }
        return expr_ref(m.mk_forall(sorts.size(), sorts.data(), names.data(), to_quantifier(inner)->get_expr()), m);
    }

    struct frame {
        unsigned num_decls;
        bool universal;
    };

    // Is variable index idx (relative to the body at the current depth) bound
    // universally, by a nested frame or by the outer quantifier other than P?
    static bool bound_universally(svector<frame> const& frames, unsigned idx, unsigned predicate,
                                  unsigned outer) {
        for (unsigned k = frames.size(); k-- > 0;) {
            if (idx < frames[k].num_decls)
                return frames[k].universal;
            idx -= frames[k].num_decls;
        }
        return idx < outer && idx != predicate;
    }

    static unsigned depth(svector<frame> const& frames) {
        unsigned d = 0;
        for (auto const& f : frames)
            d += f.num_decls;
        return d;
    }

    // Collect polarities for bound variables and a ground target for P := (fun z => z != target).
    void collect(expr* e, bool positive, unsigned predicate, svector<frame>& frames, bool& pos, bool& neg,
                 bool& pos_term, bool& neg_term, expr*& target) {
        expr *a, *b, *c;
        if (m.is_not(e, a))
            return collect(a, !positive, predicate, frames, pos, neg, pos_term, neg_term, target);
        if (m.is_and(e) || m.is_or(e)) {
            for (expr* arg : *to_app(e))
                collect(arg, positive, predicate, frames, pos, neg, pos_term, neg_term, target);
            return;
        }
        if (m.is_implies(e, a, b)) {
            collect(a, !positive, predicate, frames, pos, neg, pos_term, neg_term, target);
            collect(b, positive, predicate, frames, pos, neg, pos_term, neg_term, target);
            return;
        }
        if (m.is_ite(e, a, b, c) && m.is_bool(b)) {
            collect(b, positive, predicate, frames, pos, neg, pos_term, neg_term, target);
            collect(c, positive, predicate, frames, pos, neg, pos_term, neg_term, target);
            return;
        }
        if (is_quantifier(e)) {
            quantifier* q = to_quantifier(e);
            if (is_lambda(q))
                return;
            frames.push_back({q->get_num_decls(), is_forall(q) == positive});
            collect(q->get_expr(), positive, predicate, frames, pos, neg, pos_term, neg_term, target);
            frames.pop_back();
            return;
        }
        if (m_array.is_select(e) && to_app(e)->get_num_args() == 2) {
            expr* p = to_app(e)->get_arg(0);
            expr* y = to_app(e)->get_arg(1);
            if (!is_var(p) || to_var(p)->get_idx() != predicate + depth(frames))
                return;
            if (is_var(y) && bound_universally(frames, to_var(y)->get_idx(), predicate, m_outer))
                (positive ? pos : neg) = true;
            else if (!is_var(y))
                (positive ? pos_term : neg_term) = true;
            if (positive && !target && frames.empty() && is_app(y) && to_app(y)->get_num_args() &&
                is_ground(y) && !has_quantifiers(y) && get_num_exprs(y) <= 24)
                target = y;
        }
    }

    // Does variable idx occur in e other than as the head of an application?
    bool occurs_unapplied(expr* e, unsigned idx) {
        if (is_var(e))
            return to_var(e)->get_idx() == idx;
        if (is_quantifier(e)) {
            quantifier* q = to_quantifier(e);
            return occurs_unapplied(q->get_expr(), idx + q->get_num_decls());
        }
        app* a = to_app(e);
        for (unsigned i = 0; i < a->get_num_args(); ++i) {
            expr* arg = a->get_arg(i);
            if (i == 0 && m_array.is_select(a) && is_var(arg))
                continue;
            if (occurs_unapplied(arg, idx))
                return true;
        }
        return false;
    }

    // Does a quantifier in e bind a function?
    bool has_function_binder(expr* e) {
        for (expr* t : subterms::all(expr_ref(e, m)))
            if (is_quantifier(t) && !is_lambda(t))
                for (unsigned i = 0; i < to_quantifier(t)->get_num_decls(); ++i)
                    if (m_array.is_array(to_quantifier(t)->get_decl_sort(i)))
                        return true;
        return false;
    }

    // Instances that still quantify over functions are left to E-matching and MBQI.
    void add_instance(quantifier* q, unsigned i, bool equal, expr* target = nullptr) {
        expr_ref f = instance(q, i, equal, target);
        if (!has_function_binder(f))
            m_fmls.add(dependent_expr(m, f, nullptr, nullptr));
    }

    expr_ref instance(quantifier* q, unsigned i, bool equal, expr* target) {
        unsigned n = q->get_num_decls();
        sort* predicate = q->get_decl_sort(i);
        sort* domain = get_array_domain(predicate, 0);
        ptr_vector<sort> sorts;
        svector<symbol> names;
        if (!target) {
            sorts.push_back(domain);
            names.push_back(symbol("w"));
        }
        for (unsigned j = 0; j < n; ++j)
            if (j != i) {
                sorts.push_back(q->get_decl_sort(j));
                names.push_back(q->get_decl_name(j));
            }
        unsigned r = sorts.size();
        // Inside the lambda, z is var 0 and w is var r.
        expr_ref z(m.mk_var(0, domain), m), w(target ? target : m.mk_var(r, domain), m);
        expr_ref eq(m.mk_eq(z, w), m);
        symbol zname("z");
        expr_ref witness(m.mk_lambda(1, &domain, &zname, equal ? eq.get() : m.mk_not(eq)), m);
        expr_ref_vector args(m);
        for (unsigned j = 0, pos = target ? 0 : 1; j < n; ++j)
            args.push_back(j == i ? witness.get() : m.mk_var(r - 1 - pos++, q->get_decl_sort(j)));
        var_subst subst(m, true);
        expr_ref body = subst(q->get_expr(), args);
        expr_ref result(m);
        if (r)
            result = m.mk_quantifier(q->get_kind(), r, sorts.data(), names.data(), body, q->get_weight());
        else
            result = body;
        th_rewriter rw(m);
        rw(result);
        return result;
    }

public:
    tptp_leibniz_variable_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s), m_array(m) {}

    char const* name() const override { return "tptp-leibniz-variable"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        unsigned head = qhead(), tail = qtail();
        for (unsigned idx = head; idx < tail; ++idx) {
            if (m_fmls[idx].dep())
                continue;
            expr_ref f = expose_universal(m_fmls[idx].fml());
            if (!is_forall(f))
                continue;
            quantifier* q = to_quantifier(f);
            unsigned n = q->get_num_decls();
            for (unsigned i = 0; i < n; ++i) {
                sort* s = q->get_decl_sort(i);
                if (!m_array.is_array(s) || get_array_arity(s) != 1 || !m.is_bool(get_array_range(s)))
                    continue;
                // A predicate passed as an argument (e.g. to a choice operator) would turn the
                // witness into a new higher-order term.
                if (occurs_unapplied(q->get_expr(), n - 1 - i))
                    continue;
                bool pos = false, neg = false, pos_term = false, neg_term = false;
                expr* target = nullptr;
                svector<frame> frames;
                m_outer = n;
                collect(q->get_expr(), true, n - 1 - i, frames, pos, neg, pos_term, neg_term, target);
                if (pos && neg_term)
                    add_instance(q, i, false);
                else if (target && neg_term)
                    add_instance(q, i, false, target);
                if (neg)
                    add_instance(q, i, true);
            }
        }
    }
};

// Bounded narrowing of existential goals. A goal exists ws. s = t in a negative
// position (or forall ws. s != t in a positive one) is narrowed with the
// universal equations of the problem: a subterm of s or t is unified with a
// side of an equation and replaced by the other side, until s and t unify.
// The accumulated substitution gives witnesses u for ws, as in
// W * a = b ~> W1 * (W2 * a) = b ~> W1 * e = b ~> W1 = b, which yields
// W := b * j(a) in a group. The goal is replaced by the equivalent
// s[u] = t or exists ws. s = t, so the core sees the ground instance that
// E-matching cannot synthesize, since b * j(a) is not a ground term yet.
class tptp_narrowing_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_depth = 4;
    static constexpr unsigned max_nodes = 20000;
    static constexpr unsigned max_rules = 64;
    static constexpr unsigned max_term_size = 24;
    static constexpr unsigned max_vars = 64;
    static constexpr unsigned max_goals = 8;
    static constexpr unsigned max_problem_size = 2000;

    struct rule {
        expr* lhs;
        expr* rhs;
        unsigned num_vars;
    };

    array_util m_array;
    vector<rule> m_rules;
    unifier m_unify;
    substitution m_subst;
    unsigned m_nodes = 0;
    unsigned m_goals = 0;

    void add_rule(expr* f) {
        unsigned n = 0;
        if (is_forall(f)) {
            n = to_quantifier(f)->get_num_decls();
            f = to_quantifier(f)->get_expr();
        }
        expr *l, *r;
        if (m_rules.size() >= max_rules || !m.is_eq(f, l, r) || m.is_bool(l) || has_quantifiers(f) ||
            get_num_exprs(l) > max_term_size || get_num_exprs(r) > max_term_size || n > max_vars)
            return;
        used_vars uv;
        uv(f);
        if (uv.get_max_found_var_idx_plus_1() > n)
            return;
        m_rules.push_back({l, r, n});
    }

    // Narrows s = t with flexible variables below nvars; ws are the witness terms.
    bool search(expr* s, expr* t, expr_ref_vector const& ws, unsigned nvars, unsigned depth, expr_ref_vector& out) {
        if (++m_nodes > max_nodes || !m.inc())
            return false;
        used_vars uv;
        uv(s);
        uv(t);
        if (uv.get_max_found_var_idx_plus_1() > nvars || nvars > max_vars)
            return false;
        unsigned deltas0[] = {0, 0};
        m_subst.reset();
        if (m_unify(s, t, m_subst, false)) {
            out.reset();
            for (expr* w : ws) {
                expr_ref r(m);
                m_subst.apply(2, deltas0, expr_offset(w, 0), r);
                if (!is_ground(r))
                    return false;
                out.push_back(r);
            }
            return true;
        }
        if (depth == 0)
            return false;
        for (unsigned side = 0; side < 2; ++side) {
            expr* a = side == 0 ? s : t;
            expr* b = side == 0 ? t : s;
            ptr_vector<expr> todo;
            expr_mark visited;
            todo.push_back(a);
            while (!todo.empty()) {
                expr* u = todo.back();
                todo.pop_back();
                if (!is_app(u) || visited.is_marked(u))
                    continue;
                visited.mark(u, true);
                for (expr* arg : *to_app(u))
                    todo.push_back(arg);
                for (rule const& r : m_rules) {
                    if (nvars + r.num_vars > max_vars)
                        continue;
                    for (unsigned dir = 0; dir < 2; ++dir) {
                        expr* l = dir == 0 ? r.lhs : r.rhs;
                        expr* rr = dir == 0 ? r.rhs : r.lhs;
                        if (!is_app(l) || to_app(l)->get_decl() != to_app(u)->get_decl())
                            continue;
                        m_subst.reset();
                        if (!m_unify(u, l, m_subst))
                            continue;
                        unsigned deltas[] = {0, nvars};
                        expr_ref a1(m), b1(m), u1(m), r1(m);
                        m_subst.apply(2, deltas, expr_offset(a, 0), a1);
                        m_subst.apply(2, deltas, expr_offset(b, 0), b1);
                        m_subst.apply(2, deltas, expr_offset(u, 0), u1);
                        m_subst.apply(2, deltas, expr_offset(rr, 1), r1);
                        expr_ref_vector ws1(m);
                        for (expr* w : ws) {
                            expr_ref w1(m);
                            m_subst.apply(2, deltas, expr_offset(w, 0), w1);
                            ws1.push_back(w1);
                        }
                        expr_safe_replace replace(m);
                        replace.insert(u1, r1);
                        replace(a1);
                        if (get_num_exprs(a1) > max_term_size || get_num_exprs(b1) > max_term_size)
                            continue;
                        if (search(a1, b1, ws1, nvars + r.num_vars, depth - 1, out))
                            return true;
                        if (m_nodes > max_nodes)
                            return false;
                    }
                }
            }
        }
        return false;
    }

    // Replaces variables at or above k by the constants rigid[idx - k].
    expr_ref rigidify(expr* e, unsigned k, expr_ref_vector& rigid) {
        if (is_var(e)) {
            unsigned idx = to_var(e)->get_idx();
            if (idx < k)
                return expr_ref(e, m);
            idx -= k;
            if (rigid.size() <= idx)
                rigid.resize(idx + 1);
            if (!rigid.get(idx))
                rigid[idx] = m.mk_fresh_const("narrow", e->get_sort());
            return expr_ref(rigid.get(idx), m);
        }
        if (!is_app(e))
            return expr_ref(e, m);
        expr_ref_vector args(m);
        for (expr* arg : *to_app(e))
            args.push_back(rigidify(arg, k, rigid));
        return expr_ref(m.mk_app(to_app(e)->get_decl(), args.size(), args.data()), m);
    }

    expr_ref unrigidify(expr* e, expr_ref_vector const& rigid) {
        for (unsigned i = 0; i < rigid.size(); ++i)
            if (rigid.get(i) == e)
                return expr_ref(m.mk_var(i, e->get_sort()), m);
        if (!is_app(e))
            return expr_ref(e, m);
        expr_ref_vector args(m);
        for (expr* arg : *to_app(e))
            args.push_back(unrigidify(arg, rigid));
        return expr_ref(m.mk_app(to_app(e)->get_decl(), args.size(), args.data()), m);
    }

    // The body of a quantifier with k binders, var j := ws[j] and outer
    // variables shifted down by k.
    expr_ref instance(expr* e, unsigned k, expr_ref_vector const& ws) {
        if (is_var(e)) {
            unsigned idx = to_var(e)->get_idx();
            if (idx < k)
                return expr_ref(ws.get(idx), m);
            return expr_ref(m.mk_var(idx - k, e->get_sort()), m);
        }
        if (!is_app(e))
            return expr_ref(e, m);
        expr_ref_vector args(m);
        for (expr* arg : *to_app(e))
            args.push_back(instance(arg, k, ws));
        return expr_ref(m.mk_app(to_app(e)->get_decl(), args.size(), args.data()), m);
    }

    // Witnesses, indexed by variable, for the binders of q whose body is s = t.
    bool witnesses(quantifier* q, expr* s, expr* t, expr_ref_vector& args) {
        unsigned k = q->get_num_decls();
        for (unsigned i = 0; i < k; ++i)
            if (m_array.is_array(q->get_decl_sort(i)) || m.is_bool(q->get_decl_sort(i)))
                return false;
        if (has_quantifiers(s) || has_quantifiers(t) || ++m_goals > max_goals)
            return false;
        expr_ref_vector rigid(m);
        expr_ref s1 = rigidify(s, k, rigid), t1 = rigidify(t, k, rigid);
        expr_ref_vector ws(m), out(m);
        for (unsigned j = 0; j < k; ++j)
            ws.push_back(m.mk_var(j, q->get_decl_sort(k - 1 - j)));
        m_nodes = 0;
        for (unsigned depth = 1; depth <= max_depth; ++depth) {
            if (!search(s1, t1, ws, k, depth, out))
                continue;
            args.reset();
            for (unsigned j = 0; j < k; ++j)
                args.push_back(unrigidify(out.get(j), rigid));
            return true;
        }
        return false;
    }

    expr_ref rebuild(expr* e, bool pos) {
        expr *a, *b;
        if (m.is_not(e, a))
            return expr_ref(m.mk_not(rebuild(a, !pos)), m);
        if (m.is_implies(e, a, b))
            return expr_ref(m.mk_implies(rebuild(a, !pos), rebuild(b, pos)), m);
        if (m.is_and(e) || m.is_or(e)) {
            expr_ref_vector args(m);
            for (expr* arg : *to_app(e))
                args.push_back(rebuild(arg, pos));
            return expr_ref(m.mk_app(to_app(e)->get_decl(), args.size(), args.data()), m);
        }
        if (!is_quantifier(e) || is_lambda(e))
            return expr_ref(e, m);
        quantifier* q = to_quantifier(e);
        expr *body = q->get_expr(), *s, *t, *n;
        bool negated = m.is_not(body, n);
        if (negated)
            body = n;
        // exists ws. s = t in a negative position, or forall ws. s != t in a positive one.
        bool goal = m.is_eq(body, s, t) && !m.is_bool(s) &&
            ((is_exists(q) && !pos && !negated) || (is_forall(q) && pos && negated));
        if (!goal) {
            expr_ref nb = rebuild(q->get_expr(), pos);
            return expr_ref(m.update_quantifier(q, nb), m);
        }
        expr_ref_vector args(m);
        if (!witnesses(q, s, t, args))
            return expr_ref(e, m);
        expr_ref inst = instance(q->get_expr(), q->get_num_decls(), args);
        IF_VERBOSE(3, verbose_stream() << "(tptp.narrowing-witness " << mk_pp(inst, m) << ")\n");
        if (is_exists(q))
            return expr_ref(m.mk_or(inst, q), m);
        return expr_ref(m.mk_and(inst, q), m);
    }

public:
    tptp_narrowing_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s), m_array(m), m_unify(m), m_subst(m) {
        m_subst.reserve(2, 2 * max_vars);
    }

    char const* name() const override { return "tptp-narrowing"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        unsigned size = 0;
        for (unsigned i : indices())
            size += get_num_exprs(m_fmls[i].fml());
        if (size > max_problem_size)
            return;
        m_rules.reset();
        m_goals = 0;
        for (unsigned i : indices())
            add_rule(m_fmls[i].fml());
        if (m_rules.empty())
            return;
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep() || (is_forall(f) && m.is_eq(to_quantifier(f)->get_expr())))
                continue;
            expr_ref g = rebuild(f, true);
            if (g != f)
                m_fmls.update(i, dependent_expr(m, g, nullptr, nullptr));
        }
    }
};

// Higher-order unification for a function variable F with rigid arguments:
// a goal exists F. /\ F ss_i = t_i (or an axiom forall F. \/ F ss_i != t_i)
// with closed ss_i and t_i has the witness lambda xs. b built from the t_i by
// projection, b := x_j where ss_ij = t_i for all i, and imitation, b := g(..)
// where all t_i are applications of the same g. For example, F a b c = f b a
// and F c a c = f a c give F := lambda x y z. f y x. The goal is replaced by
// the equivalent G[w] \/ G (or G[w] /\ G for the axiom), as in narrowing.
class tptp_unification_witness_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_body = 256;
    array_util a;
    obj_hashtable<quantifier> m_done;
    expr_ref_vector m_pinned;

    struct problem {
        vector<ptr_vector<expr>> args;  // ss_i
        ptr_vector<expr> rhs;           // t_i
    };

    // F s1 .. sn as nested selects on var 0 of sort s.
    bool is_full_app(expr* e, sort* s, ptr_vector<expr>& args) {
        args.reset();
        while (a.is_select(e) && to_app(e)->get_num_args() == 2) {
            args.push_back(to_app(e)->get_arg(1));
            e = to_app(e)->get_arg(0);
        }
        if (!is_var(e) || to_var(e)->get_idx() != 0 || e->get_sort() != s || args.empty())
            return false;
        args.reverse();
        unsigned n = 0;
        for (sort* l = s; a.is_array(l) && get_array_arity(l) == 1; l = get_array_range(l))
            ++n;
        if (n != args.size())
            return false;
        for (expr* arg : args)
            if (!is_ground(arg))
                return false;
        return true;
    }

    bool add_equation(expr* e, sort* s, problem& p) {
        expr *l, *r;
        if (!m.is_eq(e, l, r))
            return false;
        ptr_vector<expr> args;
        if (!is_full_app(l, s, args))
            std::swap(l, r);
        if (!is_full_app(l, s, args) || !is_ground(r))
            return false;
        p.args.push_back(args);
        p.rhs.push_back(r);
        return true;
    }

    // A body b over xs with b[xs := ss_i] = t_i for every i, or null.
    expr_ref synth(problem const& p, ptr_vector<expr> const& ts, ptr_vector<sort> const& doms, unsigned& budget) {
        if (budget == 0)
            return expr_ref(m);
        --budget;
        unsigned n = doms.size();
        for (unsigned j = 0; j < n; ++j) {
            bool ok = doms[j] == ts[0]->get_sort();
            for (unsigned i = 0; ok && i < ts.size(); ++i)
                ok = p.args[i][j] == ts[i];
            if (ok)
                return expr_ref(m.mk_var(n - 1 - j, doms[j]), m);
        }
        if (!is_app(ts[0]))
            return expr_ref(m);
        app* t0 = to_app(ts[0]);
        for (expr* t : ts)
            if (!is_app(t) || to_app(t)->get_decl() != t0->get_decl() || to_app(t)->get_num_args() != t0->get_num_args())
                return expr_ref(m);
        expr_ref_vector new_args(m);
        ptr_vector<expr> sub;
        for (unsigned k = 0; k < t0->get_num_args(); ++k) {
            sub.reset();
            for (expr* t : ts)
                sub.push_back(to_app(t)->get_arg(k));
            expr_ref b = synth(p, sub, doms, budget);
            if (!b)
                return b;
            new_args.push_back(b);
        }
        return expr_ref(m.mk_app(t0->get_decl(), new_args.size(), new_args.data()), m);
    }

    expr_ref witness(quantifier* q, bool conj) {
        if (q->get_num_decls() != 1 || !a.is_array(q->get_decl_sort(0)))
            return expr_ref(m);
        sort* s = q->get_decl_sort(0);
        expr* body = q->get_expr();
        problem p;
        expr* e;
        if (conj && m.is_and(body)) {
            for (expr* arg : *to_app(body))
                if (!add_equation(arg, s, p))
                    return expr_ref(m);
        }
        else if (!conj && m.is_or(body)) {
            for (expr* arg : *to_app(body))
                if (!m.is_not(arg, e) || !add_equation(e, s, p))
                    return expr_ref(m);
        }
        else if (conj ? !add_equation(body, s, p) : !(m.is_not(body, e) && add_equation(e, s, p)))
            return expr_ref(m);
        ptr_vector<sort> doms;
        for (sort* l = s; a.is_array(l); l = get_array_range(l))
            doms.push_back(get_array_domain(l, 0));
        unsigned budget = max_body;
        expr_ref b = synth(p, p.rhs, doms, budget);
        if (!b)
            return b;
        for (unsigned j = doms.size(); j-- > 0;) {
            symbol x("x");
            b = m.mk_lambda(1, &doms[j], &x, b);
        }
        return b;
    }

    expr_ref rebuild(expr* e, bool pos) {
        expr *a1, *b1;
        if (m.is_not(e, a1))
            return expr_ref(m.mk_not(rebuild(a1, !pos)), m);
        if (m.is_implies(e, a1, b1))
            return expr_ref(m.mk_implies(rebuild(a1, !pos), rebuild(b1, pos)), m);
        if (m.is_and(e) || m.is_or(e)) {
            expr_ref_vector args(m);
            for (expr* arg : *to_app(e))
                args.push_back(rebuild(arg, pos));
            return expr_ref(m.mk_app(to_app(e)->get_decl(), args.size(), args.data()), m);
        }
        if (!is_quantifier(e) || is_lambda(e))
            return expr_ref(e, m);
        quantifier* q = to_quantifier(e);
        // exists F. /\ eqs in a negative position, forall F. \/ diseqs in a positive one.
        bool exists_goal = is_exists(q) && !pos;
        bool forall_goal = is_forall(q) && pos;
        if ((!exists_goal && !forall_goal) || m_done.contains(q))
            return expr_ref(e, m);
        m_done.insert(q);
        m_pinned.push_back(q);
        expr_ref w = witness(q, exists_goal);
        if (!w)
            return expr_ref(e, m);
        var_subst vs(m, false);
        expr* ws[1] = { w.get() };
        expr_ref inst = vs(q->get_expr(), 1, ws);
        th_rewriter rw(m);
        rw(inst);
        IF_VERBOSE(3, verbose_stream() << "(tptp.unification-witness " << mk_pp(w, m) << " " << mk_pp(inst, m) << ")\n");
        if (exists_goal)
            return expr_ref(m.mk_or(inst, q), m);
        return expr_ref(m.mk_and(inst, q), m);
    }

public:
    tptp_unification_witness_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s), a(m), m_pinned(m) {}

    char const* name() const override { return "tptp-unification-witness"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep())
                continue;
            expr_ref g = rebuild(f, true);
            if (g != f)
                m_fmls.update(i, dependent_expr(m, g, nullptr, nullptr));
        }
    }
};

// Cantor's diagonal argument. A surjection G from A onto functions A -> B,
// forall F. exists X. G X = F, is refuted by the diagonal
// F := lambda x. d (G x x), where d has no fixed point: not for B = Bool,
// or a function f with an axiom forall M. f M != M. E-matching cannot
// synthesize the diagonal, which superposition provers reach by
// unification and equality factoring. Each such quantifier QF. phi(F) is
// rewritten to QF. phi(F) and phi(diag) for a universal, or
// QF. phi(F) or phi(diag) for an existential, an equivalence in any
// polarity.
class tptp_diagonal_simplifier : public dependent_expr_simplifier {
    struct diag_cfg : public default_rewriter_cfg {
        ast_manager& m;
        array_util a;
        // A template f (var 0) for each sort.
        obj_map<sort, expr*> m_fixpoint_free;
        expr_ref_vector m_pinned;
        diag_cfg(ast_manager& m) : m(m), a(m), m_pinned(m) {}

        // f in a quantifier forall M. f M != M with closed f.
        void add_fixpoint_free(expr* e) {
            if (!is_forall(e) || to_quantifier(e)->get_num_decls() != 1)
                return;
            expr *body = to_quantifier(e)->get_expr(), *eq, *l, *r;
            if (!m.is_not(body, eq) || !m.is_eq(eq, l, r))
                return;
            if (is_var(l))
                std::swap(l, r);
if (!is_var(r) || to_var(r)->get_idx() != 0 || !is_app(l) || to_app(l)->get_num_args() == 0)
                return;
            app* t = to_app(l);
            expr* x = t->get_arg(t->get_num_args() - 1);
            if (x != r)
                return;
            if ((a.is_select(t) && t->get_num_args() == 2 && !has_free_vars(t->get_arg(0))) ||
                (is_uninterp(t) && t->get_num_args() == 1)) {
                m_pinned.push_back(t);
                m_fixpoint_free.insert_if_not_there(r->get_sort(), t);
            }
        }

        // d(e) for a function d without fixed points on the sort of e.
        expr* apply_fixpoint_free(expr* e) {
            if (m.is_bool(e))
                return m.mk_not(e);
            expr* f = nullptr;
            if (!m_fixpoint_free.find(e->get_sort(), f))
                return nullptr;
            var_subst subst(m, false);
            expr_ref r = subst(f, e);
            m_pinned.push_back(r);
            return r;
        }

        bool reduce_quantifier(quantifier* q, expr* body, expr* const*, expr* const*, expr_ref& result, proof_ref&) {
            if (is_lambda(q) || q->get_num_decls() != 1)
                return false;
            sort* fs = q->get_decl_sort(0);
            if (!a.is_array(fs) || get_array_arity(fs) != 1 || !is_quantifier(body) || is_lambda(body))
                return false;
            quantifier* inner = to_quantifier(body);
            sort* A = get_array_domain(fs, 0);
            if (inner->get_num_decls() != 1 || inner->get_decl_sort(0) != A)
                return false;
            expr *l, *r;
            if (!m.is_eq(inner->get_expr(), l, r))
                return false;
            if (is_var(l))
                std::swap(l, r);
            // l = t(X) with X variable 0 and F variable 1, such as G X.
            if (!is_var(r) || to_var(r)->get_idx() != 1 || l->get_sort() != fs)
                return false;
            expr_free_vars lv(l);
            if (!lv.contains(0) || lv.contains(1))
                return false;
            // t(x) inside lambda x: X becomes x and outer variables k move to
            // k - 1 (past F and X, under the new binder).
            expr_ref_vector inner_sub(m);
            for (unsigned k = 0; k < lv.size(); ++k)
                inner_sub.push_back(k == 0 ? m.mk_var(0, A) : m.mk_var(k == 1 ? 0 : k - 1, lv[k] ? lv[k] : m.mk_bool_sort()));
            var_subst shift(m, false);
            expr_ref x(m.mk_var(0, A), m);
            expr_ref txx(a.mk_select(shift(l, inner_sub), x), m);
            th_rewriter beta(m);
            beta(txx);
            expr_ref dg(apply_fixpoint_free(txx), m);
            if (!dg)
                return false;
            symbol name("x");
            expr_ref diag(m.mk_lambda(1, &A, &name, dg), m);
            if (diag->get_sort() != fs)
                return false;
            quantifier_ref q1(m.update_quantifier(q, body), m);
            // F := diag, and the outer variables move down past F's binder.
            expr_free_vars fv(body);
            expr_ref_vector sub(m);
            sub.push_back(diag);
            for (unsigned i = 1; i < fv.size(); ++i)
                sub.push_back(m.mk_var(i - 1, fv[i] ? fv[i] : m.mk_bool_sort()));
            var_subst subst(m, false);
            expr_ref instance = subst(body, sub);
            result = is_forall(q) ? m.mk_and(q1, instance) : m.mk_or(q1, instance);
            IF_VERBOSE(3, verbose_stream() << "(tptp.diagonal " << mk_pp(diag, m) << ")\n");
            return true;
        }
    };

public:
    tptp_diagonal_simplifier(ast_manager& m, dependent_expr_state& s) : dependent_expr_simplifier(m, s) {}

    char const* name() const override { return "tptp-diagonal"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        diag_cfg cfg(m);
        for (unsigned i = qhead(); i < qtail(); ++i)
            if (has_quantifiers(m_fmls[i].fml()))
                for (expr* t : subterms::all(expr_ref(m_fmls[i].fml(), m)))
                    cfg.add_fixpoint_free(t);
        rewriter_tpl<diag_cfg> rw(m, false, cfg);
        expr_ref r(m);
        proof_ref pr(m);
        for (unsigned i = qhead(); i < qtail(); ++i) {
            expr* f = m_fmls[i].fml();
            if (m_fmls[i].dep() || !has_quantifiers(f) || has_free_vars(f))
                continue;
            rw(f, r, pr);
            if (r != f)
                m_fmls.update(i, dependent_expr(m, r, nullptr, nullptr));
        }
    }
};
// Instances that superposition provers find by unification with ground
// terms, but that E-matching does not produce.
// (1) A universal over a set variable Y : T -> Bool, such as
//   forall X Y. sup X * sup Y = sup (lambda z. exists x y. X x and Y y and z = x * y),
// is instantiated with the empty and the full set when rewriting the instance
// removes a quantifier under a lambda: the set-builder lambda then becomes a
// constant set.
// In the axiom itself, preprocessing names the quantified lambda body, so an
// E-matching instance with Y = {} only equals sup {} after an extensionality
// step that the SMT core does not take.
// (2) A retraction axiom forall x. s[x] = x whose left side contains a lambda
// over x, such as sup {x} = x, is never triggered: no ground term matches s.
// Superposition uses it to rewrite any term x backwards. It is instantiated
// with the constants of the conjecture
// and the Skolem constants of top-level existentials over its sort, such as
// the negated conjecture.
// (3) A surjection forall y. exists xs. y = h(u[xs]) is instantiated with
// the constants c of the conjecture and with h(c); see
// add_surjection_instances.
// Instances of universals are sound, and Skolemization preserves
// satisfiability.
class tptp_extremal_instance_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_formulas = 64;
    static constexpr unsigned max_decls = 4;
    static constexpr unsigned max_instances = 16;
    static constexpr unsigned max_constants = 8;
    static constexpr unsigned max_fact_size = 64;
    array_util a;
    std::shared_ptr<tptp_goal_info> m_info;
    bool m_extremal;
    bool m_point_induction;

    // Number of quantifiers, other than lambdas, under a lambda in e.
    unsigned num_quantifiers_in_lambdas(expr* e) {
        unsigned n = 0;
        ptr_vector<expr> todo;
        expr_mark visited;
        for (expr* t : subterms::all(expr_ref(e, m)))
            if (is_lambda(t))
                todo.push_back(to_quantifier(t)->get_expr());
        while (!todo.empty()) {
            expr* t = todo.back();
            todo.pop_back();
            if (visited.is_marked(t))
                continue;
            visited.mark(t, true);
            if (is_quantifier(t)) {
                if (!is_lambda(t))
                    ++n;
                todo.push_back(to_quantifier(t)->get_expr());
            }
            else if (is_app(t))
                for (expr* arg : *to_app(t))
                    todo.push_back(arg);
        }
        return n;
    }

    // forall over the decls of q except decl k, of q's body with decl k := v.
    expr_ref instantiate(quantifier* q, unsigned k, expr* v) {
        unsigned n = q->get_num_decls();
        ptr_vector<sort> sorts;
        svector<symbol> names;
        for (unsigned j = 0; j < n; ++j)
            if (j != k) {
                sorts.push_back(q->get_decl_sort(j));
                names.push_back(q->get_decl_name(j));
            }
        // Variable i is decl n - 1 - i.
        expr_ref_vector sub(m);
        for (unsigned i = 0; i < n; ++i) {
            unsigned d = n - 1 - i;
            if (d == k)
                sub.push_back(v);
            else
                sub.push_back(m.mk_var(n - 2 - (d < k ? d : d - 1), q->get_decl_sort(d)));
        }
        var_subst subst(m, false);
        expr_ref body = subst(q->get_expr(), sub);
        if (n == 1)
            return body;
        return expr_ref(m.mk_forall(n - 1, sorts.data(), names.data(), body), m);
    }

    void add_set_instances(quantifier* q, unsigned& count) {
        unsigned n = q->get_num_decls();
        if (n > max_decls)
            return;
        unsigned before = num_quantifiers_in_lambdas(q);
        if (before == 0)
            return;
        th_rewriter rewrite(m);
        for (unsigned k = 0; k < n && count < max_instances; ++k) {
            sort* s = q->get_decl_sort(k);
            if (!a.is_array(s) || get_array_arity(s) != 1 || !m.is_bool(get_array_range(s)))
                continue;
            for (bool full : { false, true }) {
                if (count >= max_instances)
                    return;
                expr_ref v(a.mk_const_array(s, full ? m.mk_true() : m.mk_false()), m);
                expr_ref inst = instantiate(q, k, v);
                rewrite(inst);
                if (m.is_true(inst) || num_quantifiers_in_lambdas(inst) >= before)
                    continue;
                IF_VERBOSE(3, verbose_stream() << "(tptp.extremal-set " << q->get_decl_name(k) << " " << (full ? "full" : "empty") << ")\n");
                m_fmls.add(dependent_expr(m, inst, nullptr, nullptr));
                ++count;
            }
        }
    }

    // The sort of x in forall x. s[x] = x, where s contains a lambda over x,
    // such as sup {x}: no ground term matches s, so E-matching never uses
    // the axiom.
    sort* retraction_sort(expr* f) {
        if (!is_forall(f) || to_quantifier(f)->get_num_decls() != 1)
            return nullptr;
        quantifier* q = to_quantifier(f);
        expr *l, *r;
        if (!m.is_eq(q->get_expr(), l, r))
            return nullptr;
        if (is_var(l))
            std::swap(l, r);
        if (!is_var(r) || is_var(l) || !m.is_uninterp(r->get_sort()) || !has_free_vars(l))
            return nullptr;
        for (expr* t : subterms::all(expr_ref(l, m)))
            if (is_lambda(t) && has_free_vars(t))
                return r->get_sort();
        return nullptr;
    }

    void add_retraction_instances(unsigned& count) {
        unsigned_vector rets;
        obj_hashtable<sort> demand;
        for (unsigned i : indices())
            if (sort* s = retraction_sort(m_fmls[i].fml())) {
                rets.push_back(i);
                demand.insert(s);
            }
        if (rets.empty())
            return;
        var_subst subst(m);
        for (unsigned i : indices()) {
            expr* f = m_fmls[i].fml();
            expr* g;
            bool negated = m.is_not(f, g);
            quantifier* ex = nullptr;
            if (!negated && is_exists(f))
                ex = to_quantifier(f);
            else if (negated && is_forall(g))
                ex = to_quantifier(g);
            if (!ex || ex->get_num_decls() > max_decls)
                continue;
            bool demanded = false;
            for (unsigned k = 0; k < ex->get_num_decls(); ++k)
                demanded |= demand.contains(ex->get_decl_sort(k));
            if (!demanded)
                continue;
            expr_ref_vector consts(m);
            for (unsigned k = 0; k < ex->get_num_decls(); ++k)
                consts.push_back(m.mk_fresh_const(ex->get_decl_name(k).str(), ex->get_decl_sort(k)));
            expr_ref body = subst(ex->get_expr(), consts);
            if (negated)
                body = m.mk_not(body);
            m_fmls.update(i, dependent_expr(m, body, nullptr, nullptr));
        }
        // Constants of the conjecture and fresh constants, per sort.
        obj_map<sort, ptr_vector<expr>> constants;
        expr_mark seen;
        for (unsigned i : indices())
            for (expr* t : subterms::all(expr_ref(m_fmls[i].fml(), m)))
                if (is_uninterp_const(t) && demand.contains(t->get_sort()) && !seen.is_marked(t) &&
                    m_info->about_goal(to_app(t)->get_decl())) {
                    seen.mark(t, true);
                    constants.insert_if_not_there(t->get_sort(), ptr_vector<expr>()).push_back(t);
                }
        for (unsigned i : rets) {
            quantifier* q = to_quantifier(m_fmls[i].fml());
            auto* cs = constants.find_core(q->get_decl_sort(0));
            if (!cs || cs->get_data().m_value.size() > max_constants)
                continue;
            for (expr* c : cs->get_data().m_value) {
                if (count >= max_instances)
                    return;
                IF_VERBOSE(3, verbose_stream() << "(tptp.retraction " << mk_pp(c, m) << ")\n");
                m_fmls.add(dependent_expr(m, subst(q->get_expr(), c), nullptr, nullptr));
                ++count;
            }
        }
    }

    // e with existentials in positive positions (universals in negative ones)
    // that are not under another quantifier replaced by fresh constants.
    expr_ref skolemize(expr* e, bool pos) {
        expr *x, *y;
        if (m.is_not(e, x))
            return expr_ref(m.mk_not(skolemize(x, !pos)), m);
        if (m.is_implies(e, x, y))
            return expr_ref(m.mk_implies(skolemize(x, !pos), skolemize(y, pos)), m);
        if (m.is_and(e) || m.is_or(e)) {
            expr_ref_vector args(m);
            for (expr* arg : *to_app(e))
                args.push_back(skolemize(arg, pos));
            return expr_ref(m.mk_app(to_app(e)->get_decl(), args.size(), args.data()), m);
        }
        if (is_quantifier(e) && !is_lambda(e) && is_exists(e) == pos &&
            to_quantifier(e)->get_num_decls() <= max_decls) {
            quantifier* q = to_quantifier(e);
            expr_ref_vector consts(m);
            for (unsigned k = 0; k < q->get_num_decls(); ++k)
                consts.push_back(m.mk_fresh_const(q->get_decl_name(k).str(), q->get_decl_sort(k)));
            var_subst subst(m);
            return skolemize(subst(q->get_expr(), consts), pos);
        }
        return expr_ref(e, m);
    }

    // Conjuncts of e, through and and not or.
    void split(expr* e, expr_ref_vector& out) {
        expr* x;
        if (m.is_and(e)) {
            for (expr* arg : *to_app(e))
                split(arg, out);
        }
        else if (m.is_not(e, x) && m.is_or(x)) {
            for (expr* arg : *to_app(x))
                split(mk_not(m, arg), out);
        }
        else if (m.is_not(e, x) && m.is_not(x, x))
            split(x, out);
        else
            out.push_back(e);
    }

    // For forall y. exists xs. y = t[xs] with y not in t and t = h(u) for a
    // closed unary function or array h, the sort of y and t's head.
    sort* surjection_sort(expr* f, app*& head) {
        if (!is_forall(f) || to_quantifier(f)->get_num_decls() != 1)
            return nullptr;
        expr* body = to_quantifier(f)->get_expr();
        if (!is_exists(body))
            return nullptr;
        quantifier* ex = to_quantifier(body);
        unsigned k = ex->get_num_decls();
        expr *l, *r;
        if (!m.is_eq(ex->get_expr(), l, r))
            return nullptr;
        if (is_var(l) && to_var(l)->get_idx() == k)
            std::swap(l, r);
        if (!is_var(r) || to_var(r)->get_idx() != k || !m.is_uninterp(r->get_sort()) || !is_app(l))
            return nullptr;
        expr_free_vars fv(l);
        if (fv.contains(k))
            return nullptr;
        app* t = to_app(l);
        sort* s = r->get_sort();
        bool closed_select = a.is_select(t) && t->get_num_args() == 2 && !has_free_vars(t->get_arg(0)) &&
            t->get_arg(1)->get_sort() == s;
        bool unary = is_uninterp(t) && t->get_num_args() == 1 && t->get_arg(0)->get_sort() == s;
        if (!closed_select && !unary)
            return nullptr;
        head = t;
        return s;
    }

    // Does e contain forall y. exists xs. y = t, or forall x y. s = s' => x = y?
    // A check without allocation: Skolemizing a copy perturbs AST ids.
    void find_surjection_and_injection(expr* e, bool& surj, bool& inj) {
        for (expr* t : subterms::all(expr_ref(e, m))) {
            if (!is_forall(t))
                continue;
            quantifier* q = to_quantifier(t);
            expr* body = q->get_expr();
            expr *l, *r, *x, *y;
            if (q->get_num_decls() == 1 && is_exists(body)) {
                quantifier* ex = to_quantifier(body);
                unsigned k = ex->get_num_decls();
                if (m.is_eq(ex->get_expr(), l, r) && is_var(l) && to_var(l)->get_idx() == k)
                    std::swap(l, r);
                if (m.is_eq(ex->get_expr()) && is_app(l) && is_var(r) && to_var(r)->get_idx() == k)
                    surj = true;
            }
            if (q->get_num_decls() == 2) {
                expr *p = nullptr, *c = nullptr;
                if (!m.is_implies(body, p, c) && m.is_or(body) && to_app(body)->get_num_args() == 2 &&
                    m.is_not(to_app(body)->get_arg(0), p))
                    c = to_app(body)->get_arg(1);
                if (p && c && m.is_eq(p, l, r) && m.is_eq(c, x, y) && is_var(x) && is_var(y) && x != y && !m.is_bool(l))
                    inj = true;
            }
        }
    }

    // A surjection forall y. exists xs. y = h(u[xs]), once Skolemized, is
    // triggered only by its Skolem function: no ground term ever matches it,
    // while superposition rewrites any term y with it. It is instantiated
    // with the constants c of the conjecture and with h(c), whose instance
    // gives h(c) a preimage that injectivity of a composite through h can
    // cancel. Outer existentials, including the negated conjecture's, are
    // Skolemized and conjunctions split to expose these constants. This is
    // only done when an injectivity property is present.
    void add_surjection_instances(unsigned& count) {
        bool surj = false, inj = false;
        for (unsigned i : indices())
            find_surjection_and_injection(m_fmls[i].fml(), surj, inj);
        if (!surj || !inj)
            return;
        expr_ref_vector fmls(m);
        unsigned_vector start;
        for (unsigned i : indices()) {
            start.push_back(fmls.size());
            split(skolemize(m_fmls[i].fml(), true), fmls);
        }
        start.push_back(fmls.size());
        ptr_vector<app> heads;
        ptr_vector<expr> surjs;
        obj_hashtable<sort> demand;
        for (expr* f : fmls) {
            app* head = nullptr;
            if (sort* s = surjection_sort(f, head)) {
                surjs.push_back(f);
                heads.push_back(head);
                demand.insert(s);
            }
        }
        if (surjs.empty())
            return;
        obj_map<sort, ptr_vector<expr>> constants;
        expr_mark seen;
        for (expr* f : fmls)
            for (expr* t : subterms::all(expr_ref(f, m)))
                if (is_uninterp_const(t) && demand.contains(t->get_sort()) && !seen.is_marked(t) &&
                    m_info->about_goal(to_app(t)->get_decl())) {
                    seen.mark(t, true);
                    constants.insert_if_not_there(t->get_sort(), ptr_vector<expr>()).push_back(t);
                }
        var_subst subst(m);
        expr_ref_vector instances(m);
        for (unsigned j = 0; j < surjs.size(); ++j) {
            quantifier* q = to_quantifier(surjs[j]);
            auto* cs = constants.find_core(q->get_decl_sort(0));
            if (!cs || cs->get_data().m_value.size() > max_constants)
                continue;
            app* h = heads[j];
            for (expr* c : cs->get_data().m_value) {
                expr_ref hc(a.is_select(h) ? a.mk_select(h->get_arg(0), c) : m.mk_app(h->get_decl(), c), m);
                for (expr* y : { c, hc.get() }) {
                    if (count >= max_instances)
                        break;
                    IF_VERBOSE(3, verbose_stream() << "(tptp.surjection " << mk_pp(y, m) << ")\n");
                    instances.push_back(subst(q->get_expr(), y));
                    ++count;
                }
            }
        }
        if (instances.empty())
            return;
        // Replace only the formulas that were Skolemized or split.
        unsigned head = qhead(), tail = qtail();
        for (unsigned i = head, j = 0; i < tail; ++i, ++j) {
            unsigned b = start[j], e = start[j + 1];
            if (e == b + 1 && fmls.get(b) == m_fmls[i].fml())
                continue;
            m_fmls.update(i, dependent_expr(m, e > b ? fmls.get(b) : m.mk_true(), nullptr, nullptr));
            for (unsigned k = b + 1; k < e; ++k)
                m_fmls.add(dependent_expr(m, fmls.get(k), nullptr, nullptr));
        }
        for (expr* f : instances)
            m_fmls.add(dependent_expr(m, f, nullptr, nullptr));
    }

    // The conclusion V[t] of a rule forall V. not premises or V[t] over a
    // predicate V, given as the disjunct, or nullptr. The premises must
    // quantify over V, as the step case of an induction does, and t must not
    // contain V.
    expr* point_conclusion(quantifier* q) {
        if (!is_forall(q) || q->get_num_decls() != 1)
            return nullptr;
        sort* s = q->get_decl_sort(0);
        if (!a.is_array(s) || get_array_arity(s) != 1 || !m.is_bool(get_array_range(s)))
            return nullptr;
        expr* body = q->get_expr();
        expr *x, *y;
        ptr_vector<expr> disjuncts;
        if (m.is_implies(body, x, y)) {
            disjuncts.push_back(x);
            disjuncts.push_back(y);
        }
        else if (m.is_or(body))
            disjuncts.append(to_app(body)->get_num_args(), to_app(body)->get_args());
        else
            return nullptr;
        expr* conclusion = nullptr;
        bool step_premise = false;
        for (expr* d : disjuncts) {
            if (a.is_select(d) && to_app(d)->get_num_args() == 2 && is_var(to_app(d)->get_arg(0)) &&
                to_var(to_app(d)->get_arg(0))->get_idx() == 0) {
                expr_free_vars fv(to_app(d)->get_arg(1));
                if (!fv.contains(0))
                    conclusion = d;
            }
            else if (has_step(d))
                step_premise = true;
        }
        return step_premise ? conclusion : nullptr;
    }

    // Does d, under the rule's binder for V (variable 0), apply V to a term
    // with a variable of a nested quantifier, as in forall u. V[u] => V[f(u)]?
    bool has_step(expr* d) {
        svector<std::pair<expr*, unsigned>> todo;
        std::set<std::pair<unsigned, unsigned>> seen;
        todo.push_back({d, 0});
        while (!todo.empty()) {
            auto [e, depth] = todo.back();
            todo.pop_back();
            if (!seen.insert({e->get_id(), depth}).second)
                continue;
            if (is_quantifier(e)) {
                todo.push_back({to_quantifier(e)->get_expr(), depth + to_quantifier(e)->get_num_decls()});
                continue;
            }
            if (!is_app(e))
                continue;
            if (depth > 0 && a.is_select(e) && to_app(e)->get_num_args() == 2) {
                expr* v = to_app(e)->get_arg(0);
                if (is_var(v) && to_var(v)->get_idx() == depth) {
                    expr_free_vars fv(to_app(e)->get_arg(1));
                    for (unsigned i = 0; i < depth; ++i)
                        if (fv.contains(i))
                            return true;
                }
            }
            for (expr* arg : *to_app(e))
                todo.push_back({arg, depth});
        }
        return false;
    }

    // Does Skolemizing and splitting e, as below, expose a top-level rule
    // with a point conclusion? A check without allocation.
    bool exposes_point_rule(expr* e, bool pos) {
        expr* x;
        if (m.is_not(e, x))
            return exposes_point_rule(x, !pos);
        if ((pos && m.is_and(e)) || (!pos && m.is_or(e))) {
            for (expr* arg : *to_app(e))
                if (exposes_point_rule(arg, pos))
                    return true;
            return false;
        }
        if (is_quantifier(e) && !is_lambda(e) && is_exists(e) == pos &&
            to_quantifier(e)->get_num_decls() <= max_decls)
            return exposes_point_rule(to_quantifier(e)->get_expr(), pos);
        return pos && is_forall(e) && point_conclusion(to_quantifier(e));
    }

    // The formulas that Skolemizing and splitting e produces, as subterms of
    // e with the Skolemized binders their free variables refer to (outermost
    // first) and their polarity: a piece p with pos = false stands for not p.
    using binder = std::pair<quantifier*, unsigned>;
    struct piece {
        expr* e;
        bool pos;
        svector<binder> ctx;
    };

    void expose(expr* e, bool pos, svector<binder>& ctx, vector<piece>& out) {
        expr* x;
        if (m.is_not(e, x)) {
            expose(x, !pos, ctx, out);
            return;
        }
        if ((pos && m.is_and(e)) || (!pos && m.is_or(e))) {
            for (expr* arg : *to_app(e))
                expose(arg, pos, ctx, out);
            return;
        }
        if (is_quantifier(e) && !is_lambda(e) && is_exists(e) == pos &&
            to_quantifier(e)->get_num_decls() <= max_decls) {
            quantifier* q = to_quantifier(e);
            unsigned n = q->get_num_decls();
            for (unsigned k = 0; k < n; ++k)
                ctx.push_back({q, k});
            expose(q->get_expr(), pos, ctx, out);
            ctx.shrink(ctx.size() - n);
            return;
        }
        out.push_back({e, pos, ctx});
    }

    // Does the piece mention the term t of a rule, where t is a variable
    // for the Skolemized binder b, or a closed term?
    bool mentions(piece const& p, expr* t, binder const* b) {
        if (!b)
            return occurs(t, p.e);
        svector<std::pair<expr*, unsigned>> todo;
        std::set<std::pair<unsigned, unsigned>> seen;
        todo.push_back({p.e, 0});
        while (!todo.empty()) {
            auto [e, depth] = todo.back();
            todo.pop_back();
            if (!seen.insert({e->get_id(), depth}).second)
                continue;
            if (is_var(e)) {
                unsigned i = to_var(e)->get_idx();
                if (i >= depth && i - depth < p.ctx.size() && p.ctx[p.ctx.size() - 1 - (i - depth)] == *b)
                    return true;
            }
            else if (is_quantifier(e))
                todo.push_back({to_quantifier(e)->get_expr(), depth + to_quantifier(e)->get_num_decls()});
            else if (is_app(e))
                for (expr* arg : *to_app(e))
                    todo.push_back({arg, depth});
        }
        return false;
    }

    // A rule whose conclusion term t is a Skolemized variable or a closed
    // term about the goal, with goal facts about t but no positive atom
    // about t. This predicts, without allocation, whether
    // add_point_induction_instances adds an instance.
    bool has_point_instance() {
        vector<piece> pieces;
        svector<binder> ctx;
        for (unsigned i : indices()) {
            if (!exposes_point_rule(m_fmls[i].fml(), true))
                continue;
            for (unsigned j : indices())
                expose(m_fmls[j].fml(), true, ctx, pieces);
            break;
        }
        for (piece const& r : pieces) {
            if (!r.pos || !is_forall(r.e))
                continue;
            expr* conclusion = point_conclusion(to_quantifier(r.e));
            if (!conclusion)
                continue;
            expr* t = to_app(conclusion)->get_arg(1);
            binder b;
            binder const* pb = nullptr;
            if (is_var(t)) {
                unsigned i = to_var(t)->get_idx();
                if (i == 0 || i - 1 >= r.ctx.size())
                    continue;
                b = r.ctx[r.ctx.size() - i];
                pb = &b;
            }
            else {
                if (has_free_vars(t))
                    continue;
                bool about = false;
                for (expr* s : subterms::all(expr_ref(t, m)))
                    about |= is_uninterp_const(s) && m_info->about_goal(to_app(s)->get_decl());
                if (!about)
                    continue;
            }
            bool fact = false, positive_atom = false;
            for (piece const& p : pieces) {
                if (&p == &r || get_num_exprs(p.e) + (p.pos ? 0 : 1) > max_fact_size ||
                    (p.pos && is_forall(p.e) && point_conclusion(to_quantifier(p.e))) || !mentions(p, t, pb))
                    continue;
                fact = true;
                positive_atom |= p.pos && is_app(p.e) && !m.is_not(p.e) && !m.is_and(p.e) && !m.is_or(p.e) &&
                    !has_quantifiers(p.e);
            }
            if (fact && !positive_atom)
                return true;
        }
        return false;
    }

    // An induction rule forall V. not base or not step or V[t] proves a goal
    // F(t) about a closed term t only for V := lambda y. not F[t := y], as for
    // goal induction. Superposition finds this instance by unifying V[t]
    // with the goal literal. Outer existentials, including those of the
    // negated conjecture, are Skolemized and conjunctions split to expose
    // the rules and the small closed facts F about t, which must mention a
    // constant of the goal. Skolemizing a copy perturbs AST ids, so it is
    // only built when the allocation-free check predicts an instance.
    void add_point_induction_instances(unsigned& count) {
        if (!has_point_instance())
            return;
        expr_ref_vector fmls(m);
        unsigned_vector start;
        for (unsigned i : indices()) {
            start.push_back(fmls.size());
            split(skolemize(m_fmls[i].fml(), true), fmls);
        }
        start.push_back(fmls.size());
        var_subst subst(m);
        th_rewriter rewrite(m);
        expr_ref_vector instances(m);
        for (expr* r : fmls) {
            if (!is_forall(r))
                continue;
            quantifier* q = to_quantifier(r);
            expr* conclusion = point_conclusion(q);
            if (!conclusion)
                continue;
            expr* t = to_app(conclusion)->get_arg(1);
            if (has_free_vars(t))
                continue;
            bool about = false;
            for (expr* s : subterms::all(expr_ref(t, m)))
                about |= is_uninterp_const(s) && m_info->about_goal(to_app(s)->get_decl());
            if (!about)
                continue;
            ptr_vector<expr> facts;
            bool positive_atom = false;
            for (expr* f : fmls) {
                if (f == r || has_free_vars(f) || get_num_exprs(f) > max_fact_size || !occurs(t, f) ||
                    (is_forall(f) && point_conclusion(to_quantifier(f))))
                    continue;
                facts.push_back(f);
                positive_atom |= is_app(f) && !m.is_not(f) && !m.is_and(f) && !m.is_or(f) && !has_quantifiers(f);
            }
            // A positive fact about t, such as the base case of an inductive
            // goal, is a hypothesis rather than a goal: the abstracted property
            // then no longer follows the goal, and the instance only burdens
            // model construction.
            if (facts.empty() || positive_atom || count >= max_instances)
                continue;
            expr_ref F(::mk_and(m, facts.size(), facts.data()), m);
            expr_ref body = expr_abstract(m, 0, 1, &t, F);
            sort* T = t->get_sort();
            symbol name("y");
            expr_ref p(m.mk_lambda(1, &T, &name, m.mk_not(body)), m);
            expr_ref instance = subst(q->get_expr(), p);
            rewrite(instance);
            IF_VERBOSE(3, verbose_stream() << "(tptp.point-induction " << mk_pp(t, m) << " " << mk_pp(F, m) << ")\n");
            instances.push_back(instance);
            ++count;
        }
        if (instances.empty())
            return;
        unsigned head = qhead(), tail = qtail();
        for (unsigned i = head, j = 0; i < tail; ++i, ++j) {
            unsigned b = start[j], e = start[j + 1];
            if (e == b + 1 && fmls.get(b) == m_fmls[i].fml())
                continue;
            m_fmls.update(i, dependent_expr(m, e > b ? fmls.get(b) : m.mk_true(), nullptr, nullptr));
            for (unsigned k = b + 1; k < e; ++k)
                m_fmls.add(dependent_expr(m, fmls.get(k), nullptr, nullptr));
        }
        for (expr* f : instances)
            m_fmls.add(dependent_expr(m, f, nullptr, nullptr));
    }

public:
    tptp_extremal_instance_simplifier(ast_manager& m, dependent_expr_state& s, std::shared_ptr<tptp_goal_info> info,
                                      bool extremal, bool point_induction) :
        dependent_expr_simplifier(m, s), a(m), m_info(std::move(info)), m_extremal(extremal), m_point_induction(point_induction) {}

    char const* name() const override { return "tptp-extremal-instance"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled() || qtail() - qhead() > max_formulas)
            return;
        for (unsigned i : indices())
            if (m_fmls[i].dep())
                return;
        unsigned count = 0;
        unsigned head = qhead(), tail = qtail();
        if (m_extremal) {
            for (unsigned i = head; i < tail; ++i) {
                expr* f = m_fmls[i].fml();
                if (is_forall(f) && has_quantifiers(to_quantifier(f)->get_expr()))
                    add_set_instances(to_quantifier(f), count);
            }
            add_retraction_instances(count);
            add_surjection_instances(count);
        }
        if (m_point_induction)
            add_point_induction_instances(count);
    }
};

// Induction with an abstracted goal. An induction rule
//   forall V. not(base) or not(step) or forall x : T. Q(x, V)
// proves the goal F(c) about a constant c only when V is instantiated with
// the set {y | not F(y)}. This term does not occur in the problem, and
// E-matching cannot build it; superposition provers find it by
// higher-order unification with the goal. For each small closed formula F
// that mentions a constant c of sort T, a fresh predicate p is defined by
// forall y. p[y] <=> not F[c := y]. The rule is instantiated with p, or
// with comp(p) when V ranges over a sort with a comprehension function
// comp from predicates on T, such as setof. Instances of universals are
// sound, and p is defined as a fresh symbol. F is the conjunction of all
// small facts about c, so hypotheses about c enter the property. Only
// constants of the conjecture and Skolem constants are considered.
class tptp_goal_induction_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_formulas = 32;
    static constexpr unsigned max_goal_size = 64;
    static constexpr unsigned max_instances = 6;
    array_util a;
    obj_map<expr, expr*> m_preds;
    expr_ref_vector m_pinned;
    std::shared_ptr<tptp_goal_info> m_info;

    // The sort T of the conclusion forall x : T. Q(x, V) of a rule over V,
    // where Q is an atom V[x] or mem(x, V) and other disjuncts are premises.
    sort* element_sort(quantifier* q) {
        if (q->get_num_decls() != 1 || !m.is_or(q->get_expr()) || to_app(q->get_expr())->get_num_args() < 2)
            return nullptr;
        for (expr* d : *to_app(q->get_expr())) {
            if (!is_forall(d) || to_quantifier(d)->get_num_decls() != 1)
                continue;
            expr* atom = to_quantifier(d)->get_expr();
            if (!is_app(atom) || !m.is_bool(atom) || to_app(atom)->get_num_args() != 2)
                continue;
            if (!a.is_select(atom) && !is_uninterp(atom))
                continue;
            // Both the element (variable 0) and V (variable 1) are arguments,
            // possibly of a curried select.
            expr* f = to_app(atom)->get_arg(0);
            expr* x = to_app(atom)->get_arg(1);
            bool has_v = is_var(f) && to_var(f)->get_idx() == 1;
            if (!has_v && a.is_select(atom) && a.is_select(f) && to_app(f)->get_num_args() == 2) {
                expr* y = to_app(f)->get_arg(1);
                has_v = is_var(x) && to_var(x)->get_idx() == 1 && is_var(y) && to_var(y)->get_idx() == 0;
                if (has_v)
                    return to_quantifier(d)->get_decl_sort(0);
            }
            if (has_v && is_var(x) && to_var(x)->get_idx() == 0)
                return to_quantifier(d)->get_decl_sort(0);
            if (is_uninterp(atom) && is_var(f) && to_var(f)->get_idx() == 0 && is_var(x) && to_var(x)->get_idx() == 1)
                return to_quantifier(d)->get_decl_sort(0);
        }
        return nullptr;
    }

    // A term of sort s built from the predicate p of sort T -> Bool.
    expr* witness(sort* s, expr* p) {
        if (p->get_sort() == s)
            return p;
        sort* dom = p->get_sort();
        for (unsigned i = qhead(); i < qtail(); ++i)
            for (expr* t : subterms::all(expr_ref(m_fmls[i].fml(), m))) {
                if (!is_app(t) || !is_uninterp(t))
                    continue;
                func_decl* f = to_app(t)->get_decl();
                if (f->get_arity() == 0 && a.is_array(t) && get_array_arity(t->get_sort()) == 1 &&
                    get_array_domain(t->get_sort(), 0) == dom && get_array_range(t->get_sort()) == s)
                    return a.mk_select(t, p);
                if (f->get_arity() == 1 && f->get_domain(0) == dom && f->get_range() == s)
                    return m.mk_app(f, p);
            }
        return nullptr;
    }

    expr* predicate(sort* T, expr* body) {
        expr* p = nullptr;
        if (m_preds.find(body, p))
            return p;
        sort* s = a.mk_array_sort(T, m.mk_bool_sort());
        func_decl* f = m.mk_fresh_func_decl("ind", 0, nullptr, s, false);
        m_fmls.model_trail().hide(f);
        p = m.mk_const(f);
        expr_ref neg(m.mk_not(body), m);
        expr_ref sel(a.mk_select(p, m.mk_var(0, T)), m);
        symbol name("y");
        expr* pat = m.mk_pattern(to_app(sel));
        m_fmls.add(dependent_expr(m, m.mk_forall(1, &T, &name, m.mk_implies(sel, neg), 0, symbol::null, symbol::null, 1, &pat), nullptr, nullptr));
        m_fmls.add(dependent_expr(m, m.mk_forall(1, &T, &name, m.mk_implies(neg, sel)), nullptr, nullptr));
        m_pinned.push_back(body);
        m_pinned.push_back(p);
        m_preds.insert(body, p);
        return p;
    }

public:
    tptp_goal_induction_simplifier(ast_manager& m, dependent_expr_state& s, std::shared_ptr<tptp_goal_info> info) :
        dependent_expr_simplifier(m, s), a(m), m_pinned(m), m_info(std::move(info)) {}

    char const* name() const override { return "tptp-goal-induction"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled() || qtail() - qhead() > max_formulas)
            return;
        unsigned head = qhead(), tail = qtail();
        ptr_vector<quantifier> rules;
        for (unsigned i = head; i < tail; ++i)
            if (!m_fmls[i].dep() && is_forall(m_fmls[i].fml()) && element_sort(to_quantifier(m_fmls[i].fml())))
                rules.push_back(to_quantifier(m_fmls[i].fml()));
        unsigned count = 0;
        var_subst subst(m);
        th_rewriter rewrite(m);
        for (quantifier* q : rules) {
            sort* T = element_sort(q);
            sort* ps = a.mk_array_sort(T, m.mk_bool_sort());
            expr_ref shape(witness(q->get_decl_sort(0), m.mk_var(0, ps)), m);
            if (!shape)
                continue;
            // Constants of sort T and the small closed formulas about each,
            // latest first: the goal is usually asserted last.
            // Constants of the rule, such as its base element, are not goals.
            expr_mark in_rule;
            for (expr* t : subterms::all(expr_ref(q, m)))
                in_rule.mark(t, true);
            ptr_vector<expr> consts;
            obj_map<expr, ptr_vector<expr>> about;
            for (unsigned i = tail; i-- > head; ) {
                expr* f = m_fmls[i].fml();
                if (m_fmls[i].dep() || f == q || has_free_vars(f) || get_num_exprs(f) > max_goal_size ||
                    (is_forall(f) && element_sort(to_quantifier(f))))
                    continue;
                expr_mark seen;
                for (expr* t : subterms::all(expr_ref(f, m)))
                    if (is_uninterp_const(t) && t->get_sort() == T && !seen.is_marked(t) && !in_rule.is_marked(t) &&
                        m_info->about_goal(to_app(t)->get_decl())) {
                        seen.mark(t, true);
                        if (!about.contains(t)) {
                            consts.push_back(t);
                            about.insert(t, ptr_vector<expr>());
                        }
                        about.find(t).push_back(f);
                    }
            }
            for (expr* c : consts) {
                if (count >= max_instances)
                    return;
                // The conjunction of all facts about c: the goal together with
                // its hypotheses.
                ptr_vector<expr> const& fs = about.find(c);
                expr_ref f(::mk_and(m, fs.size(), fs.data()), m);
                expr_ref body = expr_abstract(m, 0, 1, &c, f);
                expr_ref w = subst(shape, predicate(T, body));
                expr_ref instance = subst(q->get_expr(), w);
                rewrite(instance);
                IF_VERBOSE(3, verbose_stream() << "(tptp.goal-induction " << mk_pp(c, m) << " " << mk_pp(f, m) << ")\n");
                m_fmls.add(dependent_expr(m, instance, nullptr, nullptr));
                ++count;
            }
        }
    }
};
// A predicate lambda whose body is quantified, such as the set
// lambda x. exists y. R x y passed to a choice operator in eps (lambda x. ..),
// is only beta-reduced when E-matching instantiates an axiom over it. The
// reduct is then a quantified atom created during search, which the SMT
// core neither Skolemizes nor instantiates. Lambda lifting replaces each
// such lambda by f(ys), for a fresh f over its free variables ys, and adds
// the definition of f as the two implications
//   forall ys xs. f(ys)[xs] => body   and   forall ys xs. body => f(ys)[xs]
// which preprocessing Skolemizes and puts in NNF like any other axiom.
// Arrays are extensional, so f(ys) = lambda xs. body follows and the
// replacement preserves equivalence. Lambdas are lifted only when their body
// has an outer existential (in effect) that uses the lambda's variables:
// universal bodies are handled by the SMT core when assigned true.
class tptp_lambda_lifting_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_lifts = 16;
    static constexpr unsigned max_depth = 512;
    array_util a;
    expr_ref_vector m_defs;
    expr_ref_vector m_pinned;
    expr_ref_vector m_visited;
    func_decl_ref_vector m_lifted;
    obj_map<quantifier, expr*> m_lifts;
    obj_hashtable<func_decl> m_defined;
    // For each enclosing binder, innermost last: whether its variable may be
    // a parameter of a lifted function. Existential variables become Skolem
    // terms and lambda variables are parameters of an enclosing definition.
    // Universal variables are allowed only at first-order sorts: an instance
    // with a set, such as the empty set, simplifies a lambda but not f(ys).
    bool_vector m_parameter;
    std::map<std::tuple<expr*, unsigned, unsigned>, expr*> m_cache;
    unsigned m_scope = 0, m_num_scopes = 0, m_depth = 0;

    // Some quantifier in the body of a lambda with n variables uses one of
    // them. Otherwise the quantified subformulas are fixed truth values
    // that the SMT core handles as ordinary atoms.
    bool uses_lambda_variable(expr* body, unsigned n) {
        std::set<std::pair<expr*, unsigned>> seen;
        svector<std::pair<expr*, unsigned>> todo;
        todo.push_back({ body, 0 });
        while (!todo.empty()) {
            auto [e, d] = todo.back();
            todo.pop_back();
            if (!has_quantifiers(e) || !seen.insert({ e, d }).second)
                continue;
            if (is_quantifier(e)) {
                if (!is_lambda(e)) {
                    expr_free_vars fv(e);
                    for (unsigned i = d; i < d + n && i < fv.size(); ++i)
                        if (fv[i])
                            return true;
                }
                todo.push_back({ to_quantifier(e)->get_expr(), d + to_quantifier(e)->get_num_decls() });
            }
            else if (is_app(e))
                for (expr* arg : *to_app(e))
                    todo.push_back({ arg, d });
        }
        return false;
    }

    // A quantifier of e that is not nested in another quantifier is
    // existential in effect, so asserting e true needs a Skolem witness.
    bool has_outer_existential(expr* e, int pol) {
        if (is_quantifier(e))
            return !is_lambda(e) && (pol == 0 || (is_exists(e) ? pol > 0 : pol < 0));
        if (!is_app(e) || !has_quantifiers(e))
            return false;
        app* t = to_app(e);
        for (unsigned i = 0; i < t->get_num_args(); ++i) {
            int p;
            if (m.is_not(t))
                p = -pol;
            else if (m.is_and(t) || m.is_or(t))
                p = pol;
            else if (m.is_implies(t))
                p = i == 0 ? -pol : pol;
            else if ((m.is_eq(t) && m.is_bool(t->get_arg(0))) || (m.is_ite(t) && i == 0))
                p = 0;
            else if (m.is_ite(t))
                p = pol;
            else
                continue;
            if (has_outer_existential(t->get_arg(i), p))
                return true;
        }
        return false;
    }

    bool binds_array(expr* e) {
        if (!is_lambda(e))
            return false;
        quantifier* q = to_quantifier(e);
        for (unsigned j = 0; j < q->get_num_decls(); ++j)
            if (a.is_array(q->get_decl_sort(j)))
                return true;
        return false;
    }

    bool can_lift(quantifier* lam) {
        if (!m.is_bool(lam->get_expr()) || !has_outer_existential(lam->get_expr(), 1) ||
            !uses_lambda_variable(lam->get_expr(), lam->get_num_decls()))
            return false;
        expr_free_vars fv(lam);
        for (unsigned i = 0; i < fv.size(); ++i)
            if (fv[i] && a.is_array(fv[i]) && (i >= m_parameter.size() || !m_parameter[m_parameter.size() - 1 - i]))
                return false;
        return true;
    }

    expr* lift(quantifier* lam) {
        expr* cached = nullptr;
        if (m_lifts.find(lam, cached))
            return cached;
        if (m_lifts.size() >= max_lifts)
            return lam;
        unsigned n = lam->get_num_decls();
        expr* body = lam->get_expr();
        expr_free_vars fv(lam);
        // Free variables i_1 < .. < i_k of the lambda in its context.
        unsigned_vector idx;
        ptr_vector<sort> dom;
        for (unsigned i = 0; i < fv.size(); ++i)
            if (fv[i]) {
                idx.push_back(i);
                dom.push_back(fv[i]);
            }
        unsigned k = idx.size();
        func_decl* f = m.mk_fresh_func_decl("lift", k, dom.data(), lam->get_sort(), false);
        m_lifted.push_back(f);
        ptr_buffer<expr> args;
        for (unsigned i : idx)
            args.push_back(m.mk_var(i, fv[i]));
        expr_ref result(m.mk_app(f, args.size(), args.data()), m);
        // In the definition, the lambda's variables keep indices 0..n-1
        // and its free variable i_j becomes n + j - 1.
        expr_ref_vector subst(m);
        unsigned size = fv.size() + n;
        for (unsigned j = 0; j < size; ++j)
            subst.push_back(nullptr);
        for (unsigned j = 0; j < n; ++j)
            subst[j] = m.mk_var(j, lam->get_decl_sort(n - 1 - j));
        for (unsigned j = 0; j < k; ++j)
            subst[n + idx[j]] = m.mk_var(n + j, dom[j]);
        for (unsigned j = 0; j < size; ++j)
            if (!subst.get(j))
                subst[j] = m.mk_var(j, m.mk_bool_sort());
        var_subst vs(m, false);
        expr_ref def_body = vs(body, subst);
        ptr_buffer<expr> fargs;
        for (unsigned j = 0; j < k; ++j)
            fargs.push_back(m.mk_var(n + j, dom[j]));
        expr_ref fy(m.mk_app(f, fargs.size(), fargs.data()), m);
        ptr_buffer<expr> sel_args;
        sel_args.push_back(fy);
        for (unsigned j = 0; j < n; ++j)
            sel_args.push_back(m.mk_var(n - 1 - j, lam->get_decl_sort(j)));
        expr_ref app(a.mk_select(sel_args.size(), sel_args.data()), m);
        ptr_buffer<sort> sorts;
        buffer<symbol> names;
        for (unsigned j = k; j-- > 0; ) {
            sorts.push_back(dom[j]);
            names.push_back(symbol(j));
        }
        for (unsigned j = 0; j < n; ++j) {
            sorts.push_back(lam->get_decl_sort(j));
            names.push_back(lam->get_decl_name(j));
        }
        expr* pat = m.mk_pattern(to_app(app));
        m_defs.push_back(m.mk_forall(sorts.size(), sorts.data(), names.data(), m.mk_implies(app, def_body),
                                     0, symbol::null, symbol::null, 1, &pat));
        m_defs.push_back(m.mk_forall(sorts.size(), sorts.data(), names.data(), m.mk_implies(def_body, app)));
        m_pinned.push_back(lam);
        m_pinned.push_back(result);
        m_lifts.insert(lam, result);
        IF_VERBOSE(3, verbose_stream() << "(tptp.lambda-lift " << f->get_name() << " " << mk_pp(lam, m) << ")\n");
        return result;
    }

    // pol is the polarity of e (1, -1, or 0 for both). A top-level definition
    // c = lambda xs. body over sets xs is kept, and so is any lambda equated
    // to c: lifting would hide the lambda from model construction for
    // satisfiable problems and from extensionality between lambdas, as in
    // c != lambda xs. body2. Their bodies are lifted.
    expr* visit(expr* e, int pol, bool liftable) {
        if (!has_quantifiers(e) || m_depth > max_depth)
            return e;
        auto key = std::make_tuple(e, (unsigned)(2 * (pol + 1) + liftable), m_scope);
        auto it = m_cache.find(key);
        if (it != m_cache.end())
            return it->second;
        flet<unsigned> _depth(m_depth, m_depth + 1);
        expr* r = e;
        if (is_app(e)) {
            app* t = to_app(e);
            ptr_buffer<expr> args;
            bool changed = false;
            for (unsigned i = 0; i < t->get_num_args(); ++i) {
                int p = 0;
                if (m.is_not(t))
                    p = -pol;
                else if (m.is_and(t) || m.is_or(t))
                    p = pol;
                else if (m.is_implies(t))
                    p = i == 0 ? -pol : pol;
                else if (m.is_ite(t) && m.is_bool(t))
                    p = i == 0 ? 0 : pol;
                bool keep = m.is_eq(t) && is_lambda(t->get_arg(i)) && is_uninterp_const(t->get_arg(1 - i)) &&
                    m_defined.contains(to_app(t->get_arg(1 - i))->get_decl());
                expr* r_arg = visit(t->get_arg(i), p, !keep);
                changed |= r_arg != t->get_arg(i);
                args.push_back(r_arg);
            }
            if (changed)
                r = m.mk_app(t->get_decl(), args.size(), args.data());
        }
        else if (is_quantifier(e)) {
            quantifier* q = to_quantifier(e);
            bool ex = is_lambda(q) || (is_exists(q) && pol > 0) || (is_forall(q) && pol < 0);
            unsigned n = q->get_num_decls();
            expr* body;
            {
                flet<unsigned> _scope(m_scope, ++m_num_scopes);
                for (unsigned j = 0; j < n; ++j)
                    m_parameter.push_back(ex);
                body = visit(q->get_expr(), is_lambda(q) ? 0 : pol, true);
                m_parameter.shrink(m_parameter.size() - n);
            }
            if (body != q->get_expr())
                r = m.update_quantifier(q, body);
            if (is_lambda(q) && liftable && (m_lifts.contains(to_quantifier(r)) || can_lift(to_quantifier(r))))
                r = lift(to_quantifier(r));
        }
        m_visited.push_back(r);
        m_cache[key] = r;
        return r;
    }

public:
    tptp_lambda_lifting_simplifier(ast_manager& m, dependent_expr_state& s) :
        dependent_expr_simplifier(m, s), a(m), m_defs(m), m_pinned(m), m_visited(m), m_lifted(m) {}

    char const* name() const override { return "tptp-lambda-lifting"; }

    void reduce() override {
        if (proofs_enabled() || m.proofs_enabled())
            return;
        unsigned tail = qtail();
        for (unsigned i = qhead(); i < tail; ++i) {
            expr *f = m_fmls[i].fml(), *lhs, *rhs;
            if (!m.is_eq(f, lhs, rhs))
                continue;
            if (is_lambda(lhs))
                std::swap(lhs, rhs);
            if (is_uninterp_const(lhs) && binds_array(rhs))
                m_defined.insert(to_app(lhs)->get_decl());
        }
        // A lambda lifted in one formula is replaced in all formulas, also in
        // earlier ones and where it is not lifted by itself, so that shared
        // subformulas, such as a definition and the goal, stay identical.
        for (unsigned round = 0; round < 2; ++round) {
            unsigned num_lifts = m_lifts.size();
            for (unsigned i = qhead(); i < tail; ++i) {
                expr* f = m_fmls[i].fml();
                if (m_fmls[i].dep() || has_free_vars(f) || !has_quantifiers(f))
                    continue;
                m_parameter.reset();
                expr_ref r(visit(f, 1, true), m);
                if (r != f)
                    m_fmls.update(i, dependent_expr(m, r, nullptr, nullptr));
            }
            m_cache.clear();
            m_visited.reset();
            if (num_lifts == m_lifts.size())
                break;
        }
        for (expr* d : m_defs)
            m_fmls.add(dependent_expr(m, d, nullptr, nullptr));
        for (func_decl* f : m_lifted)
            m_fmls.model_trail().hide(f);
        m_defs.reset();
        m_lifted.reset();
        // Keeping visited terms alive would shift AST ids, and with them the
        // search, even when nothing is lifted.
        m_cache.clear();
        m_visited.reset();
    }
};
// A shrinking equality can overlap an instance of another equality without
// waiting for the common redex to appear as a ground E-matching term.
class tptp_equational_simplifier : public dependent_expr_simplifier {
    static constexpr unsigned max_equations = 48;
    static constexpr unsigned max_term_size = 24;
    static constexpr unsigned max_decls = 6;
    bool m_bounded_growth;

    struct equation {
        quantifier* q;
        expr* lhs;
        expr* rhs;
    };

    bool get_equation(expr* f, equation& e) {
        if (!is_forall(f))
            return false;
        quantifier* q = to_quantifier(f);
        expr *lhs, *rhs;
        if (q->get_num_decls() > max_decls || has_quantifiers(q->get_expr()) ||
            !m.is_eq(q->get_expr(), lhs, rhs) || m.is_bool(lhs))
            return false;
        unsigned lsize = get_num_exprs(lhs), rsize = get_num_exprs(rhs);
        if (lsize > max_term_size || rsize > max_term_size)
            return false;
        if (lsize < rsize)
            std::swap(lhs, rhs);
        e = {q, lhs, rhs};
        return true;
    }

    vector<equation> m_equations;

    static unsigned tree_size(expr* e) {
        if (!is_app(e))
            return 1;
        unsigned n = 1;
        for (expr* arg : *to_app(e))
            n += tree_size(arg);
        return n;
    }

    static void count_vars(expr* e, unsigned_vector& counts) {
        if (is_var(e)) {
            unsigned idx = to_var(e)->get_idx();
            counts.reserve(idx + 1, 0);
            ++counts[idx];
            return;
        }
        if (is_app(e))
            for (expr* arg : *to_app(e))
                count_vars(arg, counts);
    }

    // big -> small decreases the tree size of every instance.
    static bool is_shrinking(expr* big, expr* small) {
        if (!is_app(big) || has_quantifiers(big) || has_quantifiers(small) ||
            tree_size(big) <= tree_size(small))
            return false;
        unsigned_vector cb, cs;
        count_vars(big, cb);
        count_vars(small, cs);
        for (unsigned i = 0; i < cs.size(); ++i)
            if (cs[i] > (i < cb.size() ? cb[i] : 0))
                return false;
        return true;
    }

    // One-way matching of the pattern's variables; variables of t are rigid.
    static bool match(expr* p, expr* t, expr_ref_vector& b) {
        if (is_var(p)) {
            unsigned idx = to_var(p)->get_idx();
            if (idx >= b.size() || p->get_sort() != t->get_sort())
                return false;
            if (b.get(idx))
                return b.get(idx) == t;
            b[idx] = t;
            return true;
        }
        if (!is_app(p) || !is_app(t) || to_app(p)->get_decl() != to_app(t)->get_decl() ||
            to_app(p)->get_num_args() != to_app(t)->get_num_args())
            return false;
        for (unsigned i = 0; i < to_app(p)->get_num_args(); ++i)
            if (!match(to_app(p)->get_arg(i), to_app(t)->get_arg(i), b))
                return false;
        return true;
    }

    // Rewrites t to a normal form of the shrinking equations.
    void demodulate(expr_ref& t) {
        for (unsigned step = 0; step < 32; ++step) {
            bool changed = false;
            expr_ref cur(t);
            for (expr* u : subterms::all(cur)) {
                if (!is_app(u) || !to_app(u)->get_num_args())
                    continue;
                for (equation const& e : m_equations) {
                    if (!is_shrinking(e.lhs, e.rhs))
                        continue;
                    expr_ref_vector b(m);
                    b.resize(e.q->get_num_decls());
                    if (!match(e.lhs, u, b))
                        continue;
                    var_subst subst(m, false);
                    expr_ref reduct = subst(e.rhs, b.size(), b.data());
                    expr_safe_replace replace(m);
                    replace.insert(u, reduct);
                    expr_ref r(t);
                    replace(r);
                    t = r;
                    changed = true;
                    break;
                }
                if (changed)
                    break;
            }
            if (!changed)
                return;
        }
    }

    expr_ref overlap(equation const& from, equation const& into, expr* side, expr* other,
                     app* subterm, unifier& unify, substitution& subst) {
        expr_ref result(m);
        subst.reset();
        if (!unify(from.lhs, subterm, subst))
            return result;

        // The two premises have independent binders, even on a self-overlap.
        unsigned deltas[] = {0, from.q->get_num_decls()};
        expr_ref lhs(m), rhs(m), redex(m), reduct(m);
        subst.apply(2, deltas, expr_offset(side, 1), lhs);
        subst.apply(2, deltas, expr_offset(other, 1), rhs);
        subst.apply(2, deltas, expr_offset(from.lhs, 0), redex);
        subst.apply(2, deltas, expr_offset(from.rhs, 0), reduct);

        expr_safe_replace replace(m);
        replace.insert(redex, reduct);
        replace(lhs);
        // Demodulate by the shrinking equations, so that e.g. e * x = j(y) * (y * x)
        // becomes x = j(y) * (y * x) instead of piling up instances of e * x.
        demodulate(lhs);
        demodulate(rhs);
        if (lhs == rhs || get_num_exprs(lhs) > max_term_size || get_num_exprs(rhs) > max_term_size)
            return result;
        // A consequence larger than both premises only nests them (e.g. distributivity
        // under another product); such chains crowd out E-matching. Shrinking rules whose
        // larger side stays within the premises' sides, such as j(j(x)) * y = x * y, are
        // simplifications and are kept.
        if (m_bounded_growth &&
            get_num_exprs(lhs) + get_num_exprs(rhs) >
            std::max(get_num_exprs(from.lhs) + get_num_exprs(from.rhs),
                     get_num_exprs(into.lhs) + get_num_exprs(into.rhs))) {
            expr* big = get_num_exprs(lhs) >= get_num_exprs(rhs) ? lhs.get() : rhs.get();
            expr* small = big == lhs.get() ? rhs.get() : lhs.get();
            if (!is_shrinking(big, small) ||
                get_num_exprs(big) > std::max(get_num_exprs(from.lhs), get_num_exprs(into.lhs)))
                return result;
        }

        ptr_buffer<sort> sorts;
        for (auto* q : {into.q, from.q})
            for (unsigned i = 0; i < q->get_num_decls(); ++i)
                sorts.push_back(q->get_decl_sort(i));
        svector<symbol> names(sorts.size(), symbol("x"));
        expr_ref body(m.mk_eq(lhs, rhs), m);
        quantifier_ref q(m.mk_forall(sorts.size(), sorts.data(), names.data(), body), m);
        return elim_unused_vars(m, q, params_ref());
    }

public:
    tptp_equational_simplifier(ast_manager& m, dependent_expr_state& s, bool bounded_growth) :
        dependent_expr_simplifier(m, s), m_bounded_growth(bounded_growth) {}

    char const* name() const override { return "tptp-equational"; }

    void reduce() override {
        if (proofs_enabled() || qtail() - qhead() > 12)
            return;
        vector<equation>& equations = m_equations;
        equations.reset();
        expr_mark seen;
        array_util arrays(m);
        bool has_higher_order_application = false;
        for (unsigned i : indices()) {
            equation e;
            if (!get_equation(m_fmls[i].fml(), e))
                continue;
            if (m_fmls[i].dep())
                return;
            equations.push_back(e);
            seen.mark(e.q, true);
            has_higher_order_application |= arrays.is_select(e.lhs);
        }
        if (!has_higher_order_application || equations.size() < 2)
            return;

        unifier unify(m);
        substitution subst(m);
        subst.reserve(2, max_decls);
        unsigned first_new = 0;
        for (unsigned round = 0; round < 4; ++round) {
            unsigned end = equations.size();
            for (unsigned i = 0; i < end; ++i) {
                equation from = equations[i];
                if (!is_app(from.lhs) || get_num_exprs(from.lhs) <= get_num_exprs(from.rhs))
                    continue;
                func_decl* head = to_app(from.lhs)->get_decl();
                for (unsigned j = i < first_new ? first_new : 0; j < end; ++j) {
                    if (!m.inc() || equations.size() >= max_equations)
                        return;
                    equation into = equations[j];
                    for (auto [side, other] : {std::pair{into.lhs, into.rhs}, std::pair{into.rhs, into.lhs}}) {
                        ptr_vector<expr> todo;
                        expr_mark visited;
                        todo.push_back(side);
                        while (!todo.empty()) {
                            expr* t = todo.back();
                            todo.pop_back();
                            if (!is_app(t) || visited.is_marked(t))
                                continue;
                            visited.mark(t, true);
                            app* a = to_app(t);
                            for (expr* arg : *a)
                                todo.push_back(arg);
                            if (a->get_decl() != head)
                                continue;
                            expr_ref f = overlap(from, into, side, other, a, unify, subst);
                            if (!f || seen.is_marked(f))
                                continue;
                            equation derived;
                            if (!get_equation(f, derived))
                                continue;
                            SASSERT(is_well_sorted(m, f));
                            IF_VERBOSE(4, verbose_stream() << "(tptp.overlap " << mk_pp(f, m) << ")\n");
                            m_fmls.add(dependent_expr(m, f, nullptr, nullptr));
                            seen.mark(f, true);
                            equations.push_back(derived);
                            if (equations.size() >= max_equations)
                                return;
                        }
                    }
                }
            }
            if (end == equations.size())
                return;
            first_new = end;
        }
    }
};
}

static unsigned read_tptp_stream(std::istream& in, char const* current_file) {
    register_on_timeout_proc(on_timeout);
    try {
        cmd_context ctx;
        if (g_display_model)
            ctx.set_produce_models(true);

        tptp_parser p(ctx);
        p.parse_input(in, current_file ? current_file : ".");
        p.assert_distinct_objects();


        // Simplify and unfold lambda definitions before adding optional
        // higher-order instantiation and equational consequences.
        // Must be installed before set_solver_factory(), which eagerly builds the solver.
        if (tptp().unfold_lambda_macros() || tptp().leibniz_instantiation() ||
            tptp().equational_overlaps() || tptp().lambda_witnesses() ||
            tptp().function_witnesses() || tptp().leibniz_variables()) {
            bool do_lambda = tptp().unfold_lambda_macros();
            bool do_leibniz = tptp().leibniz_instantiation();
            bool do_equational = tptp().equational_overlaps();
            bool do_witness = tptp().lambda_witnesses();
            bool do_function_witness = tptp().function_witnesses();
            bool do_leibniz_variables = tptp().leibniz_variables();
            bool choice = tptp().choice();
            bool bounded_overlaps = tptp().bounded_overlaps();
            bool do_uncurry = tptp().uncurry();
            bool do_narrowing = tptp().narrowing();
            bool do_injectivity = tptp().injectivity();
            bool do_unification = tptp().unification_witnesses();
            bool do_lift = tptp().lift_lambdas();
            bool do_goal_induction = tptp().goal_induction();
            bool do_diagonal = tptp().diagonal_witnesses();
            bool do_extremal = tptp().extremal_instances();
            bool do_singleton = tptp().singleton_sorts();
            bool do_lambda_instances = tptp().lambda_instances();
            simplifier_factory factory = [do_lambda, do_leibniz, do_equational, do_witness, do_function_witness, do_leibniz_variables, choice, bounded_overlaps, do_uncurry, do_narrowing, do_injectivity, do_unification, do_lift, do_goal_induction, do_diagonal, do_extremal, do_singleton, do_lambda_instances, goal_info = p.goal_info()](ast_manager& m, params_ref const& p, dependent_expr_state& st) {
                scoped_ptr<then_simplifier> t = alloc(then_simplifier, m, p, st);
                t->add_simplifier(alloc(rewriter_simplifier, m, p, st));
                if (do_singleton)
                    t->add_simplifier(alloc(tptp_singleton_sort_simplifier, m, st));
                if (do_lambda_instances)
                    t->add_simplifier(alloc(tptp_lambda_instance_simplifier, m, st, goal_info));
                t->add_simplifier(alloc(tptp_nested_universal_simplifier, m, st));
                t->add_simplifier(alloc(tptp_definition_witness_simplifier, m, st));
                t->add_simplifier(alloc(tptp_primitive_witness_simplifier, m, st));
                if (do_injectivity)
                    t->add_simplifier(alloc(tptp_injectivity_simplifier, m, st));
                t->add_simplifier(alloc(tptp_projection_simplifier, m, st));
                if (do_lambda) {
                    t->add_simplifier(alloc(lambda_simplifier, m, p, st));
                    t->add_simplifier(alloc(rewriter_simplifier, m, p, st));
                }
                if (do_leibniz) {
                    t->add_simplifier(alloc(leibniz_simplifier, m, p, st));
                    t->add_simplifier(alloc(rewriter_simplifier, m, p, st));
                }
                if (do_witness)
                    t->add_simplifier(alloc(tptp_lambda_witness_simplifier, m, st, choice));
                if (do_function_witness)
                    t->add_simplifier(alloc(tptp_function_witness_simplifier, m, st, choice));
                if (do_leibniz_variables)
                    t->add_simplifier(alloc(tptp_leibniz_variable_simplifier, m, st));
                if (do_equational)
                    t->add_simplifier(alloc(tptp_equational_simplifier, m, st, bounded_overlaps));
                if (do_narrowing)
                    t->add_simplifier(alloc(tptp_narrowing_simplifier, m, st));
                if (do_unification)
                    t->add_simplifier(alloc(tptp_unification_witness_simplifier, m, st));
                t->add_simplifier(alloc(tptp_polarity_equivalence_simplifier, m, st));
                t->add_simplifier(alloc(tptp_chain_trigger_simplifier, m, st));
                t->add_simplifier(alloc(tptp_horn_saturation_simplifier, m, st));
                if (do_uncurry)
                    t->add_simplifier(alloc(tptp_uncurry_simplifier, m, st));
                t->add_simplifier(alloc(tptp_untriggered_instance_simplifier, m, st));
                if (do_diagonal)
                    t->add_simplifier(alloc(tptp_diagonal_simplifier, m, st));
                if (do_extremal || do_goal_induction)
                    t->add_simplifier(alloc(tptp_extremal_instance_simplifier, m, st, goal_info, do_extremal, do_goal_induction));
                if (do_goal_induction)
                    t->add_simplifier(alloc(tptp_goal_induction_simplifier, m, st, goal_info));
                if (do_lift)
                    t->add_simplifier(alloc(tptp_lambda_lifting_simplifier, m, st));
                return t.detach();
            };
            ctx.set_simplifier_factory(factory);
        }

        ctx.set_solver_factory(mk_smt_strategic_solver_factory());
        params_ref solver_params;
        solver_params.set_bool("avoid_skolems", false);
        solver_params.set_uint("max_multi_patterns", 1);
        solver_params.set_bool("curried_patterns", tptp().curried_patterns());
        solver_params.set_bool("hypothesis_patterns", true);
        ctx.get_solver()->updt_params(solver_params);

        // Optional: dump the parsed goal as an SMT-LIB2 benchmark (parameter tptp.dump_smt2
        // gives the output file path). Used to produce SMTLIB versions of TPTP instances.
        // The simplifier_solver only flushes its pending preprocessing pipeline (running the
        // configured simplifiers) lazily, when push()/check_sat_core() is invoked. We trigger
        // that flush explicitly with a push()/pop() pair (leaving solver state unchanged) before
        // dumping and before calling check_sat, so the dump captures fully preprocessed formulas,
        // and so it still happens even if check_sat times out (on_timeout calls _Exit(0)).
        std::string dump_path = tptp().dump_smt2().str();
        if (!dump_path.empty()) {
            ctx.get_solver()->push();
            ctx.get_solver()->pop(1);
            std::ofstream dout(dump_path);
            if (dout) {
                dout << "; Auto-generated from TPTP input: " << (current_file ? current_file : "?") << "\n";
                dout << "(set-logic ALL)\n";
                dout << "(set-param :pi.avoid_skolems false)\n";
                dout << "(set-param :pi.max_multi_patterns 1)\n";
                dout << "(set-param :pi.hypothesis_patterns true)\n";
                if (tptp().curried_patterns())
                    dout << "(set-param :pi.curried_patterns true)\n";
                ctx.get_solver()->display(dout);
                dout << "(check-sat)\n";
            }
        }

        // The leibniz_simplifier's added instantiation formulas may need a
        // further simplification pass (e.g. th_rewriter folding a newly-
        // exposed subterm). The pipeline's reduce() only processes each
        // simplifier once per flush over the formulas present at that time,
        // so force one more flush here (a push()/pop() pair, a no-op on
        // solver state) to let the whole pipeline run again over any newly
        // added formulas before starting search. Guard with try/catch: a
        // semantic error surfacing from a simplifier pass here (e.g. an
        // ill-sorted term synthesized by one of these experimental passes)
        // must not abort the whole run; check_sat below is already prepared
        // to catch such errors and report GaveUp, so let it do so instead
        // by skipping this extra flush attempt on failure.
        if (tptp().leibniz_instantiation()) {
            try {
                ctx.get_solver()->push();
                ctx.get_solver()->pop(1);
            } catch (z3_exception const&) {
            }
        }

        // Suppress default check-sat output; TPTP frontend reports SZS status explicitly.
        std::ostringstream sink;
        scoped_regular_stream scoped_stream(ctx, sink);
        TRACE(parser, ctx.get_solver()->display(tout));
        ctx.check_sat(0, nullptr);
        // A value-indexed type family ("T > $tType") is a dependent type that our
        // encoding approximates unsoundly: a single universe element stands in for
        // a whole type, so constraints on one instance of the family can be
        // conflated with constraints on another. This conflation can fabricate a
        // false contradiction just as easily as a false model, so both an unsat
        // and a sat verdict are uncertified when a dependent type family is
        // declared.
        //
        // A value-level quantifier over $tType ("![A: $tType] : ..." or
        // "!>[A: $tType] : ...") is instantiated only lazily, on demand, for types
        // encountered during search (theory_polymorphism) rather than truly
        // universally -- this is incomplete over the space of all types. Unlike
        // the dependent-type-family case, this does not conflate distinct types
        // with one another, so it can only make a *sat* verdict unsound: a model
        // built from a subset of type instances may not satisfy instances that
        // were never generated. An *unsat* verdict remains sound: it was derived
        // using only actually-instantiated axioms, and using fewer instances can
        // never manufacture a false contradiction. So this case only downgrades
        // sat verdicts.
        bool downgrade = p.has_dependent_type()
            ? (ctx.cs_state() == cmd_context::css_unsat || ctx.cs_state() == cmd_context::css_sat)
            : (p.has_type_quantifier() && ctx.cs_state() == cmd_context::css_sat);
        if (downgrade) {
            std::cout << "% SZS status GaveUp\n";
            if (p.has_dependent_type())
                std::cout << "% SZS reason problem declares a dependent type family "
                             "(T > $tType); verdict is not certified\n";
            else
                std::cout << "% SZS reason problem quantifies over $tType "
                             "(![A: $tType] : ... or !>[A: $tType] : ...); "
                             "verdict relies on incomplete on-demand type "
                             "instantiation and is not certified\n";
        }
        else
        switch (ctx.cs_state()) {
        case cmd_context::css_unsat:
            if (p.has_conjecture()) report_szs_status("Theorem", p.expected_status());
            else report_szs_status("Unsatisfiable", p.expected_status());
            break;
        case cmd_context::css_sat:
            // A "sat" verdict is only sound if the whole problem was encoded. If any
            // axiom/definition was dropped during parsing (e.g. an unsupported
            // higher-order construct), the model may be spurious — the dropped
            // constraints could rule it out. Report GaveUp instead of a misleading
            // CounterSatisfiable/Satisfiable (which would otherwise be flagged BUG
            // against an annotated Theorem/Unsatisfiable status).
            if (p.dropped_formulas() > 0) {
                std::cout << "% SZS status GaveUp\n";
                std::cout << "% SZS reason " << p.dropped_formulas()
                          << " formula(s) dropped during encoding; model is not certified\n";
                break;
            }
            if (p.has_conjecture()) report_szs_status("CounterSatisfiable", p.expected_status());
            else report_szs_status("Satisfiable", p.expected_status());
            if (g_display_model) {
                model_ref mdl;
                if (ctx.is_model_available(mdl)) {
                    ctx.set_regular_stream("stdout");
                    ctx.display_model(mdl);
                }
            }
            break;
        case cmd_context::css_unknown:
            std::cout << "% SZS status GaveUp\n";
            {
                std::string reason = ctx.reason_unknown();
                if (!reason.empty()) std::cout << "% SZS reason " << reason << "\n";
            }
            break;
        default:
            break;
        }

        if (g_display_statistics) {
            ctx.set_regular_stream("stdout");
            ctx.display_statistics();
        }
        return 0;
    }
    catch (parse_error const& ex) {
        std::cerr << "TPTP parse error: " << ex.what() << "\n";
        return ERR_PARSER;
    }
    catch (z3_error const& ex) {
        if (ex.error_code() == ERR_TIMEOUT) {
            std::cout << "% SZS status Timeout\n";
            return 0;
        }
        std::cerr << "TPTP frontend error: " << ex.what() << "\n";
        return ERR_INTERNAL_FATAL;
    }
    catch (z3_exception const& ex) {
        std::cerr << "TPTP frontend error: " << ex.what() << "\n";
        return ERR_INTERNAL_FATAL;
    }
}

unsigned read_tptp(char const* file_name) {
    if (!file_name)
        return read_tptp_stream(std::cin, ".");
    std::ifstream in(file_name);
    if (in.fail()) {
        std::cerr << "TPTP parse error: failed to open file '" << file_name << "'\n";
        return ERR_PARSER;
    }
    return read_tptp_stream(in, file_name);
}

unsigned read_tptp_string(char const* input) {
    std::istringstream in(input ? input : "");
    return read_tptp_stream(in, "<string>");
}
