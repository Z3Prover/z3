#include "native.h"

#include <algorithm>
#include <cctype>
#include <string_view>
#include <unordered_map>
#include <utility>

namespace checker {
static thread_local NativeSession* active = nullptr;

NativeSession::NativeSession(z3::context& context) : previous(active), context(context) {
    active = this;
}

NativeSession::~NativeSession() {
    for (auto ast : retained)
        Z3_dec_ref(context, ast);
    active = previous;
}

Z3_ast NativeSession::keep(Z3_ast ast) {
    context.check_error();
    if (!ast)
        throw NativeError("Missing native AST");
    if (retained.insert(ast).second)
        Z3_inc_ref(context, ast);
    return ast;
}

static z3::context& context() {
    if (!active)
        throw NativeError("Native operation outside a proof-checking session");
    return active->context;
}

static Z3_ast keep(Z3_ast ast) { return active->keep(ast); }
static Z3_sort keep_sort(Z3_sort sort) {
    keep(Z3_sort_to_ast(context(), sort));
    return sort;
}

std::string text(cherry_string value) {
    return {cherry_str_data(value), cherry_str_size(value)};
}

std::string integer(cherry_int value) {
    auto rendered = cherry_string_of_int(value);
    auto result = text(rendered);
    cherry_dec(rendered);
    return result;
}

[[noreturn]] void fail(cherry_string message) {
    throw NativeError(text(message));
}

static cherry_string string(std::string const& value) {
    return cherry_str_of_bytes(value.data(), value.size());
}

static cherry_int number(uint64_t value) { return cherry_int_of_u64(value); }

template<class T>
static T checked(T value) {
    context().check_error();
    return value;
}

static std::string symbol(Z3_symbol value) {
    auto& c = context();
    return Z3_get_symbol_kind(c, value) == Z3_INT_SYMBOL ?
        std::to_string(Z3_get_symbol_int(c, value)) : Z3_get_symbol_string(c, value);
}

static std::string unique(char const* prefix, unsigned id, std::string const& name) {
    return std::string(prefix) + "!" + std::to_string(id) + ":" + name;
}

static Rational rational(std::string value) {
    auto slash = value.find('/');
    std::string numerator = value.substr(0, slash);
    std::string denominator = slash == std::string::npos ? "1" : value.substr(slash + 1);
    auto dot = numerator.find('.');
    if (dot != std::string::npos && slash == std::string::npos) {
        denominator.append(numerator.size() - dot - 1, '0');
        numerator.erase(dot, 1);
    }
    auto decimal = [](std::string const& s) {
        size_t first = !s.empty() && s[0] == '-' ? 1 : 0;
        return first < s.size() && std::all_of(s.begin() + first, s.end(),
            [](unsigned char c) { return c >= '0' && c <= '9'; });
    };
    if (!decimal(numerator) || !decimal(denominator) ||
        denominator[0] == '-' || denominator.find_first_not_of('0') == std::string::npos)
        throw NativeError("Invalid native rational: " + value);
    return {cherry_int_of_decimal(numerator.c_str()), cherry_int_of_decimal(denominator.c_str())};
}

static std::vector<Z3_ast> arguments(Z3_ast ast) {
    auto& c = context();
    if (!Z3_is_app(c, ast))
        throw NativeError("Native object is not an application");
    auto app = Z3_to_app(c, ast);
    std::vector<Z3_ast> result;
    for (unsigned i = 0, n = Z3_get_app_num_args(c, app); i < n; ++i)
        result.push_back(keep(Z3_get_app_arg(c, app, i)));
    return result;
}

static std::vector<Z3_sort> bound_sorts(Z3_ast ast) {
    auto& c = context();
    std::vector<Z3_sort> result;
    for (unsigned i = 0, n = Z3_get_quantifier_num_bound(c, ast); i < n; ++i)
        result.push_back(keep_sort(Z3_get_quantifier_bound_sort(c, ast, i)));
    return result;
}

static Z3_decl_kind kind(Z3_ast ast) {
    auto& c = context();
    if (!Z3_is_app(c, ast))
        throw NativeError("Native object is not an application");
    return Z3_get_decl_kind(c, Z3_get_app_decl(c, Z3_to_app(c, ast)));
}

static Z3_Native_Api_operator operator_of(Z3_decl_kind kind) {
    switch (kind) {
#define OP(native, logical) case Z3_OP_##native: return Z3_NATIVE_API_##logical
    OP(NOT, NOT); OP(AND, AND); OP(OR, OR); OP(IMPLIES, IMPLIES); OP(EQ, EQ);
    OP(OEQ, OEQ); OP(TRUE, TRUE); OP(FALSE, FALSE); OP(ITE, ITE); OP(XOR, XOR);
    OP(DISTINCT, DISTINCT); OP(SELECT, SELECT); OP(STORE, STORE); OP(ARRAY_EXT, ARRAYEXT);
    OP(BAND, BVAND); OP(BOR, BVOR); OP(BXOR, BVXOR); OP(BNOT, BVNOT);
    OP(BADD, BVADD); OP(BMUL, BVMUL); OP(BSUB, BVSUB); OP(BNEG, BVNEG);
    OP(BUDIV, BVUDIV); OP(BUREM, BVUREM); OP(EXTRACT, BVEXTRACT);
    OP(CONCAT, BVCONCAT); OP(MKBV, BVMKBV); OP(ULT, BVULT); OP(ULEQ, BVULE);
    OP(ZERO_EXT, BVZEROEXTEND);
    OP(BIT0, BVBIT0); OP(BIT1, BVBIT1); OP(BCOMP, BVCOMP);
    OP(BREDOR, BVREDOR); OP(BREDAND, BVREDAND); OP(CARRY, BVCARRY); OP(XOR3, BVXOR3);
    OP(UGEQ, BVUGE); OP(CONST_ARRAY, CONSTARRAY); OP(DT_CONSTRUCTOR, DATATYPECONSTRUCTOR);
    OP(DT_RECOGNISER, DATATYPERECOGNIZER); OP(DT_IS, DATATYPERECOGNIZER);
    OP(DT_ACCESSOR, DATATYPEACCESSOR); OP(SEQ_CONCAT, CONCAT); OP(ADD, ADD); OP(MUL, MUL);
    OP(SUB, SUB); OP(UMINUS, SUB); OP(DIV, DIV); OP(IDIV, IDIV); OP(MOD, MOD);
    OP(LE, LE); OP(LT, LT); OP(GE, GE); OP(GT, GT); OP(TO_REAL, TOREAL);
    OP(TO_INT, TOINT); OP(IS_INT, ISINT);
    OP(ABS, ABS);
    OP(ANUM, RATIONAL); OP(BNUM, BVNUMERAL);
    OP(FF_NUM, FFNUM); OP(FF_ADD, FFADD); OP(FF_MUL, FFMUL); OP(FF_NEG, FFNEG);
    OP(FF_BITSUM, FFBITSUM);
#undef OP
    default: return Z3_NATIVE_API_OPAQUE;
    }
}

static std::vector<cherry_int> datatype_parameters(Z3_func_decl decl, Z3_Native_Api_operator op) {
    auto& c = context();
    auto id = [&](Z3_func_decl d) { return number(Z3_get_func_decl_id(c, d)); };
    auto sort_id = [&](Z3_sort s) { return number(Z3_get_sort_id(c, s)); };
    if (op == Z3_NATIVE_API_DATATYPECONSTRUCTOR)
        return {sort_id(Z3_get_range(c, decl)), id(decl), number(Z3_get_domain_size(c, decl))};
    if (op == Z3_NATIVE_API_DATATYPERECOGNIZER) {
        if (Z3_get_decl_num_parameters(c, decl) != 1 ||
            Z3_get_decl_parameter_kind(c, decl, 0) != Z3_PARAMETER_FUNC_DECL)
            throw NativeError("Malformed native datatype recognizer");
        auto constructor = Z3_get_decl_func_decl_parameter(c, decl, 0);
        return {sort_id(Z3_get_range(c, constructor)), id(constructor)};
    }
    auto owner = Z3_get_domain(c, decl, 0);
    for (unsigned i = 0, n = Z3_get_datatype_sort_num_constructors(c, owner); i < n; ++i) {
        auto constructor = Z3_get_datatype_sort_constructor(c, owner, i);
        for (unsigned j = 0, arity = Z3_get_domain_size(c, constructor); j < arity; ++j)
            if (Z3_is_eq_func_decl(c, decl, Z3_get_datatype_sort_constructor_accessor(c, owner, i, j)))
                return {sort_id(owner), id(constructor), number(j)};
    }
    throw NativeError("Native datatype accessor has no owning constructor");
}

// The decimal modulus of a finite-field sort, as reported by the native API.
static cherry_int field_modulus(Z3_sort sort) {
    std::string text = checked(Z3_get_finite_field_sort_size(context(), sort));
    if (text.empty() || text.find_first_not_of("0123456789") != std::string::npos)
        throw NativeError("Invalid native finite-field modulus: " + text);
    return cherry_int_of_decimal(text.c_str());
}

static std::vector<cherry_int> parameters(Z3_func_decl decl, Z3_sort range, Z3_Native_Api_operator op) {
    auto& c = context();
    auto width = [&](Z3_sort s) { return number(Z3_get_bv_sort_size(c, s)); };
    switch (op) {
    case Z3_NATIVE_API_BVAND: case Z3_NATIVE_API_BVOR: case Z3_NATIVE_API_BVXOR: case Z3_NATIVE_API_BVNOT:
    case Z3_NATIVE_API_BVADD: case Z3_NATIVE_API_BVMUL: case Z3_NATIVE_API_BVSUB: case Z3_NATIVE_API_BVNEG:
    case Z3_NATIVE_API_BVUDIV: case Z3_NATIVE_API_BVUREM: case Z3_NATIVE_API_BVNUMERAL: case Z3_NATIVE_API_BVMKBV:
    case Z3_NATIVE_API_BVBIT0: case Z3_NATIVE_API_BVBIT1:
        return {width(range)};
    case Z3_NATIVE_API_BVCOMP: case Z3_NATIVE_API_BVREDOR: case Z3_NATIVE_API_BVREDAND:
        if (Z3_get_domain_size(c, decl) != (op == Z3_NATIVE_API_BVCOMP ? 2u : 1u))
            throw NativeError("Malformed native bit-vector comparison/reduction");
        return {width(Z3_get_domain(c, decl, 0))};
    case Z3_NATIVE_API_BVULT: case Z3_NATIVE_API_BVULE: case Z3_NATIVE_API_BVUGE:
        if (Z3_get_domain_size(c, decl) != 2)
            throw NativeError("Malformed native unsigned comparison");
        return {width(Z3_get_domain(c, decl, 0))};
    case Z3_NATIVE_API_BVEXTRACT:
        if (Z3_get_decl_num_parameters(c, decl) != 2 || Z3_get_domain_size(c, decl) != 1 ||
            Z3_get_decl_parameter_kind(c, decl, 0) != Z3_PARAMETER_INT ||
            Z3_get_decl_parameter_kind(c, decl, 1) != Z3_PARAMETER_INT)
            throw NativeError("Malformed native bit-vector extraction");
        return {width(Z3_get_domain(c, decl, 0)),
            cherry_int_of_i64(Z3_get_decl_int_parameter(c, decl, 0)),
            cherry_int_of_i64(Z3_get_decl_int_parameter(c, decl, 1))};
    case Z3_NATIVE_API_BVZEROEXTEND:
        if (Z3_get_decl_num_parameters(c, decl) != 1 || Z3_get_domain_size(c, decl) != 1 ||
            Z3_get_decl_parameter_kind(c, decl, 0) != Z3_PARAMETER_INT)
            throw NativeError("Malformed native bit-vector zero extension");
        return {width(Z3_get_domain(c, decl, 0)),
            cherry_int_of_i64(Z3_get_decl_int_parameter(c, decl, 0))};
    case Z3_NATIVE_API_BVCONCAT: {
        std::vector<cherry_int> result;
        for (unsigned i = 0, n = Z3_get_domain_size(c, decl); i < n; ++i)
            result.push_back(width(Z3_get_domain(c, decl, i)));
        return result;
    }
    case Z3_NATIVE_API_DATATYPECONSTRUCTOR: case Z3_NATIVE_API_DATATYPERECOGNIZER:
    case Z3_NATIVE_API_DATATYPEACCESSOR:
        return datatype_parameters(decl, op);
    case Z3_NATIVE_API_FFNUM: case Z3_NATIVE_API_FFADD: case Z3_NATIVE_API_FFMUL: case Z3_NATIVE_API_FFNEG:
    case Z3_NATIVE_API_FFBITSUM:
        return {field_modulus(range)};
    default: return {};
    }
}

static Z3_Native_Api_sort_view view_sort(Z3_sort sort) {
    auto& c = context();
    Z3_Native_Api_sort_view result{};
    result.tag = Z3_NATIVE_API_BASE;
    auto name = symbol(Z3_get_sort_name(c, sort));
    Z3_Ast_Syntax_sort_symbol key{};
    std::vector<Z3_sort> arguments;
    switch (Z3_get_sort_kind(c, sort)) {
    case Z3_BOOL_SORT: key.tag = Z3_AST_SYNTAX_BOOLSYMBOL; break;
    case Z3_INT_SORT: key.tag = Z3_AST_SYNTAX_INTSYMBOL; break;
    case Z3_REAL_SORT: key.tag = Z3_AST_SYNTAX_REALSYMBOL; break;
    case Z3_CHAR_SORT: {
        Z3_string encoding = nullptr;
        if (Z3_global_param_get("encoding", &encoding) &&
            (std::string_view(encoding) == "bmp" || std::string_view(encoding) == "ascii")) {
            result.val.Base = string(unique("sort", Z3_get_sort_id(c, sort), name));
            return result;
        }
        key.tag = Z3_AST_SYNTAX_CHARSYMBOL;
        break;
    }
    case Z3_BV_SORT:
        key.tag = Z3_AST_SYNTAX_BVSYMBOL;
        key.val.BvSymbol = number(Z3_get_bv_sort_size(c, sort));
        break;
    case Z3_FINITE_FIELD_SORT:
        key.tag = Z3_AST_SYNTAX_FINITEFIELDSYMBOL;
        key.val.FiniteFieldSymbol = cherry_int_of_decimal(checked(Z3_get_finite_field_sort_size(c, sort)));
        break;
    case Z3_SEQ_SORT:
        key.tag = Z3_AST_SYNTAX_SEQSYMBOL;
        arguments.push_back(keep_sort(Z3_get_seq_sort_basis(c, sort)));
        break;
    case Z3_RE_SORT:
        key.tag = Z3_AST_SYNTAX_RESYMBOL;
        arguments.push_back(keep_sort(Z3_get_re_sort_basis(c, sort)));
        break;
    case Z3_DATATYPE_SORT:
        key.tag = Z3_AST_SYNTAX_DATATYPESYMBOL;
        key.val.DatatypeSymbol = number(Z3_get_sort_id(c, sort));
        break;
    case Z3_FLOATING_POINT_SORT:
        key.tag = Z3_AST_SYNTAX_FLOATSYMBOL;
        key.val.FloatSymbol = {number(Z3_fpa_get_ebits(c, sort)), number(Z3_fpa_get_sbits(c, sort))};
        break;
    case Z3_ROUNDING_MODE_SORT: key.tag = Z3_AST_SYNTAX_ROUNDINGMODESYMBOL; break;
    case Z3_ARRAY_SORT: {
        std::vector<Z3_sort> domains;
        for (unsigned i = 0, n = Z3_get_array_arity(c, sort); i < n; ++i)
            domains.push_back(keep_sort(Z3_get_array_sort_domain_n(c, sort, i)));
        result.tag = Z3_NATIVE_API_ARRAY;
        result.val.Array = {list<Prims_list__native_sort_Cons_s>(domains),
            keep_sort(Z3_get_array_sort_range(c, sort))};
        return result;
    }
    default:
        if (Z3_is_finite_set_sort(c, sort)) {
            key.tag = Z3_AST_SYNTAX_FINITESETSYMBOL;
            arguments.push_back(keep_sort(Z3_get_finite_set_sort_basis(c, sort)));
            break;
        }
        result.val.Base = string(unique("sort", Z3_get_sort_id(c, sort), name));
        return result;
    }
    result.tag = Z3_NATIVE_API_APPLIED;
    result.val.Applied = {key, list<Prims_list__native_sort_Cons_s>(arguments)};
    return result;
}

class LogicalSorts {
    std::unordered_map<unsigned, Z3_Ast_Syntax_sort> cache;
public:
    ~LogicalSorts() {
        for (auto const& entry : cache)
            checker_drop_sort(entry.second);
    }
    Z3_Ast_Syntax_sort convert(Z3_sort sort) {
        auto id = Z3_get_sort_id(context(), sort);
        auto found = cache.find(id);
        if (found != cache.end()) {
            cherry_inc(found->second);
            return found->second;
        }
        auto view = view_sort(sort);
        Z3_Ast_Syntax_sort result;
        if (view.tag == Z3_NATIVE_API_BASE) {
            auto* cell = reinterpret_cast<Z3_Ast_Syntax_sort_BaseSort_s*>(
                cherry_alloc(sizeof(Z3_Ast_Syntax_sort_BaseSort_s), Z3_AST_SYNTAX_BASESORT));
            cell->name = view.val.Base;
            result = &cell->hdr;
        }
        else if (view.tag == Z3_NATIVE_API_APPLIED) {
            std::vector<Z3_Ast_Syntax_sort> arguments;
            each<Prims_list__native_sort_Cons_s>(view.val.Applied.arguments,
                [&](Z3_sort s) { arguments.push_back(convert(s)); });
            auto* cell = reinterpret_cast<Z3_Ast_Syntax_sort_SortApp_s*>(
                cherry_alloc(sizeof(Z3_Ast_Syntax_sort_SortApp_s), Z3_AST_SYNTAX_SORTAPP));
            cell->symbol = view.val.Applied.symbol;
            cell->arguments = list<Prims_list__sort_Cons_s>(arguments);
            result = &cell->hdr;
            checker_drop_native_sorts(view.val.Applied.arguments);
        }
        else {
            std::vector<Z3_Ast_Syntax_sort> domains;
            each<Prims_list__native_sort_Cons_s>(view.val.Array.domains,
                [&](Z3_sort s) { domains.push_back(convert(s)); });
            auto domain = list<Prims_list__sort_Cons_s>(domains);
            auto range = convert(view.val.Array.range);
            auto* cell = reinterpret_cast<Z3_Ast_Syntax_sort_ArraySort_s*>(
                cherry_alloc(sizeof(Z3_Ast_Syntax_sort_ArraySort_s), Z3_AST_SYNTAX_ARRAYSORT));
            cell->domain = domain;
            cell->range = range;
            result = &cell->hdr;
            checker_drop_native_sorts(view.val.Array.domains);
        }
        cache.emplace(id, result);
        cherry_inc(result);
        return result;
    }
    Z3_Ast_Syntax_func_decl declaration(Z3_func_decl decl) {
        auto& c = context();
        auto op = operator_of(Z3_get_decl_kind(c, decl));
        cherry_int interp;
        switch (op) {
        case Z3_NATIVE_API_DATATYPECONSTRUCTOR: interp = Z3_Native_Cherry_constructor_op; break;
        case Z3_NATIVE_API_DATATYPERECOGNIZER: interp = Z3_Native_Cherry_recognizer_op; break;
        case Z3_NATIVE_API_DATATYPEACCESSOR: interp = Z3_Native_Cherry_accessor_op; break;
        default: throw NativeError("Non-datatype declaration in native datatype signature");
        }
        std::vector<Z3_Ast_Syntax_sort> domain;
        for (unsigned i = 0, n = Z3_get_domain_size(c, decl); i < n; ++i)
            domain.push_back(convert(Z3_get_domain(c, decl, i)));
        return {string(symbol(Z3_get_decl_name(c, decl))), list<Prims_list__sort_Cons_s>(domain),
            convert(Z3_get_range(c, decl)),
            some<FStar_Pervasives_Native_option__int>(interp),
            list<Prims_list__int_Cons_s>(datatype_parameters(decl, op))};
    }
};

static bool nested_datatype(Z3_sort sort) {
    auto& c = context();
    switch (Z3_get_sort_kind(c, sort)) {
    case Z3_DATATYPE_SORT: return true;
    case Z3_SEQ_SORT: return nested_datatype(Z3_get_seq_sort_basis(c, sort));
    case Z3_ARRAY_SORT:
        for (unsigned i = 0, n = Z3_get_array_arity(c, sort); i < n; ++i)
            if (nested_datatype(Z3_get_array_sort_domain_n(c, sort, i)))
                return true;
        return nested_datatype(Z3_get_array_sort_range(c, sort));
    default: return false;
    }
}
}

extern "C" cherry_int Z3_Native_Api_ast_id(Z3_ast ast) {
    return checker::checked(checker::number(Z3_get_ast_id(checker::context(), ast)));
}

extern "C" cherry_int Z3_Native_Api_sort_id(Z3_sort sort) {
    return checker::checked(checker::number(Z3_get_sort_id(checker::context(), sort)));
}

extern "C" Z3_Native_Api_sort_view Z3_Native_Api_view_sort(Z3_sort sort) {
    return checker::checked(checker::view_sort(sort));
}

extern "C" Z3_Native_Api_expression_view Z3_Native_Api_view_expression(Z3_ast ast) {
    using namespace checker;
    auto& c = context();
    Z3_Native_Api_expression_view result{};
    switch (Z3_get_ast_kind(c, ast)) {
    case Z3_VAR_AST:
        result.tag = Z3_NATIVE_API_VARIABLE;
        result.val.Variable = {number(Z3_get_index_value(c, ast)), keep_sort(Z3_get_sort(c, ast))};
        break;
    case Z3_QUANTIFIER_AST: {
        auto quantifier = Z3_is_quantifier_forall(c, ast) ? Z3_AST_SYNTAX_FORALL_K :
            Z3_is_quantifier_exists(c, ast) ? Z3_AST_SYNTAX_EXISTS_K : Z3_AST_SYNTAX_LAMBDA_K;
        if (quantifier == Z3_AST_SYNTAX_LAMBDA_K && !Z3_is_lambda(c, ast))
            throw NativeError("Unknown native quantifier kind");
        result.tag = Z3_NATIVE_API_QUANTIFIED;
        result.val.Quantified = {quantifier, list<Prims_list__native_sort_Cons_s>(bound_sorts(ast)),
            keep(Z3_get_quantifier_body(c, ast))};
        break;
    }
    case Z3_APP_AST: case Z3_NUMERAL_AST: {
        auto decl = Z3_get_app_decl(c, Z3_to_app(c, ast));
        auto id = Z3_get_func_decl_id(c, decl);
        auto native_kind = Z3_get_decl_kind(c, decl);
        auto op = operator_of(native_kind);
        if ((op == Z3_NATIVE_API_TOINT || op == Z3_NATIVE_API_ISINT || op == Z3_NATIVE_API_ABS) &&
            Z3_get_decl_num_parameters(c, decl) != 0)
            op = Z3_NATIVE_API_OPAQUE;
        auto range = keep_sort(Z3_get_range(c, decl));
        FStar_Pervasives_Native_option__tuple2_int_int numeral{};
        if (op == Z3_NATIVE_API_RATIONAL || op == Z3_NATIVE_API_BVNUMERAL || op == Z3_NATIVE_API_FFNUM)
            numeral = some<FStar_Pervasives_Native_option__tuple2_int_int>(
                rational(Z3_get_numeral_string(c, ast)));
        std::string name = op == Z3_NATIVE_API_BVNUMERAL ? "bv" :
            op == Z3_NATIVE_API_RATIONAL ? Z3_ast_to_string(c, ast) : symbol(Z3_get_decl_name(c, decl));
        Z3_Native_Api_declaration converted{number(id), string(name), string(unique("decl", id, name)),
            op, range, numeral, number(native_kind), list<Prims_list__int_Cons_s>(parameters(decl, range, op))};
        result.tag = Z3_NATIVE_API_APPLICATION;
        result.val.Application = {converted, list<Prims_list__ast_Cons_s>(arguments(ast))};
        break;
    }
    default: throw NativeError("Native object is not an expression");
    }
    return checked(result);
}

extern "C" Z3_Datatype_Signature_schema Z3_Native_Api_view_datatypes(Prims_list__native_sort roots) {
    using namespace checker;
    auto& c = context();
    LogicalSorts converted;
    std::unordered_set<unsigned> seen;
    std::vector<Z3_sort> todo;
    each<Prims_list__native_sort_Cons_s>(roots, [&](Z3_sort s) { todo.push_back(s); });
    std::reverse(todo.begin(), todo.end());
    std::vector<Z3_Ast_Syntax_sort> sorts;
    std::vector<Z3_Datatype_Signature_constructor_case> cases;
    while (!todo.empty()) {
        auto sort = todo.back();
        todo.pop_back();
        if (!seen.insert(Z3_get_sort_id(c, sort)).second)
            continue;
        std::vector<Z3_sort> children;
        switch (Z3_get_sort_kind(c, sort)) {
        case Z3_DATATYPE_SORT: {
            auto count = Z3_get_datatype_sort_num_constructors(c, sort);
            if (!count)
                throw NativeError("Native datatype signature has no constructors");
            sorts.push_back(converted.convert(sort));
            for (unsigned i = 0; i < count; ++i) {
                auto constructor = Z3_get_datatype_sort_constructor(c, sort, i);
                std::vector<Z3_Ast_Syntax_func_decl> accessors;
                for (unsigned j = 0, n = Z3_get_domain_size(c, constructor); j < n; ++j) {
                    accessors.push_back(converted.declaration(
                        Z3_get_datatype_sort_constructor_accessor(c, sort, i, j)));
                    children.push_back(Z3_get_domain(c, constructor, j));
                }
                cases.push_back({converted.declaration(constructor),
                    converted.declaration(Z3_get_datatype_sort_recognizer(c, sort, i)),
                    list<Prims_list__func_decl_Cons_s>(accessors)});
            }
            break;
        }
        case Z3_ARRAY_SORT:
            for (unsigned i = 0, n = Z3_get_array_arity(c, sort); i < n; ++i)
                children.push_back(Z3_get_array_sort_domain_n(c, sort, i));
            children.push_back(Z3_get_array_sort_range(c, sort));
            break;
        case Z3_SEQ_SORT:
            if (nested_datatype(sort))
                throw NativeError("Nested datatype sequence fields are not supported");
            break;
        default: break;
        }
        todo.insert(todo.end(), children.rbegin(), children.rend());
    }
    return checked(Z3_Datatype_Signature_schema{list<Prims_list__sort_Cons_s>(sorts),
        list<Prims_list__constructor_case_Cons_s>(cases)});
}

namespace checker {
// Flattens a recorded `ff-pac` certificate without trusting it, exactly as
// Z3.Native.Api.view_ff_pac does: nodes are listed children first, each shared AST
// once, and references are positions in that list. Any other shape yields
// None, so the step stays an unchecked obligation; the F* kernel re-checks
// every field. The traversal is iterative and stops before expanding more
// than `max_certificate_nodes` nodes; indices must be Int numerals in
// [0, 2^32). Nothing is allocated for the checker until the shape is valid.
struct MalformedCertificate {};
static constexpr size_t max_certificate_nodes = 100000;
static constexpr uint64_t max_certificate_index = uint64_t(1) << 32;

FStar_Pervasives_Native_option__ff_pac_view view_ff_pac(Z3_ast certificate) {
    auto& c = context();
    struct Node {
        Z3_Native_Api_ff_pac_node_tags tag;
        uint64_t input = 0;
        size_t left = 0, right = 0;
        Z3_ast coefficient = nullptr;
        std::vector<uint64_t> factor;
    };
    auto sort_kind = [&](Z3_ast a) { return Z3_get_sort_kind(c, Z3_get_sort(c, a)); };
    auto name = [&](Z3_ast a) {
        if (!Z3_is_app(c, a))
            throw MalformedCertificate{};
        return symbol(Z3_get_decl_name(c, Z3_get_app_decl(c, Z3_to_app(c, a))));
    };
    auto children = [&](Z3_ast a, char const* expected) {
        if (name(a) != expected)
            throw MalformedCertificate{};
        return arguments(a);
    };
    auto index = [&](Z3_ast a) {
        uint64_t value = 0;
        if (!Z3_is_numeral_ast(c, a) || sort_kind(a) != Z3_INT_SORT ||
            !Z3_get_numeral_uint64(c, a, &value) || value >= max_certificate_index)
            throw MalformedCertificate{};
        return value;
    };
    std::vector<Node> nodes;
    std::unordered_map<unsigned, size_t> positions;
    auto position = [&](Z3_ast a) {
        auto it = positions.find(Z3_get_ast_id(c, a));
        if (it == positions.end())
            throw MalformedCertificate{};
        return it->second;
    };
    try {
        if (name(certificate) != "ff-pac")
            return {};
        auto parts = arguments(certificate);
        if (parts.size() != 3)
            return {};
        auto premises = children(parts[0], "ff-premises");
        for (auto premise : premises)
            if (sort_kind(premise) != Z3_BOOL_SORT)
                return {};
        std::vector<uint64_t> support;
        for (auto i : children(parts[2], "ff-support"))
            support.push_back(index(i));
        std::vector<std::pair<Z3_ast, bool>> todo{{parts[1], false}};
        size_t expanded = 0;
        while (!todo.empty()) {
            auto [a, build] = todo.back();
            todo.pop_back();
            if (positions.count(Z3_get_ast_id(c, a)))
                continue;
            auto kind = name(a);
            auto args = arguments(a);
            bool input = kind == "ff-input" && args.size() == 1;
            bool add = kind == "ff-add" && args.size() == 2;
            bool mul = kind == "ff-mul" && args.size() >= 2;
            if (!input && !add && !mul)
                throw MalformedCertificate{};
            if (!build) {
                if (expanded >= max_certificate_nodes)
                    throw MalformedCertificate{};
                ++expanded;
                todo.push_back({a, true});
                if (add) {
                    todo.push_back({args[1], false});
                    todo.push_back({args[0], false});
                }
                else if (mul)
                    todo.push_back({args[0], false});
                continue;
            }
            if (nodes.size() >= max_certificate_nodes)
                throw MalformedCertificate{};
            Node node;
            if (input) {
                node.tag = Z3_NATIVE_API_PACINPUT;
                node.input = index(args[0]);
            }
            else if (add) {
                node.tag = Z3_NATIVE_API_PACADD;
                node.left = position(args[0]);
                node.right = position(args[1]);
            }
            else {
                node.tag = Z3_NATIVE_API_PACMUL;
                node.left = position(args[0]);
                if (sort_kind(args[1]) != Z3_FINITE_FIELD_SORT)
                    throw MalformedCertificate{};
                node.coefficient = args[1];
                for (size_t j = 2; j < args.size(); ++j)
                    node.factor.push_back(index(args[j]));
            }
            positions.emplace(Z3_get_ast_id(c, a), nodes.size());
            nodes.push_back(std::move(node));
        }
        auto root = position(parts[1]);
        auto integers = [](std::vector<uint64_t> const& values) {
            std::vector<cherry_int> result;
            for (auto value : values)
                result.push_back(number(value));
            return list<Prims_list__int_Cons_s>(result);
        };
        std::vector<Z3_Native_Api_ff_pac_node> converted;
        for (auto const& node : nodes) {
            Z3_Native_Api_ff_pac_node value{};
            value.tag = node.tag;
            if (node.tag == Z3_NATIVE_API_PACINPUT)
                value.val.PacInput = number(node.input);
            else if (node.tag == Z3_NATIVE_API_PACADD)
                value.val.PacAdd = {number(node.left), number(node.right)};
            else
                value.val.PacMul = {number(node.left), node.coefficient, integers(node.factor)};
            converted.push_back(value);
        }
        return some<FStar_Pervasives_Native_option__ff_pac_view>(
            {list<Prims_list__ast_Cons_s>(premises),
             list<Prims_list__ff_pac_node_Cons_s>(converted),
             number(root), integers(support)});
    }
    catch (MalformedCertificate const&) {
        return {};
    }
}
}

extern "C" Z3_Native_Api_proof_view Z3_Native_Api_view_proof(Z3_ast ast) {
    using namespace checker;
    auto& c = context();
    auto args = arguments(ast);
    auto decl = Z3_get_app_decl(c, Z3_to_app(c, ast));
    auto name = symbol(Z3_get_decl_name(c, decl));
    if (args.empty())
        throw NativeError("Native proof has no conclusion: " + name);
    auto conclusion = args.back();
    args.pop_back();
    std::vector<Z3_ast> premises;
    for (auto arg : args)
        if (Z3_get_sort_kind(c, Z3_get_sort(c, arg)) == Z3_UNKNOWN_SORT)
            premises.push_back(arg);
    auto count = Z3_get_decl_num_parameters(c, decl);
    auto parameter_symbol = [&](unsigned i) {
        return Z3_get_decl_parameter_kind(c, decl, i) == Z3_PARAMETER_SYMBOL ?
            symbol(Z3_get_decl_symbol_parameter(c, decl, i)) : std::string();
    };
    auto rational_parameter = [&](unsigned i) -> Rational {
        auto kind = Z3_get_decl_parameter_kind(c, decl, i);
        if (kind == Z3_PARAMETER_RATIONAL)
            return rational(Z3_get_decl_rational_parameter(c, decl, i));
        if (kind == Z3_PARAMETER_INT)
            return {cherry_int_of_i64(Z3_get_decl_int_parameter(c, decl, i)), number(1)};
        throw NativeError("Non-rational native arithmetic coefficient");
    };
    auto hint = name == "th-lemma" && count >= 2 && parameter_symbol(0) == "arith" ?
        parameter_symbol(1) : std::string();
    std::vector<Rational> coefficients;
    bool has_farkas = false;
    if (hint == "farkas" || hint == "bound" || hint == "assign-bounds") {
        has_farkas = true;
        if (hint == "assign-bounds" && premises.empty())
            coefficients.push_back({number(1), number(1)});
        for (unsigned i = 2; i < count; ++i)
            coefficients.push_back(rational_parameter(i));
        if (hint == "assign-bounds" && !premises.empty())
            coefficients.push_back({number(1), number(1)});
    }
    else if (hint == "lp-linear" && count >= 3) {
        has_farkas = true;
        coefficients.push_back({number(0), number(1)});
        for (unsigned i = 3; i < count; ++i)
            coefficients.push_back(rational_parameter(i));
    }
    else if ((hint == "lp-input" || hint == "lp-discharge") && count == 3 &&
             (premises.size() == 1 || premises.size() == 2)) {
        has_farkas = true;
        coefficients.push_back({number(0), number(1)});
        for (size_t i = 0; i < premises.size(); ++i)
            coefficients.push_back({number(1), number(1)});
    }
    Z3_Native_Api_proof_view result{};
    auto proof_name = hint == "lp-context" ? "def-axiom" :
        !has_farkas && hint.starts_with("lp-") ? "arith/" + hint : name;
    result.proof_name = string(proof_name);
    result.premises = list<Prims_list__ast_Cons_s>(premises);
    result.conclusion = conclusion;
    if (has_farkas)
        result.farkas = some<FStar_Pervasives_Native_option__list_tuple2_int_int>(
            list<Prims_list__tuple2_int_int_Cons_s>(coefficients));
    if (name == "th-lemma" && count == 3 && parameter_symbol(0) == "arith" &&
        parameter_symbol(1) == "assumed" && Z3_get_decl_parameter_kind(c, decl, 2) == Z3_PARAMETER_SYMBOL)
        result.assumed = some<FStar_Pervasives_Native_option__string>(string(parameter_symbol(2)));
    if (hint.starts_with("lp-")) {
        std::vector<Z3_Native_Api_parameter_view> values;
        for (unsigned i = 2; i < count; ++i) {
            Z3_Native_Api_parameter_view value{};
            value.tag = Z3_NATIVE_API_PARAMETERUNSUPPORTED;
            auto kind = Z3_get_decl_parameter_kind(c, decl, i);
            if (kind == Z3_PARAMETER_RATIONAL) {
                auto q = rational_parameter(i);
                value.tag = Z3_NATIVE_API_PARAMETERRATIONAL;
                value.val.ParameterRational = {q._1, q._2};
            }
            else if (kind == Z3_PARAMETER_AST) {
                auto ast = keep(Z3_get_decl_ast_parameter(c, decl, i));
                switch (Z3_get_ast_kind(c, ast)) {
                case Z3_APP_AST: case Z3_NUMERAL_AST: case Z3_VAR_AST: case Z3_QUANTIFIER_AST:
                    value.tag = Z3_NATIVE_API_PARAMETEREXPRESSION;
                    value.val.ParameterExpression = ast;
                    break;
                default: break;
                }
            }
            values.push_back(value);
        }
        result.lp_data = some<FStar_Pervasives_Native_option__tuple2_string_list_parameter_view>(
            {string(hint), list<Prims_list__parameter_view_Cons_s>(values)});
    }
    if (Z3_get_decl_kind(c, decl) == Z3_OP_PR_BIND) {
        auto all_args = arguments(ast);
        if (all_args.size() != 1 || !Z3_is_lambda(c, all_args[0]))
            throw NativeError("Malformed native proof binder");
        auto lambda = all_args[0];
        result.binding = some<FStar_Pervasives_Native_option__tuple2_list_native_sort_ast>(
            {list<Prims_list__native_sort_Cons_s>(bound_sorts(lambda)),
             keep(Z3_get_quantifier_body(c, lambda))});
    }
    std::vector<Z3_ast> instantiations;
    auto decl_kind = Z3_get_decl_kind(c, decl);
    if (decl_kind == Z3_OP_PR_QUANT_INST || decl_kind == Z3_OP_PR_SKOLEMIZE)
        for (unsigned i = 0; i < count; ++i) {
            if (Z3_get_decl_parameter_kind(c, decl, i) != Z3_PARAMETER_AST)
                throw NativeError("Malformed native quantified instance parameter");
            instantiations.push_back(keep(Z3_get_decl_ast_parameter(c, decl, i)));
        }
    result.instantiations = list<Prims_list__ast_Cons_s>(instantiations);
    if (name == "th-lemma" && count == 3 && parameter_symbol(0) == "ff" &&
        parameter_symbol(1) == "pac" && Z3_get_decl_parameter_kind(c, decl, 2) == Z3_PARAMETER_AST)
        result.ff_pac = view_ff_pac(keep(Z3_get_decl_ast_parameter(c, decl, 2)));
    return checked(result);
}

extern "C" checker::ClauseTrail Z3_Native_Api_view_clause_trail(Z3_ast ast) {
    using namespace checker;
    auto& c = context();
    if (kind(ast) != Z3_OP_PR_CLAUSE_TRAIL)
        return {};
    auto args = arguments(ast);
    if (args.empty())
        throw NativeError("Clause proof trail has no conclusion");
    auto conclusion = args.back();
    args.pop_back();
    std::vector<Z3_Native_Api_clause_view> entries;
    for (auto entry : args) {
        Z3_Native_Api_clause_view value{};
        switch (kind(entry)) {
        case Z3_OP_PR_ASSUMPTION_ADD: value.action = Z3_NATIVE_API_INPUTCLAUSE; break;
        case Z3_OP_PR_LEMMA_ADD: value.action = Z3_NATIVE_API_LEARNEDCLAUSE; break;
        case Z3_OP_PR_TH_ASSUMPTION_ADD: case Z3_OP_PR_TH_LEMMA_ADD:
            value.action = Z3_NATIVE_API_THEORYCLAUSE; break;
        case Z3_OP_PR_REDUNDANT_DEL: value.action = Z3_NATIVE_API_DELETECLAUSE; break;
        default: throw NativeError("Unknown clause proof entry kind");
        }
        auto fields = arguments(entry);
        if (fields.size() == 2 && value.action != Z3_NATIVE_API_DELETECLAUSE)
            value.certificate = some<FStar_Pervasives_Native_option__ast>(fields[0]);
        else if (fields.size() != 1)
            throw NativeError("Malformed clause proof entry");
        auto formula = fields.back();
        if (Z3_get_sort_kind(c, Z3_get_sort(c, formula)) != Z3_BOOL_SORT)
            throw NativeError("Clause proof conclusion is not Boolean");
        std::vector<Z3_ast> literals;
        if (kind(formula) == Z3_OP_OR) {
            literals = arguments(formula);
            if (literals.size() == 1)
                formula = literals[0];
        }
        else if (kind(formula) != Z3_OP_FALSE)
            literals.push_back(formula);
        value.formula = formula;
        value.literals = list<Prims_list__ast_Cons_s>(literals);
        entries.push_back(value);
    }
    return checked(some<ClauseTrail>(
        {list<Prims_list__clause_view_Cons_s>(entries), conclusion}));
}

#include "native_failures.inc"
