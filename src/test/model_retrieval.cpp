
/*++
Copyright (c) 2015 Microsoft Corporation

--*/


#include "ast/ast.h"
#include "params/smt_params.h"
#include "smt/smt_context.h"
#include "ast/arith_decl_plugin.h"
#include "ast/bv_decl_plugin.h"
#include "ast/array_decl_plugin.h"
#include "model/model_v2_pp.h"
#include "model/datatype_factory.h"
#include "ast/reg_decl_plugins.h"
#include "api/z3.h"
#include "cmd_context/cmd_context.h"
#include "parsers/smt2/smt2parser.h"
#include <algorithm>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

static char const* array_datatypes = R"(
(define-sort InoxSet (T) (Array T Bool))
(declare-datatypes ((Regex 0)) (((ElementSet (cs (InoxSet (_ BitVec 16)))) (Concat (r1 Regex) (r2 Regex)) (ElementMatch (c (_ BitVec 16))) (Union (u1 Regex) (u2 Regex)) (EmptyExpr) (Star (reg Regex)) (EmptyLang))))
(declare-datatypes ((RList 0)) (((RCons (rh Regex) (rt RList)) (RNil))))
(declare-datatypes ((Context 0)) (((Context (exprs RList)))))
(declare-datatypes ((Key 0)) (((Key (k1 Context) (k2 (_ BitVec 16))))))
(declare-datatypes ((Entry 0)) (((Entry (key Key) (value (InoxSet Context))))))
(declare-datatypes ((EList 0)) (((ECons (eh Entry) (et EList)) (ENil))))
)";

static void test_fresh_datatype_values(std::string const& declarations) {
    cmd_context cmd;
    std::istringstream input(declarations);
    ENSURE(parse_smt2_commands(cmd, input));
    ast_manager& m = cmd.m();
    model md(m);
    datatype_factory factory(m, md);
    sort* s = cmd.find_func_decl(symbol("v"))->get_range();
    expr_ref_vector values(m);
    obj_hashtable<expr> seen;
    scoped_rlimit limit(m.limit(), 100000);
    values.push_back(factory.get_some_value(s));
    seen.insert(values.back());
    for (unsigned i = 0; i < 32; ++i) {
        expr_ref value(factory.get_fresh_value(s), m);
        if (!value || m.limit().is_canceled())
            std::cout << "fresh value " << i << " for " << s->get_name()
                      << ", resources: " << m.limit().count() << "\n";
        ENSURE(value && !m.limit().is_canceled());
        ENSURE(!seen.contains(value));
        ENSURE(m.is_value(value));
        seen.insert(value);
        values.push_back(value);
    }
}

static void test_array_datatype_model() {
    for (char const* s : {"EList", "RList", "Context", "Key", "Entry"})
        test_fresh_datatype_values(std::string(array_datatypes) + "(declare-const v " + s + ")");
    test_fresh_datatype_values(std::string(array_datatypes) + R"(
(declare-datatypes ((A 0) (B 0))
 (((ANil) (ACons (ab B))) ((BCons (ba A) (noise Regex)))))
(declare-const v A)
)");

    for (unsigned stores : {1u, 3u}) {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        std::string spec = std::string("(set-option :produce-unsat-assumptions true)\n") +
            array_datatypes + R"(
(declare-fun p () Bool)
(declare-fun nonEmpty () Bool)
(declare-fun arr () (Array (_ BitVec 32) EList))
(declare-fun rest () (Array (_ BitVec 32) EList))
(declare-fun k () (_ BitVec 32))
(declare-fun v () EList)
(assert (=> nonEmpty (= arr (store rest k v))))
)";
        for (unsigned i = 1; i < stores; ++i) {
            std::string suffix = std::to_string(i);
            spec += "(declare-const arr" + suffix + " (Array (_ BitVec 32) EList))\n";
            spec += "(declare-const guard" + suffix + " Bool)\n";
            spec += "(assert (=> guard" + suffix + " (= arr" + suffix + " (store rest k v))))\n";
        }
        spec += "(check-sat p)\n(get-model)\n"
                "(eval (=> nonEmpty (= arr (store rest k v))))\n";
        std::string response = Z3_eval_smtlib2_string(ctx, spec.c_str());
        ENSURE(response.find("sat\n") == 0);
        ENSURE(response.find("define-fun") != std::string::npos);
        ENSURE(response.find("error") == std::string::npos);
        ENSURE(response.ends_with("true\n"));
        Z3_del_context(ctx);
    }
}

static void test_irrelevant_datatype_value() {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::istringstream input(R"(
        (declare-datatypes () ((Value (Text (text String)))))
        (declare-const ignored String)
        (assert (= (text (Text "value")) ignored))
    )");
    ENSURE(parse_smt2_commands(cmd, input));
    smt_params params;
    params.m_string_solver = symbol("none");
    smt::context ctx(m, params);
    ctx.push();
    expr* equality = cmd.assertions().get(0);
    expr* accessor = to_app(equality)->get_arg(0);
    expr* constructor = to_app(accessor)->get_arg(0);
    ctx.internalize(equality, false);
    expr* field = to_app(constructor)->get_arg(0);
    ctx.add_eq(ctx.get_enode(field), ctx.get_enode(accessor), smt::eq_justification::mk_axiom());
    ENSURE(ctx.check() == l_true);
    ENSURE(!ctx.is_relevant(constructor));
    model_ref md;
    ctx.get_model(md);
    ENSURE(md);
}

// x must get a value other than (mk 0). With smt.arith.solver=2 the model used to give x the value (mk 0):
// the fresh value for x was built before the value 0 was known to the arithmetic value factory.
static void test_fresh_datatype_value_old_arith(char const* field_sort, char const* value) {
    ast_manager m;
    reg_decl_plugins(m);
    cmd_context cmd(false, &m);
    std::string text = std::string("(declare-datatypes ((R 0)) (((mk (i ") + field_sort + ")))))\n"
        "(declare-const x R)\n(declare-const y R)\n"
        "(assert (not (= x (mk " + value + "))))\n(assert (not (= y x)))\n";
    std::istringstream input(text);
    ENSURE(parse_smt2_commands(cmd, input));
    smt_params params;
    params.m_arith_mode = arith_solver_id::AS_OLD_ARITH;
    smt::context ctx(m, params);
    for (expr* a : cmd.assertions())
        ctx.assert_expr(a);
    ENSURE(ctx.check() == l_true);
    model_ref md;
    ctx.get_model(md);
    ENSURE(md);
    for (expr* a : cmd.assertions())
        ENSURE(md->is_true(a));
}

namespace {
    // Sets a global parameter for the duration of the scope and restores the previous value.
    class scoped_global_option {
        std::string m_id;
        std::string m_old;
        bool m_had = false;
    public:
        scoped_global_option(char const* id, char const* value) : m_id(id) {
            Z3_string v = nullptr;
            m_had = Z3_global_param_get(id, &v);
            if (m_had && v)
                m_old = v;
            Z3_global_param_set(id, value);
        }
        ~scoped_global_option() {
            if (m_had)
                Z3_global_param_set(m_id.c_str(), m_old.c_str());
        }
    };

    Z3_context mk_context() {
        Z3_config cfg = Z3_mk_config();
        Z3_context ctx = Z3_mk_context(cfg);
        Z3_del_config(cfg);
        Z3_set_error_handler(ctx, nullptr);
        return ctx;
    }

    // The output of the commands in a new context.
    std::string eval(std::string const& input) {
        Z3_context ctx = mk_context();
        std::string response = Z3_eval_smtlib2_string(ctx, input.c_str());
        Z3_del_context(ctx);
        return response;
    }

    void check(std::string const& input, std::string const& expected) {
        std::string response = eval(input);
        if (response != expected)
            std::cout << input << "\nexpected:\n" << expected << "\nresponse:\n" << response << "\n";
        ENSURE(response == expected);
    }

    std::vector<std::string> lines(std::string const& response) {
        std::vector<std::string> result;
        std::istringstream in(response);
        for (std::string line; std::getline(in, line); )
            result.push_back(line);
        return result;
    }

    // The names of an unsat core "(a b c)", sorted.
    std::vector<std::string> core_names(std::string const& line) {
        std::vector<std::string> result;
        if (line.size() < 2 || line.front() != '(' || line.back() != ')')
            return result;
        std::istringstream in(line.substr(1, line.size() - 2));
        for (std::string name; in >> name; )
            result.push_back(name);
        std::sort(result.begin(), result.end());
        return result;
    }
}

// Issue #12071. The values of a model are built in the order of their dependencies.
// The dependencies can have a cycle: the else value of an array is the value of the
// constant array that it is connected to by stores, and that can be the datatype value
// that contains the array; a fresh value waits for the values of its sort, and one of
// them can be built from it. mk_values read the value of a dependency that was not built.
static void test_array_default_in_datatype() {
    scoped_global_option rlimit("rlimit", "20000000");
    scoped_global_option validate("model_validate", "true");
    // The input of the issue: the stores overwrite both indices, the value of the constant
    // array is not a value of the array. The assertion is evaluated in the model.
    // With (push) the model is built on request, after (check-sat).
    std::string issue =
        "(declare-datatype T ((leaf) (node (c (Seq (Array Bool T))))))\n"
        "(declare-const t T)\n";
    std::string issue_eq =
        "(= t (node (seq.unit (store (store ((as const (Array Bool T)) t) false leaf) true leaf))))";
    for (char const* push : { "", "(push)\n" })
        check(issue + push + "(assert " + issue_eq + ")\n"
              "(check-sat)\n(eval " + issue_eq + ")\n(eval ((_ is node) t))\n",
              "sat\ntrue\ntrue\n");
    // one index is left: t would contain itself
    check(issue +
          "(assert (= t (node (seq.unit (store ((as const (Array Bool T)) t) false leaf)))))\n"
          "(check-sat)\n", "unsat\n");

    // every index of a finite index sort is overwritten
    struct domain { char const* sort; std::vector<char const*> indices; };
    domain domains[] = {
        { "Bool", { "true", "false" } },
        { "(_ BitVec 1)", { "#b0", "#b1" } },
        { "(_ BitVec 2)", { "#b00", "#b01", "#b10", "#b11" } },
        { "E", { "e1", "e2", "e3" } },
        { "U", { "u1" } }
    };
    for (auto const& d : domains) {
        std::string decls =
            "(declare-datatype E ((e1) (e2) (e3)))\n"
            "(declare-datatype U ((u1)))\n"
            "(declare-datatype T ((leaf) (node (c (Array " + std::string(d.sort) + " T)))))\n"
            "(declare-const t T)\n";
        std::string a = "((as const (Array " + std::string(d.sort) + " T)) t)";
        // no store: t is a value of the array
        check(decls + "(assert (= t (node " + a + ")))\n(check-sat)\n", "unsat\n");
        for (char const* i : d.indices)
            a = "(store " + a + " " + i + " leaf)";
        std::string eq = "(= t (node " + a + "))";
        for (char const* push : { "", "(push)\n" })
            check(decls + push + "(assert " + eq + ")\n"
                  "(check-sat)\n(eval " + eq + ")\n(eval ((_ is node) t))\n",
                  "sat\ntrue\ntrue\n");
    }
    // the indices are not values, incremental use
    check("(declare-datatype T ((leaf) (node (c (Array Bool T)))))\n"
          "(declare-const t T)\n(declare-const i Bool)\n(declare-const j Bool)\n"
          "(assert (= t (node (store (store ((as const (Array Bool T)) t) i leaf) j leaf))))\n"
          "(check-sat)\n(eval (= i j))\n"
          "(push)\n(assert (= i j))\n(check-sat)\n(pop)\n"
          "(check-sat)\n(eval (= i j))\n",
          "sat\nfalse\nunsat\nsat\nfalse\n");
    // mutually recursive datatypes, arrays below sequences and tuples
    check("(declare-datatype P (par (A B) ((mkp (fst A) (snd B)))))\n"
          "(declare-datatypes ((A 0) (B 0))\n"
          " (((al) (an (af (P Int (Array Bool B))))) ((bl) (bn (bf (Seq A))))))\n"
          "(declare-const a A)\n(declare-const b B)\n"
          "(declare-const x (Array Bool B))\n"
          "(assert (= b (bn (seq.unit a))))\n"
          "(assert (= a (an (mkp 1 x))))\n"
          "(push)\n"
          "(assert (= x (store (store ((as const (Array Bool B)) b) true bl) false bl)))\n"
          "(check-sat)\n"
          "(eval (= x (store (store ((as const (Array Bool B)) b) true bl) false bl)))\n"
          "(pop)\n"
          "(assert (= x (store (store ((as const (Array Bool B)) b) false bl) true (bn (as seq.empty (Seq A))))))\n"
          "(check-sat)\n"
          "(eval (= x (store (store ((as const (Array Bool B)) b) false bl) true (bn (as seq.empty (Seq A))))))\n",
          "sat\ntrue\nsat\ntrue\n");
    // the stores are above the array n: both values of n are overwritten to give the constant array
    check("(declare-datatype T ((leaf) (node (c (Array Bool T)))))\n"
          "(declare-const t T)\n(declare-const n (Array Bool T))\n(declare-const x T)\n(declare-const y T)\n"
          "(push)\n"
          "(assert (= t (node n)))\n"
          "(assert (= ((as const (Array Bool T)) t) (store (store n true x) false y)))\n"
          "(check-sat)\n(eval (and (= x t) (= y t) ((_ is node) t)))\n",
          "sat\ntrue\n");
    // The array below t0 gets a fresh value for its other indices. A fresh value is built
    // after the values of its sort, and one of them is the constant array that is built from t0.
    for (char const* index : { "Bool", "Int" }) {
        std::string i(index);
        std::string eq = "(= t0 (node ((as const (Array " + i + " (Array " + i + " T))) ((as const (Array " + i + " T)) t0))))";
        check("(declare-datatype T ((leaf) (node (c (Array " + i + " (Array " + i + " T))))))\n"
              "(declare-const t0 T)\n(declare-const t1 T)\n"
              "(assert ((_ is node) t1))\n"
              "(push)\n"
              "(assert (not " + eq + "))\n"
              "(check-sat)\n(eval " + eq + ")\n",
              "sat\nfalse\n");
    }
    // An array that depends on a fresh value, which waits for a value that is built from the array.
    // No value depends on a value that is being built: mk_values takes some value for the fresh
    // value, as before, and the order of the values is not changed.
    // The model is not validated: the value that (_ as-array g) gets does not have to be the
    // graph of g. With smt.random_seed=50 it is not, and the model violates the assertion.
    {
        scoped_global_option no_validate("model_validate", "false");
        check("(declare-datatype T ((leaf) (node (c (Array (_ BitVec 1) (Array Bool T)))) (node2 (l T) (r T))))\n"
              "(declare-const t1 T)\n(declare-const t2 T)\n(declare-const i (_ BitVec 1))\n"
              "(declare-fun g (Bool) T)\n"
              "(push)\n"
              "(assert (= t1 (node (store (store (c t2) i (_ as-array g)) i (_ as-array g)))))\n"
              "(check-sat)\n",
              "sat\n");
    }
    // Both kinds of cycles: the array of t2 is built from t2, and t0 and t1 get fresh values.
    // After the first cycle is broken the order is computed again, and then a dependency
    // on a fresh value that is being built is broken as well: t1 gets a fresh value, not
    // some value of the sort. The constructor node2 gives the sort enough values.
    {
        std::string diseq = "(and (not (= t1 t0)) (not (= t1 leaf)) (not (= t0 leaf)))";
        std::string eq = "(= t2 (node (seq.++ (seq.unit (store (store ((as const (Array Bool T)) t2) true leaf) false t1))"
                         " (seq.unit ((as const (Array Bool T)) leaf)))))";
        check("(declare-datatype T ((leaf) (node (c (Seq (Array Bool T)))) (node2 (l T) (r T))))\n"
              "(declare-const t0 T)\n(declare-const t1 T)\n(declare-const t2 T)\n"
              "(assert " + diseq + ")\n(assert " + eq + ")\n"
              "(check-sat)\n(eval " + diseq + ")\n(eval " + eq + ")\n",
              "sat\ntrue\ntrue\n");
    }
    // A cycle that is left. The arrays that are connected by a store share an else value,
    // here (default a), and it is the datatype value that contains such an array. The
    // datatype solver accepts the state. Model construction fails with an error instead
    // of a read of a missing value, and the context can be used afterwards.
    {
        std::string decls =
            "(declare-datatype T ((leaf) (node (c (Array (_ BitVec 2) T)))))\n"
            "(declare-const t T)\n(declare-const a (Array (_ BitVec 2) T))\n";
        std::string eq =
            "(assert (= (default a) (node (store a #b00 leaf))))\n";
        char const* error = "model construction failed: a value depends on itself";
        // without scopes the answer is unknown
        check(decls + eq + "(check-sat)\n(get-info :reason-unknown)\n",
              std::string("unknown\n(:reason-unknown \"") + error + "\")\n");
        // with scopes the model is built on request
        Z3_context ctx = mk_context();
        std::string response = Z3_eval_smtlib2_string(ctx, (decls + "(push)\n" + eq + "(check-sat)\n(get-model)\n").c_str());
        if (response.find("sat\n") != 0 || response.find(error) == std::string::npos)
            std::cout << "response:\n" << response << "\n";
        ENSURE(response.find("sat\n") == 0);
        ENSURE(response.find(error) != std::string::npos);
        ENSURE(response.find("define-fun") == std::string::npos);
        response = Z3_eval_smtlib2_string(ctx,
            "(pop)\n(assert (= t leaf))\n(check-sat)\n(get-value (t))\n"
            "(push)\n(assert (not (= t leaf)))\n(check-sat)\n(pop)\n"
            "(check-sat)\n(get-value (t))\n");
        if (response != "sat\n((t leaf))\nunsat\nsat\n((t leaf))\n")
            std::cout << "response:\n" << response << "\n";
        ENSURE(response == "sat\n((t leaf))\nunsat\nsat\n((t leaf))\n");
        Z3_del_context(ctx);
    }
    // The new core builds the values in the order of their dependencies too, and it
    // read the value of a dependency that was not built. It fails with the same error.
    {
        scoped_global_option euf("sat.euf", "true");
        char const* unknown = "unknown\n(:reason-unknown \"model construction failed: a value depends on itself\")\n";
        check("(declare-datatype T ((leaf) (node (c (Array Bool (Array Bool T))))))\n"
              "(declare-const t T)\n"
              "(define-fun k ((x T)) (Array Bool T) ((as const (Array Bool T)) x))\n"
              "(assert (= t (node (store ((as const (Array Bool (Array Bool T))) (k t)) false (k leaf)))))\n"
              "(check-sat)\n(get-info :reason-unknown)\n", unknown);
        check("(declare-datatype T ((leaf) (node (c (Array Int (Array Bool T))))))\n"
              "(declare-const t0 T)\n(declare-const t1 T)\n(declare-const b Bool)\n(declare-const i Int)\n"
              "(assert (or (= t0 (node (c t0))) (= t0 (node (store ((as const (Array Int (Array Bool T)))"
              " (store (store ((as const (Array Bool T)) t0) b t0) b t0)) i ((as const (Array Bool T)) t0))))))\n"
              "(assert (not (= t1 t0)))\n"
              "(check-sat)\n(get-info :reason-unknown)\n", unknown);
    }
}

// Issue #12071, the occurs check of the datatype solver. An array that is connected by stores
// to a constant array has the value of the constant array at the indices that the stores
// leave untouched. If the array is below a constructor and that value is the constructor
// term, the term contains itself. Such a state was accepted: the answer was sat, with a
// model that violates the assertions, or without a model.
static void test_array_default_occurs_check() {
    scoped_global_option rlimit("rlimit", "20000000");
    scoped_global_option validate("model_validate", "true");
    std::string bv2 =
        "(declare-datatype T ((leaf) (node (c (Array (_ BitVec 2) T)))))\n"
        "(declare-const t T)\n"
        "(declare-const i (_ BitVec 2))\n(declare-const j (_ BitVec 2))\n"
        "(declare-const k (_ BitVec 2))\n(declare-const l (_ BitVec 2))\n";
    std::string e3 =
        "(declare-datatype E ((e1) (e2) (e3)))\n"
        "(declare-datatype T ((leaf) (node (c (Array E T)))))\n"
        "(declare-const t T)\n"
        "(declare-const x E)\n(declare-const y E)\n(declare-const z E)\n";
    // t = node(stores on the constant array of t)
    auto stores = [](char const* sort, std::vector<char const*> const& indices) {
        std::string a = std::string("((as const (Array ") + sort + " T)) t)";
        for (char const* i : indices)
            a = "(store " + a + " " + i + " leaf)";
        return "(= t (node " + a + "))";
    };
    // The indices of the stores are not values. There is a model when the stores overwrite
    // every index, and the constraint excludes that. The model is validated.
    struct symbolic { std::string decls; std::string eq; char const* constraint; };
    symbolic cases[] = {
        { bv2, stores("(_ BitVec 2)", { "#b00", "i", "j", "#b11" }), "(assert (bvult i #b10))\n(assert (bvult j #b10))\n" },
        { e3,  stores("E", { "e1", "e2", "x" }), "(assert (not (= x e3)))\n" },
        { e3,  stores("E", { "x", "y", "z" }), "(assert (or (= x y) (= y z) (= x z)))\n" },
        { bv2, stores("(_ BitVec 2)", { "i", "j", "k", "l" }), "(assert (= (bvadd i j) (bvadd j k)))\n" }
    };
    for (auto const& c : cases) {
        check(c.decls + "(assert " + c.eq + ")\n(check-sat)\n(eval " + c.eq + ")\n", "sat\ntrue\n");
        check(c.decls + "(assert " + c.eq + ")\n" + c.constraint + "(check-sat)\n", "unsat\n");
    }
    // the array, with two stores on the constant array, is below a sequence
    check("(declare-datatype T ((leaf) (node (c (Seq (Array (_ BitVec 2) T))))))\n"
          "(declare-const t T)\n"
          "(assert (= t (node (seq.unit (store (store ((as const (Array (_ BitVec 2) T)) t) #b00 leaf) #b01 leaf)))))\n"
          "(check-sat)\n", "unsat\n");

    std::string arrays =
        "(declare-datatype T ((leaf) (node (c (Array (_ BitVec 2) T)))))\n"
        "(declare-const t T)\n(declare-const x T)\n(declare-const y T)\n(declare-const b Bool)\n"
        "(declare-const n (Array (_ BitVec 2) T))\n(declare-const k (Array (_ BitVec 2) T))\n"
        "(declare-const m (Array (_ BitVec 2) T))\n";
    std::string const_t = "((as const (Array (_ BitVec 2) T)) t)";
    std::string const_leaf = "((as const (Array (_ BitVec 2) T)) leaf)";
    // The array n is connected to the constant array of t only if b is false. The conflict
    // depends on the equalities of the path between them: there is a model, with b = true.
    check(arrays +
          "(assert (=> (not b) (= k " + const_t + ")))\n"
          "(assert (=> b (= k " + const_leaf + ")))\n"
          "(assert (= n (store (store k #b00 leaf) #b01 leaf)))\n"
          "(assert (= t (node n)))\n"
          "(check-sat)\n(eval b)\n(eval (= t (node n)))\n", "sat\ntrue\ntrue\n");
    check(arrays +
          "(assert (= k " + const_t + "))\n"
          "(assert (=> (not b) (= m (store k #b00 leaf))))\n"
          "(assert (=> b (= m " + const_leaf + ")))\n"
          "(assert (= n (store m #b01 leaf)))\n"
          "(assert (= t (node n)))\n"
          "(check-sat)\n(eval b)\n(eval (= t (node n)))\n", "sat\ntrue\ntrue\n");
    // The stores are on both sides of the array n: one above n, two between that store and
    // the constant array. The answer was sat with a model that violates the assertions,
    // without an error when the model is not validated.
    check(arrays +
          "(assert (= t (node n)))\n"
          "(assert (= (store n #b00 x) (store (store " + const_t + " #b01 leaf) #b10 leaf)))\n"
          "(check-sat)\n", "unsat\n");
    // t is a node by the second assertion, so i2 = e1 by the first: the stores overwrite at
    // most two of the three indices. The answer was sat.
    check("(declare-datatype E ((e1) (e2) (e3)))\n"
          "(declare-datatype T ((leaf) (node (c (Array E T)))))\n"
          "(declare-const t T)\n(declare-const i0 E)\n(declare-const i2 E)\n(declare-const a (Array E T))\n"
          "(assert (= t (ite (= e1 i2) (node a) leaf)))\n"
          "(assert (= t (node (store (store (store ((as const (Array E T)) t) i0 leaf) e1 leaf) i2 leaf))))\n"
          "(check-sat)\n", "unsat\n");

    std::string bool_arrays =
        "(declare-datatype T ((leaf) (node (c (Array Bool T)))))\n"
        "(declare-const t T)\n(declare-const x T)\n(declare-const b Bool)\n"
        "(declare-const n (Array Bool T))\n(declare-const k (Array Bool T))\n";
    std::string const_bool = "((as const (Array Bool T)) t)";
    // The stores can overwrite every index, and the array n has no select at their indices.
    // The selects are created. Without them the final check gives up: unknown.
    // n is below a store, and that store is above the store on the constant array
    {
        std::string f = "(= (store n b x) (store " + const_bool + " (not b) leaf))";
        check(bool_arrays + "(assert (= t (node n)))\n(assert " + f + ")\n"
              "(check-sat)\n(eval (and (= t (node n)) " + f + "))\n", "sat\ntrue\n");
    }
    // n is above the stores
    check(bool_arrays +
          "(assert (= k (store " + const_bool + " false leaf)))\n"
          "(assert (= n (store k true leaf)))\n"
          "(assert (= t (node n)))\n"
          "(check-sat)\n(eval (= t (node n)))\n", "sat\ntrue\n");
    // The array n is connected to a constant array in the second check only. The occurs
    // check keeps the arrays that are not connected to a constant array, for one final check.
    check(arrays +
          "(assert (= t (node n)))\n"
          "(push)\n(check-sat)\n(pop)\n"
          "(push)\n"
          "(assert (= (store n #b00 x) (store (store " + const_t + " #b01 leaf) #b10 leaf)))\n"
          "(check-sat)\n(pop)\n"
          "(check-sat)\n", "sat\nunsat\nsat\n");
    // The datatype solver asks for the second level of the final check itself: with this
    // arithmetic solver no other theory has one.
    {
        scoped_global_option arith("smt.arith.solver", "2");
        check(arrays +
              "(assert (= t (node n)))\n"
              "(assert (= (store n #b00 x) (store (store " + const_t + " #b01 leaf) #b10 leaf)))\n"
              "(check-sat)\n", "unsat\n");
        check(cases[0].decls + "(assert " + cases[0].eq + ")\n(check-sat)\n(eval " + cases[0].eq + ")\n", "sat\ntrue\n");
    }

    // Unsat cores. The conflict depends on the equalities between the indices of the stores.
    // With p the stores overwrite three indices. q and r alone have a model.
    {
        std::string response = eval(
            "(set-option :produce-unsat-cores true)\n" + bv2 +
            "(declare-const p Bool)\n(declare-const q Bool)\n(declare-const r Bool)\n"
            "(assert (=> p (= i j)))\n(assert (=> q (= i #b11)))\n(assert (=> r (= j #b10)))\n"
            "(assert " + stores("(_ BitVec 2)", { "#b00", "#b01", "i", "j" }) + ")\n"
            "(check-sat-assuming (p))\n(get-unsat-core)\n"
            "(check-sat-assuming (q r))\n"
            "(check-sat-assuming (q r p))\n(get-unsat-core)\n");
        std::vector<std::string> out = lines(response);
        bool ok = out.size() == 5 && out[0] == "unsat" && out[2] == "sat" && out[3] == "unsat" &&
            core_names(out[1]) == std::vector<std::string>({ "p" });
        if (ok) {
            std::vector<std::string> core = core_names(out[4]);
            ok = std::find(core.begin(), core.end(), "p") != core.end();
        }
        if (!ok)
            std::cout << "response:\n" << response << "\n";
        ENSURE(ok);
    }
    // i = j is needed, the bounds of j and l are not
    {
        std::string response = eval(
            "(set-option :produce-unsat-cores true)\n" + bv2 +
            "(assert (! " + stores("(_ BitVec 2)", { "#b00", "i", "j", "l" }) + " :named a1))\n"
            "(assert (! (= i j) :named a2))\n"
            "(assert (! (bvult l #b11) :named a3))\n"
            "(assert (! (= j #b01) :named a4))\n"
            "(check-sat)\n(get-unsat-core)\n");
        std::vector<std::string> out = lines(response);
        bool ok = out.size() == 2 && out[0] == "unsat" && core_names(out[1]) == std::vector<std::string>({ "a1", "a2" });
        if (!ok)
            std::cout << "response:\n" << response << "\n";
        ENSURE(ok);
    }

    // An uninterpreted index sort: it is not known whether the store overwrites every index.
    // There is a model, where the sort has one element; the answer is unknown.
    {
        std::string response = eval(
            "(declare-sort U 0)\n"
            "(declare-datatype T ((leaf) (node (c (Array U T)))))\n"
            "(declare-const t T)\n(declare-const u U)\n"
            "(assert (= t (node (store ((as const (Array U T)) t) u leaf))))\n"
            "(check-sat)\n(get-info :reason-unknown)\n");
        bool ok = response.find("unknown\n") == 0 && response.find("(incomplete (theory datatype))") != std::string::npos;
        if (!ok)
            std::cout << "response:\n" << response << "\n";
        ENSURE(ok);
    }
}

void tst_model_retrieval()
{          
    memory::initialize(0);
    test_array_datatype_model();
    test_irrelevant_datatype_value();
    test_fresh_datatype_value_old_arith("Int", "0");
    test_fresh_datatype_value_old_arith("Real", "0.0");
    test_array_default_in_datatype();
    test_array_default_occurs_check();
    smt_params params;
    params.m_model = true;


    ast_manager m;
    reg_decl_plugins(m);

    family_id array_fid = m.mk_family_id(symbol("array"));
    array_util au(m);
    
    // arr_s and select_fn creation copy-pasted from z3.cpp

    parameter sparams[2]  = { parameter(to_sort(m.mk_bool_sort())), parameter(to_sort(m.mk_bool_sort())) };
    sort_ref arr_s(m.mk_sort(array_fid, ARRAY_SORT, 2, sparams), m);

    sort * domain2[2] = {arr_s, m.mk_bool_sort()};
    func_decl_ref select_fn(
        m.mk_func_decl(array_fid, OP_SELECT, 2, arr_s->get_parameters(), 2, domain2), m);


    app_ref a1(m.mk_const(symbol("a1"), arr_s), m);
    app_ref a2(m.mk_const(symbol("a2"), arr_s), m);

    // (= true (select a1 true))
    app_ref fml(m.mk_eq(m.mk_true(),
        m.mk_app(select_fn.get(), a1, m.mk_true())), m);

    smt::context ctx(m, params);
    ctx.assert_expr(fml);
    lbool check_result = ctx.check();
    std::cout<<((check_result==l_true) ? "satisfiable" : 
                (check_result==l_false) ? "unsatisfiable" : "unknown")<<"\n";
    ref<model> model;
    ctx.get_model(model);
    model_v2_pp(std::cout, *model, false);
    expr_ref a1_val(model->get_const_interp(a1->get_decl()), m);

    app_ref fml2(m.mk_eq(a2, a1_val), m);
    ctx.assert_expr(fml2);
    std::cout<<"--------------------------\n";
    ctx.display(std::cout);
    std::cout<<"--------------------------\n";
    check_result = ctx.check();
    ctx.display(std::cout);
    std::cout<<"--------------------------\n";
    std::cout<<((check_result==l_true) ? "satisfiable" : 
                (check_result==l_false) ? "unsatisfiable" : "unknown")<<"\n";
}
