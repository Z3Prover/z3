/*++
Copyright (c) 2026 Microsoft Corporation

Module Name:

    params.cpp

Abstract:

    Tests for default (flagged) entries of params_ref, and for gparams::reset.

--*/
#include "util/params.h"
#include "util/rational.h"
#include "util/gparams.h"
#include "util/debug.h"
#include "ast/reg_decl_plugins.h"
#include "cmd_context/cmd_context.h"
#include "params/smt_params.h"
#include "parsers/smt2/smt2parser.h"
#include "api/z3.h"
#include <cstring>
#include <sstream>
#include <string>
#include <vector>

static void tst_set_default() {
    params_ref p;
    p.set_default_bool("som", true);
    ENSURE(p.contains("som") && p.is_default("som"));
    ENSURE(p.get_bool("som", false));

    // a default overwrites a default
    p.set_default_bool("som", false);
    ENSURE(p.is_default("som") && !p.get_bool("som", true));

    // a plain value overwrites a default and clears the flag
    p.set_bool("som", true);
    ENSURE(!p.is_default("som") && p.get_bool("som", false));

    // a default does not overwrite a plain value
    p.set_default_bool("som", false);
    ENSURE(!p.is_default("som") && p.get_bool("som", false));

    p.set_default_uint("max_occs", 2);
    p.set_default_double("ratio", 0.5);
    p.set_default_str("name", "abc");
    p.set_default_sym("mode", symbol("full"));
    ENSURE(p.is_default("max_occs") && p.get_uint("max_occs", 0) == 2);
    ENSURE(p.is_default("ratio") && p.get_double("ratio", 0.0) == 0.5);
    ENSURE(p.is_default("name") && strcmp(p.get_str("name", ""), "abc") == 0);
    ENSURE(p.is_default("mode") && p.get_sym("mode", symbol::null) == symbol("full"));
    ENSURE(!p.is_default("missing"));

    // removing an entry keeps the flags of the others
    p.reset("som");
    ENSURE(p.is_default("max_occs") && p.is_default("mode"));
}

static void tst_append() {
    params_ref user, author;
    user.set_bool("flat", false);
    user.set_default_bool("som", false);
    author.set_default_bool("flat", true);     // must not override the user value
    author.set_default_bool("som", true);      // overrides another default
    author.set_default_bool("hoist_mul", true); // absent: added as a default

    params_ref r = user;
    r.append(author);
    ENSURE(!r.get_bool("flat", true) && !r.is_default("flat"));
    ENSURE(r.get_bool("som", false) && r.is_default("som"));
    ENSURE(r.get_bool("hoist_mul", false) && r.is_default("hoist_mul"));

    // other direction: unflagged entries overwrite as before
    params_ref r2 = author;
    r2.append(user);
    ENSURE(!r2.get_bool("flat", true) && !r2.is_default("flat"));
    ENSURE(!r2.get_bool("som", true) && r2.is_default("som"));
    ENSURE(r2.get_bool("hoist_mul", false) && r2.is_default("hoist_mul"));

    // appending to an empty params_ref shares the entries, flags included
    params_ref r3;
    r3.append(author);
    ENSURE(r3.is_default("flat") && r3.is_default("som"));

    // copy on write keeps the flags
    params_ref r4 = author;
    r4.set_bool("other", true);
    ENSURE(r4.is_default("flat") && !r4.is_default("other"));
    ENSURE(author.is_default("flat") && !author.contains("other"));
}

static void tst_fallback() {
    params_ref local, global;
    local.set_default_bool("som", true);
    local.set_default_uint("max_occs", 2);
    local.set_bool("flat", true);
    global.set_bool("som", false);
    global.set_bool("flat", false);

    // a default yields to the fallback if the fallback has the key
    ENSURE(!local.get_bool("som", global, true));
    // ... and is used otherwise
    ENSURE(local.get_uint("max_occs", global, 7) == 2);
    // an unflagged entry wins over the fallback, as before
    ENSURE(local.get_bool("flat", global, false));
    // the getters without fallback see the default
    ENSURE(local.get_bool("som", false));
    // a fallback entry of another kind is ignored
    global.set_uint("max_occs", 3);
    ENSURE(local.get_uint("max_occs", global, 7) == 3);
    params_ref wrong_kind;
    wrong_kind.set_bool("max_occs", true);
    ENSURE(local.get_uint("max_occs", wrong_kind, 7) == 2);
}

// gparams::reset frees the names and string values of the parameters set so far.
// The names of the registered modules must survive it: after a reset, setting
// parameters (whose names and values are copied again) must not overwrite them.
static void tst_gparams_reset_keeps_modules() {
    std::ostringstream ms;
    gparams::display_modules(ms); // registers the modules
    std::vector<std::string> modules;
    std::istringstream lines(ms.str());
    for (std::string l; std::getline(lines, l); ) {
        std::string const tag = "[module] ";
        ENSURE(l.compare(0, tag.size(), tag) == 0);
        modules.push_back(l.substr(tag.size(), l.find(',') == std::string::npos ? std::string::npos : l.find(',') - tag.size()));
    }
    ENSURE(modules.size() > 5);
    gparams::set("smt.random_seed", "3");
    gparams::reset();
    bool ok = true;
    // new copies of module names and string values, in the freed memory
    try {
        gparams::set("rewriter.flat", "false");
        gparams::set("smt.qi.cost", std::string(200, 'x').c_str());
        gparams::set("smt.mbqi.id", std::string(200, 'y').c_str());
        gparams::set("sat.random_seed", "5");
        ok = gparams::get_value("rewriter.flat") == "false" && gparams::get_value("sat.random_seed") == "5";
    }
    catch (z3_exception & ex) {
        std::cerr << "set after reset: " << ex.what() << "\n";
        ok = false;
    }
    for (std::string const & mod : modules) {
        try {
            std::ostringstream out;
            gparams::display_module(out, mod.c_str());
        }
        catch (z3_exception & ex) {
            std::cerr << "module " << mod << " after reset: " << ex.what() << "\n";
            ok = false;
        }
    }
    gparams::reset();
    ENSURE(ok);
}

// copy_entry copies an entry as it is: value, kind and default flag.
static void tst_copy_entry() {
    params_ref src, dst;
    src.set_default_bool("flat", true);
    src.set_uint("max_occs", 3);
    src.set_rat("ratio", rational(5, 2));
    dst.set_bool("other", true);
    dst.copy_entry(src, symbol("flat"));
    dst.copy_entry(src, symbol("max_occs"));
    dst.copy_entry(src, symbol("ratio"));
    dst.copy_entry(src, symbol("missing"));
    ENSURE(dst.is_default("flat") && dst.get_bool("flat", false));
    ENSURE(!dst.is_default("max_occs") && dst.get_uint("max_occs", 0) == 3);
    ENSURE(!dst.is_default("ratio") && dst.get_rat("ratio", rational(0)) == rational(5, 2));
    ENSURE(!dst.contains("missing"));
    ENSURE(dst.size() == 4 && dst.get_key(1) == symbol("flat") && dst.get_key(3) == symbol("ratio"));
    // a copied default yields to a later user value, as in src
    params_ref user;
    user.set_bool("flat", false);
    dst.append(user);
    ENSURE(!dst.get_bool("flat", true));
    // set_entry sets an unflagged entry
    params_ref e;
    e.set_entry(symbol("flat"), src, symbol("flat"));
    ENSURE(!e.is_default("flat"));
    // src is not changed
    ENSURE(src.is_default("flat") && src.size() == 3);
}

// set-option in a cmd_context updates global parameters only while the context lives (see #12466).
static void tst_cmd_context_restores_gparams() {
    gparams::reset();
    gparams::set("smt.random_seed", "7");
    {
        ast_manager m;
        reg_decl_plugins(m);
        cmd_context cmd(false, &m);
        std::istringstream is(
            "(set-option :sat.euf true)"
            "(set-option :tactic.default_tactic smt)"
            "(set-option :smt.random_seed 9)"
            "(set-option :smt.random-seed 11)"
            "(set-option :sat.restart.margin 1.1234567890123)");
        ENSURE(parse_smt2_commands(cmd, is));
        ENSURE(gparams::get_value("sat.euf") == "true");
        ENSURE(gparams::get_value("smt.random_seed") == "11");
        // a parameter the context set before is restored exactly by a nested context
        {
            cmd_context inner(false, &m);
            std::istringstream is2("(set-option :sat.restart.margin 2.0)");
            ENSURE(parse_smt2_commands(inner, is2));
        }
        std::string value;
        ENSURE(gparams::get_explicit_value("sat.restart.margin", value));
        ENSURE(std::stod(value) == 1.1234567890123);
    }
    std::string value;
    // parameters that were not set before are unset again, not set to their defaults
    ENSURE(!gparams::get_explicit_value("sat.euf", value));
    ENSURE(!gparams::get_explicit_value("tactic.default_tactic", value));
    ENSURE(!gparams::get_explicit_value("sat.restart.margin", value));
    ENSURE(gparams::get_explicit_value("smt.random_seed", value) && value == "7");
    // the same applies to the command context of Z3_eval_smtlib2_string
    Z3_context ctx = Z3_mk_context(nullptr);
    Z3_eval_smtlib2_string(ctx, "(set-option :sat.euf true)");
    ENSURE(gparams::get_value("sat.euf") == "true");
    Z3_del_context(ctx);
    ENSURE(!gparams::get_explicit_value("sat.euf", value));
    // options set by parsing into a solver keep applying after parsing
    ctx = Z3_mk_context(nullptr);
    Z3_ast_vector v = Z3_parse_smtlib2_string(ctx, "(set-option :sat.euf true)", 0, nullptr, nullptr, 0, nullptr, nullptr);
    ENSURE(v != nullptr);
    ENSURE(gparams::get_value("sat.euf") == "true");
    Z3_del_context(ctx);
    gparams::reset();
}

static void tst_macro_finder_stays_enabled() {
    params_ref p;
    p.set_bool("macro_finder", false);
    smt_params params(p);
    ENSURE(!params.m_macro_finder);

    p.set_bool("macro_finder", true);
    params.updt_params(p);
    ENSURE(params.m_macro_finder);

    p.set_bool("macro_finder", false);
    params.updt_params(p);
    ENSURE(params.m_macro_finder);
}

void tst_params() {
    tst_set_default();
    tst_append();
    tst_fallback();
    tst_copy_entry();
    tst_gparams_reset_keeps_modules();
    tst_cmd_context_restores_gparams();
    tst_macro_finder_stays_enabled();
}
