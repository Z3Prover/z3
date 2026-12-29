#include <string>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <vector>
#include <iostream>
#include <sstream>
#include "util/debug.h"
#include "util/error_codes.h"
#include "cmd_context/tptp_frontend.h"

struct tptp_case {
    char const* name;
    char const* input;
    char const* expected_status;
};

static unsigned run_tptp(char const* input, std::string& out, std::string& err) {
    std::streambuf* old_out = std::cout.rdbuf();
    std::streambuf* old_err = std::cerr.rdbuf();
    std::ostringstream out_buf;
    std::ostringstream err_buf;
    std::cout.rdbuf(out_buf.rdbuf());
    std::cerr.rdbuf(err_buf.rdbuf());
    unsigned code = read_tptp_string(input);
    std::cout.rdbuf(old_out);
    std::cerr.rdbuf(old_err);
    out = out_buf.str();
    err = err_buf.str();
    return code;
}

static std::string run_tptp(char const* input) {
    std::string out, err;
    unsigned code = run_tptp(input, out, err);
    ENSURE(code == 0);
    return out;
}

extern bool g_display_statistics;
extern bool g_display_model;

static void tst_tptp_include() {
    namespace fs = std::filesystem;
    struct test_files {
        fs::path dir;
        test_files() {
            auto stamp = std::chrono::steady_clock::now().time_since_epoch().count();
            for (unsigned i = 0; ; ++i) {
                dir = fs::current_path() / ("tptp-test-" + std::to_string(stamp) + "-" + std::to_string(i));
                if (fs::create_directory(dir))
                    break;
            }
        }
        ~test_files() {
            std::error_code ec;
            fs::remove_all(dir, ec);
        }
        void write(char const* name, char const* contents) {
            std::ofstream file(dir / name);
            file << contents;
            ENSURE(file.good());
        }
        std::string include(char const* name, char const* selection = "") {
            std::string path;
            for (char c : (dir / name).generic_string()) {
                if (c == '\\' || c == '\'')
                    path += '\\';
                path += c;
            }
            return "include('" + path + "'" + selection + ").\n";
        }
    } files;

    files.write("axioms.ax",
R"(fof(positive,axiom,p).
cnf(negative,axiom,~p).
fof('quoted name',axiom,q).
fof(123,axiom,~q).)");
    files.write("unsupported.ax",
R"(fof(keep,axiom,p).
fof(unselected_conjecture,conjecture,$false).
tff(unsupported,axiom,$less(1/0,1)).
thf(modal,logic,$modal == [$modalities == $modal_system_S5]).)");
    files.write("types.ax",
R"(tff(p_type,type,p: $int > $o).
tff(n_type,type,n: $int).
tff(positive,axiom,p(1)).
tff(negative,axiom,~p(1)).)");
    files.write("issue.ax",
R"(fof(positive,axiom,p).
fof(other,axiom,q).)");
    files.write("annotated.ax",
R"(% Status : Unsatisfiable
fof(positive,axiom,p).
fof(negative,axiom,~p).)");

    auto check = [&](std::string const& input, char const* status) {
        std::string out, err;
        ENSURE(run_tptp(input.c_str(), out, err) == 0);
        ENSURE(err.empty());
        ENSURE(out.find(status) != std::string::npos);
        ENSURE(out.find("BUG") == std::string::npos);
    };
    check(files.include("axioms.ax", ",[positive]"), "% SZS status Satisfiable");
    check(files.include("axioms.ax", ",[]") + "fof(local,axiom,$true).",
          "% SZS status Satisfiable");
    check(files.include("axioms.ax"), "% SZS status Unsatisfiable");
    check(files.include("axioms.ax", ",all"), "% SZS status Unsatisfiable");
    check(files.include("annotated.ax", ",[positive]"), "% SZS status Satisfiable");
    check(files.include("annotated.ax", ",[]"), "% SZS status Satisfiable");
    check(files.include("annotated.ax"), "% SZS status Unsatisfiable");
    check(files.include("axioms.ax", ",[positive]") + files.include("axioms.ax", ",[negative]"),
          "% SZS status Unsatisfiable");
    check(files.include("axioms.ax", ",[]") + files.include("axioms.ax"),
          "% SZS status Unsatisfiable");
    check(files.include("axioms.ax", ",['quoted name',123]"), "% SZS status Unsatisfiable");
    check(files.include("unsupported.ax", ",[keep]"), "% SZS status Satisfiable");
    check(files.include("unsupported.ax", ",[]"), "% SZS status Satisfiable");
    check(files.include("types.ax", ",[positive]") + "tff(local,axiom,~p(1)).",
          "% SZS status Unsatisfiable");
    check(files.include("types.ax", ",[]") + "tff(local,axiom,p(1)).",
          "% SZS status Satisfiable");
    check(files.include("types.ax", ",[]") + "tff(local,conjecture,$lesseq(n,n)).",
          "% SZS status Theorem");
    check(files.include("issue.ax", ",[positive]") + "fof(goal,conjecture,q).",
          "% SZS status CounterSatisfiable");
    check(files.include("issue.ax", ",[]") + "fof(goal,conjecture,q).",
          "% SZS status CounterSatisfiable");
    check(files.include("issue.ax", ",[other]") + "fof(goal,conjecture,q).",
          "% SZS status Theorem");
    check(files.include("issue.ax") + "fof(goal,conjecture,q).",
          "% SZS status Theorem");

    files.write("nested.ax",
R"(include('axioms.ax').
include('axioms.ax',all).
include('axioms.ax',[negative]).
fof(local,axiom,$false).)");
    check(files.include("nested.ax", ",[positive]"), "% SZS status Satisfiable");
    check(files.include("nested.ax", ",[]"), "% SZS status Satisfiable");
    check(files.include("nested.ax"), "% SZS status Unsatisfiable");
    files.write("cycle.ax",
R"(include('./cycle.ax').
include('axioms.ax').
fof(local,axiom,$false).)");
    check(files.include("cycle.ax", ",[positive]"), "% SZS status Satisfiable");
    std::cout << "TPTP include selection tests passed\n";
}

void tst_tptp() {
    g_display_statistics = false;
    g_display_model = false;
    tst_tptp_include();
    std::vector<tptp_case> cases = {
        // The Skolem class witness S!0(X) of the hypothesis is no usable trigger;
        // pulling the nested uniqueness quantifier yields Skolem-free patterns.
        {"thf-skolem-witness-pulled-patterns",
R"(thf(a_type,type,a:$tType).
thf(goal,conjecture,![P:(a>$o)>$o]: ((![X:a]: ?[S:a>$o]: ((P @ S) & (S @ X) & ![Q:a>$o]: (((P @ Q) & (Q @ X)) => (Q = S)))) => (![X:a,Y:a,Z:a]: (((?[S:a>$o]: ((P @ S) & (S @ X) & (S @ Y))) & (?[S:a>$o]: ((P @ S) & (S @ Y) & (S @ Z)))) => (?[S:a>$o]: ((P @ S) & (S @ X) & (S @ Z))))))).)",
         "% SZS status Theorem"},
        // If every X lies in a unique q-class P, q is an equivalence. No single
        // Skolem-free term covers X, so the set witness P!0(X) falls back to
        // Skolem-free multi-patterns or MBQI.
        {"thf-skolem-set-witness-fallback",
R"(thf(a_type,type,a:$tType).
thf(q_type,type,q:a>a>$o).
thf(goal,conjecture,((![P:a>$o]: ((?[Z:a]: (P @ Z) & (![U:a]: ((P @ U) => ![V:a]: ((P @ V) <=> (q @ U @ V))))) => ?[Z:a]: (P @ Z)) & ![X:a]: ?[P:a>$o]: (?[Z:a]: (P @ Z) & (![U:a]: ((P @ U) => ![V:a]: ((P @ V) <=> (q @ U @ V)))) & (P @ X) & ![R:a>$o]: ((?[Z:a]: (R @ Z) & (![U:a]: ((R @ U) => ![V:a]: ((R @ V) <=> (q @ U @ V)))) & (R @ X)) => (R = P)))) => (![X:a]: (q @ X @ X) & ![X:a,Y:a]: ((q @ X @ Y) => (q @ Y @ X)) & ![X:a,Y:a,Z:a]: (((q @ X @ Y) & (q @ Y @ Z)) => (q @ X @ Z))))).)",
         "% SZS status Theorem"},
        {"agatha-butler",
R"(fof(ax1,axiom, lives(agatha)).
fof(ax2,axiom, lives(butler)).
fof(ax3,axiom, lives(charles)).
fof(ax4,axiom, ! [X] : (lives(X) => (X = agatha | X = butler | X = charles))).
fof(ax5,axiom, ! [X,Y] : (killed(X,Y) => hates(X,Y))).
fof(ax6,axiom, ! [X,Y] : (killed(X,Y) => ~ richer(X,Y))).
fof(ax7,axiom, ! [X] : (hates(agatha,X) => ~ hates(charles,X))).
fof(ax8,axiom, ! [X] : (X != butler => hates(agatha,X))).
fof(ax9,axiom, ! [X] : (~ richer(X,agatha) => hates(butler,X))).
fof(ax10,axiom, ! [X] : (hates(agatha,X) => hates(butler,X))).
fof(ax11,axiom, ! [X] : (? [Y] : ~ hates(X,Y))).
fof(ax12,axiom, agatha != butler).
fof(ax13,axiom, ? [X] : killed(X,agatha)).
fof(conj,conjecture, ~ killed(butler,agatha)).)",
         "% SZS status Theorem"},
        {"socrates-theorem",
R"(fof(a1,axiom, ! [X] : (human(X) => mortal(X))).
fof(a2,axiom, human(socrates)).
fof(c1,conjecture, mortal(socrates)).)",
         "% SZS status Theorem"},
        {"simple-sat",
R"(fof(a1,axiom, p(a)).)",
         "% SZS status Satisfiable"},
        {"fof-implicit-forall",
R"(fof(a1,axiom, p(X)).
fof(c1,conjecture, p(a)).)",
         "% SZS status Theorem"},
        {"cnf-implicit-forall",
R"(cnf(c1,axiom, p(X)).
cnf(c2,axiom, ~ p(a)).)",
         "% SZS status Unsatisfiable"},
//        {"fof-bare-constant-equality",
//  R"(fof(a1,axiom, ! [X] : (X = a)).
//fof(c1,conjecture, b = a).)",
//         "% SZS status Theorem"},
        {"tff-negative-literal",
R"(tff(c1,conjecture, $less(-2,2)).)",
         "% SZS status Theorem"},
        {"tff-rational-literal",
R"(tff(c1,conjecture, $less(1/2,2/3)).)",
         "% SZS status Theorem"},
        {"tff-type-decl-arrow",
R"(tff(p_type,type, p: $int > $o ).
tff(a1,axiom, p(1)).
tff(c1,conjecture, p(1)).)",
         "% SZS status Theorem"},
        {"tff-typed-int-quantifier",
R"(tff(c1,conjecture, ? [X: $int] : $less(12,X)).)",
         "% SZS status Theorem"},
        {"tff-lesseq-built-in",
R"(tff(c1,conjecture, $lesseq(2,2)).)",
         "% SZS status Theorem"},
        {"tff-bare-integer-equality",
R"(tff(c1,conjecture, 31 != 12).)",
         "% SZS status Theorem"},
        {"tff-decimal-literal",
R"(tff(c1,conjecture, ~ $less(-3.25,-8.69)).)",
         "% SZS status Theorem"},
        {"tff-uminus-built-in",
R"(tff(c1,conjecture, $less($uminus(2),0)).)",
         "% SZS status Theorem"},
        {"tff-let-single-binding",
R"(tff(c1,conjecture, $let(a: $int, a := 3, $less(a,4))).)",
         "% SZS status Theorem"},
        {"tff-let-multiple-bindings",
R"(tff(c1,conjecture, $let([a: $int, b: $int], [a := 1, b := 2], $less($sum(a,b),4))).)",
         "% SZS status Theorem"},
        {"tff-let-nested",
R"(tff(c1,conjecture, $let(a: $int, a := 5, $let(b: $int, b := 3, $less(b,a)))).)",
         "% SZS status Theorem"},
        // Parenthesized negation binds only the next literal, not the whole
        // disjunction: "( ~ p | q )" is "(~p) | q", not "~(p | q)". With p
        // asserted this is satisfiable (q true); the old whole-formula negation
        // made it spuriously unsatisfiable.
        {"fof-paren-negation-precedence",
R"(fof(a1,axiom, ( ~ p | q )).
fof(a2,axiom, p).)",
         "% SZS status Satisfiable"},
        // A TPTP quantifier binds tighter than the binary connectives, so
        // "! [X] : p(X) => g" is "(! [X] : p(X)) => g". With p(a), ~p(b), ~g the
        // antecedent is false, so the implication holds (Theorem). The old parse
        // "! [X] : (p(X) => g)" was false at X=a and reported CounterSatisfiable.
        {"fof-quantifier-binds-tighter-than-implies",
R"(fof(a1,axiom, p(a)).
fof(a2,axiom, ~ p(b)).
fof(a3,axiom, ~ g).
fof(c1,conjecture, ! [X] : p(X) => g).)",
         "% SZS status Theorem"},
        // Mixed Int/Real equality must use the arithmetic to_real coercion, not
        // an uninterpreted boxing function: $to_int(3.0) = 3.0 is valid because
        // to_real(3) = 3.0. Boxing severed the link and reported CounterSatisfiable.
        {"tff-int-real-equality-coercion",
R"(tff(c1,conjecture, $to_int(3.0) = 3.0).)",
         "% SZS status Theorem"},
        // Parenthesized connectives are terms when passed as THF arguments;
        // they used to fail with "expected identifier" and the goal was skipped.
        {"thf-connective-argument-and",
R"(thf(goal,conjecture,(((^ [F:$o>$o>$o] : (F @ $true @ $true)) @ (&)))).)",
         "% SZS status Theorem"},
        {"thf-connective-argument-not",
R"(thf(goal,conjecture,(~((^ [F:$o>$o,X:$o] : (F @ X)) @ (~) @ $true))).)",
         "% SZS status Theorem"},
        {"thf-connective-argument-formula",
R"(thf(goal,conjecture,(((^ [X:$o] : X) @ (~$true | $true)))).)",
         "% SZS status Theorem"},
        {"thf-polymorphic-finite-subset",
R"(thf(real_type,type,real: $tType).
thf(univ_type,type,univ: !>[A: $tType] : (A > $o)).
thf(subset_type,type,subset: !>[A: $tType] : ((A > $o) > (A > $o) > $o)).
thf(setspec_type,type,setspec: !>[A: $tType] : (A > $o > A > $o)).
thf(infinite_type,type,infinite: !>[A: $tType] : ((A > $o) > $o)).
thf(gspec_type,type,gspec: !>[A: $tType] : ((A > $o) > A > $o)).
thf(finite_type,type,finite: !>[A: $tType] : ((A > $o) > $o)).
thf(le_type,type,le: real > real > $o).
thf(nonfinite_interval,axiom,
    ! [A: real] :
      ~ (finite @ real
        @ (gspec @ real
          @ ^ [A0: real] :
            ? [A1: real] : (setspec @ real @ A0 @ (le @ A @ A1) @ A1)))).
thf(subset_univ,axiom,
    ! [A: $tType,A0: A > $o] : (subset @ A @ A0 @ (univ @ A))).
thf(finite_subset,axiom,
    ! [A: $tType,A0: A > $o,A1: A > $o] :
      (((finite @ A @ A1) & (subset @ A @ A0 @ A1))
       => (finite @ A @ A0))).
thf(infinite_def,axiom,
    ! [A: $tType,A0: A > $o] :
      ((infinite @ A @ A0) = (~ (finite @ A @ A0)))).
thf(real_infinite,conjecture,infinite @ real @ (univ @ real)).)",
         "% SZS status Theorem"},
        // Multi-patterns built from the partial applications in @ X and pow @ A
        // are more general than terms with Skolem arguments and loop E-matching;
        // tptp.curried_patterns keeps the full applications as patterns instead.
        {"thf-curried-pattern-loop",
R"(thf(in_type,type,in:$i>$i>$o).
thf(pow_type,type,pow:$i>$i).
thf(i,axiom,![A:$i,B:$i]: ((![X:$i]: ((in @ X @ B) => (in @ X @ A))) => (in @ B @ (pow @ A)))).
thf(e,axiom,![A:$i,B:$i,X:$i]: ((in @ B @ (pow @ A)) => ((in @ X @ B) => (in @ X @ A)))).
thf(goal,conjecture,![A:$i,X:$i]: ((in @ X @ (pow @ A)) => (in @ (pow @ X) @ (pow @ (pow @ A))))).)",
         "% SZS status Theorem"}
    };
    for (auto const& c : cases) {
        std::string out = run_tptp(c.input);
        std::cout << c.name << " status: " << c.expected_status << " out: " << out << "\n";
        ENSURE(out.find(c.expected_status) != std::string::npos);
    }

    std::string out, err;
    unsigned code = run_tptp("tff(c1,conjecture, $less(1/0,1)).", out, err);
    ENSURE(code == ERR_PARSER);
    ENSURE(err.find("denominator of rational literal cannot be zero") != std::string::npos);

    // SZS status cross-checking against the annotated input status.

    // Matching annotation: no BUG flag.
    {
        std::string o = run_tptp(
R"(% Status   : Unsatisfiable
cnf(c1,axiom, p(X)).
cnf(c2,axiom, ~ p(a)).)");
        ENSURE(o.find("% SZS status Unsatisfiable") != std::string::npos);
        ENSURE(o.find("BUG") == std::string::npos);
    }

    // Contradicting annotation (says Satisfiable, z3 finds Unsatisfiable): BUG.
    {
        std::string o = run_tptp(
R"(% SZS status Satisfiable
cnf(c1,axiom, p(X)).
cnf(c2,axiom, ~ p(a)).)");
        ENSURE(o.find("BUG") != std::string::npos);
        ENSURE(o.find("expected Satisfiable") != std::string::npos);
    }

    // Contradicting annotation (says Unsatisfiable, z3 finds Satisfiable): BUG.
    {
        std::string o = run_tptp(
R"(% Status   : Unsatisfiable
fof(a1,axiom, p(a)).)");
        ENSURE(o.find("BUG") != std::string::npos);
    }

    // Theorem annotation matches z3's Theorem verdict for conjectures: no BUG.
    {
        std::string o = run_tptp(
R"(% SZS status Theorem
fof(a1,axiom, ! [X] : (human(X) => mortal(X))).
fof(a2,axiom, human(socrates)).
fof(c1,conjecture, mortal(socrates)).)");
        ENSURE(o.find("% SZS status Theorem") != std::string::npos);
        ENSURE(o.find("BUG") == std::string::npos);
    }

    // Unannotated input: nothing to check, no BUG.
    {
        std::string o = run_tptp("fof(a1,axiom, p(a)).");
        ENSURE(o.find("BUG") == std::string::npos);
    }
}
