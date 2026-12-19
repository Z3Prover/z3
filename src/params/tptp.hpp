/*++
Copyright (c) 2024 Microsoft Corporation

Module Name:

    tptp.hpp

Abstract:

    Parameters for the 'tptp' module.

--*/
#pragma once

#include "util/params.h"
#include "util/gparams.h"

#define TPTP_LIST(UINT_, BOOL_, DOUBLE_, STRING_, SYMBOL_) \
  SYMBOL_(root,                   "root",                   "",     "root directory for resolving TPTP include() axiom paths (replaces the TPTP environment variable)") \
  SYMBOL_(dump_smt2,              "dump_smt2",              "",     "if non-empty, file path to dump the parsed TPTP goal as an SMT-LIB2 benchmark (replaces the Z3_TPTP_DUMP_SMT2 environment variable)") \
  BOOL_  (unfold_lambda_macros,   "unfold_lambda_macros",   true,   "pre-process the goal by unfolding constants that are defined as lambda terms (shallow embeddings of higher-order/modal operators), inlining and beta-reducing their occurrences") \
  BOOL_  (leibniz_instantiation,  "leibniz_instantiation",  false,  "pre-process the goal by synthesizing and adding Leibniz-equality style instantiations of universally quantified predicate variables applied to distinct argument terms") \
  BOOL_  (equational_overlaps,    "equational_overlaps",    true,   "add bounded consequences of overlapping universal equations in small higher-order goals") \
  BOOL_  (bounded_overlaps,       "bounded_overlaps",       true,   "only keep equational overlap consequences that are no larger than the larger premise") \
  BOOL_  (lambda_witnesses,        "lambda_witnesses",       true,   "simplify TPTP formulas using lambda witnesses, including equality as a reflexive relation") \
  BOOL_  (choice,                  "choice",                 true,   "assume the axiom of choice, as TPTP's primary THF status does; enables rewrites that reverse Skolemization of function variables") \
  BOOL_  (function_witnesses,      "function_witnesses",     true,   "instantiate top-level universals over function sorts with Skolem function witnesses of top-level existentials of the same sort") \
  BOOL_  (leibniz_variables,       "leibniz_variables",      true,   "instantiate a universal predicate variable P applied to a universally bound variable with the Leibniz witnesses (fun z => z != w) or (fun z => z = w) for a fresh universal w") \
  BOOL_  (curried_patterns,        "curried_patterns",       true,   "do not decompose curried applications into looping multi-patterns of partial applications (sets pi.curried_patterns)") \
  BOOL_  (uncurry,                 "uncurry",                true,   "replace uninterpreted constants of function sort that occur only fully applied by first-order function symbols, after Skolemizing function variables of effectively existential quantifiers that occur only fully applied") \
  BOOL_  (narrowing,               "narrowing",              true,   "find witnesses of existential equational goals by bounded narrowing with the universal equations") \
  BOOL_  (injectivity,             "injectivity",            true,   "add a fresh left inverse for each closed function asserted to be injective, as in Vampire's injectivity rule") \
  BOOL_  (unification_witnesses,   "unification_witnesses",  true,   "instantiate a function variable F in exists F. F ss = t goals (or forall F. F ss != t axioms) with closed arguments by higher-order unification with projection and imitation") \
  BOOL_  (lift_lambdas,            "lift_lambdas",           true,   "replace predicate lambdas whose bodies need Skolem witnesses by fresh functions of their free variables, defined by two implications, so the quantifiers are Skolemized and instantiated during preprocessing") \
  BOOL_  (goal_induction,          "goal_induction",         true,   "instantiate induction rules over sets or predicates with the property {y | not F[c := y]} abstracted from a small closed formula F about a constant c, and rules forall V. not premises or V[t] concluding at a closed goal term t with {y | not F[t := y]}") \
  BOOL_  (diagonal_witnesses,      "diagonal_witnesses",     true,   "instantiate F in forall F. exists X. G X = F (a surjection onto functions) with Cantor's diagonal lambda x. d (G x x) for d = not or a function without fixed points") \
  BOOL_  (extremal_instances,      "extremal_instances",     true,   "instantiate set variables of axioms with the empty and full set when this removes a quantifier under a lambda, and retraction axioms forall x. s[x] = x whose left side has a lambda over x with goal constants, and surjections forall y. exists x. y = h(t) with goal constants c and h(c)") \
  BOOL_  (singleton_sorts,         "singleton_sorts",        true,   "when an axiom forall x y : S. x = y or forall x : S. x = t holds, replace every term of sort S, or of a function sort into S, by one constant") \
  BOOL_  (lambda_instances,        "lambda_instances",       true,   "instantiate predicate quantifiers at effectively universal positions in place with small lambdas of the same formula whose free variables are bound around them, and with complements of predicates bound around them that become Skolem constants, and with the witness sets lambda x. B of closed formulas exists x. B")

Z3_DEFINE_MODULE_PARAMS(tptp, "tptp", TPTP_LIST, "TPTP frontend parameters");

#undef TPTP_LIST
