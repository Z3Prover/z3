############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Native certificate validation and Lean source reconstruction tests.
############################################
import copy
from collections import Counter
import io
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import z3

_EXAMPLES = Path(__file__).resolve().parent
sys.path.insert(0, str(_EXAMPLES))
import proof_certificate
import proof_preprocessing
import proof_to_lean


LITERAL = "(declare-const p Bool)(assert p)(assert (not p))"
CLAUSE = """\
(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)
(assert (or p q r))(assert (not p))(assert (not q))(assert (not r))
"""
REWRITE = """\
(declare-const p Bool)(declare-const q Bool)
(assert (or p q))(assert (=> p q))(assert (not q))
"""
CONJUNCTION = """\
(declare-const p Bool)(declare-const q Bool)
(assert (and p q))(assert (not p))
"""
STRUCTURAL = """\
(declare-const p Bool)(declare-const q Bool)
(assert (not (or (not p) q)))(assert (not (and p (not q))))
"""
BRANCHING = """\
(declare-const p Bool)(declare-const q Bool)
(assert (or p q))(assert (or (not p) q))
(assert (or p (not q)))(assert (or (not p) (not q)))
"""
XOR = """\
(declare-const p Bool)(declare-const q Bool)
(assert (xor p q))(assert p)(assert q)
"""
NESTED = """\
(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)
(assert (or (and p q) r))(assert (not p))(assert (not r))
"""
# Z3 accepts a one-argument xor and reads it as its argument (the legacy
# core records the rewrite (= (xor p) p)); here under a binary xor, a
# negation, and as a whole assertion.
UNARY_XOR = """\
(declare-const p Bool)(declare-const q Bool)
(assert (xor (xor p) (xor q)))(assert (not (xor (not p))))(assert (xor q))
"""
# Verbatim copies of the documented inputs in Z3Prover/z3test under
# regressions/proofs/lean/, so the tests need no z3test checkout.
Z3TEST_LEAN_INPUTS = {
    "unit_resolution": """\
(set-option :produce-proofs true)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (or p q r))
(assert (not p))
(assert (not q))
(assert (not r))
(check-sat)
(get-proof)
""",
    "boolean_rewrite": """\
; The native refutation uses implication rewrites and modus ponens.
(set-option :produce-proofs true)
(declare-const p Bool)
(declare-const q Bool)
(assert (or p q))
(assert (=> p q))
(assert (not q))
(check-sat)
(get-proof)
""",
    "boolean_structural": """\
; The native refutation also uses trans, monotonicity, and not-or-elim.
(set-option :produce-proofs true)
(declare-const p Bool)
(declare-const q Bool)
(assert (not (or (not p) q)))
(assert (not (and p (not q))))
(check-sat)
(get-proof)
""",
    "boolean_branching": """\
; The native refutation learns a clause by discharging a temporary hypothesis.
(set-option :produce-proofs true)
(declare-const p Bool)
(declare-const q Bool)
(assert (or p q))
(assert (or (not p) q))
(assert (or p (not q)))
(assert (or (not p) (not q)))
(check-sat)
(get-proof)
""",
    "boolean_def_axiom": """\
; A native Boolean gate clause connects XOR rewriting to unit resolution.
(set-option :produce-proofs true)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(declare-const s Bool)
(assert (xor p q))
(assert (or p r))
(assert (or p (not r)))
(assert (or q s))
(assert (or q (not s)))
(check-sat)
(get-proof)
""",
    "boolean_solve_eqs": """\
; The equality is essential; eliminating p leaves four clauses requiring search.
(set-option :produce-proofs true)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (= p q))
(assert (or p r))
(assert (or p (not r)))
(assert (or (not q) r))
(assert (or (not q) (not r)))
(check-sat)
(get-proof)
""",
}
# Verbatim copies of z3test regressions/smt2 inputs whose only obstacle was
# their front matter: options that configure output, models, or search, a
# tactic in check-sat-using, a named assertion, and an output query. The
# exporter ignores those and certifies the assertions. 3434 also states a
# one-argument xor.
CONFIGURED_INPUTS = {
    "3434": """\
(assert (xor false))
(check-sat-using aig)
""",
    "3220": """\
(set-option :sat.local_search true)
(set-option :model_validate true)
(declare-fun a () Bool)
(declare-fun b () Bool)
(assert (and (xor a b) a b))
(check-sat)
""",
    "z3.4": """\
; Copyright (c) 2015 Microsoft Corporation
(set-option :auto-config true)
(set-option :produce-models true)

(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(define-fun conjecture () Bool
	(=> (and (=> p q) (=> q r))
		(=> p r)))
(assert (not conjecture))
(check-sat)""",
    "z3.5": """\

; Copyright (c) 2015 Microsoft Corporation
(set-option :auto-config true)
(set-option :produce-models true)

(declare-const a Bool)
(declare-const b Bool)
(define-fun demorgan () Bool
    (= (and a b) (not (or (not a) (not b)))))
(assert (not demorgan))
(check-sat)""",
    "core": """\

; Copyright (c) 2015 Microsoft Corporation

(set-logic QF_LRA)
(set-option :auto-config true)
(set-option :produce-unsat-cores true)

(assert (! (= 1 0) :named a))

(check-sat)
(get-unsat-core)
""",
    "strategy-par-or-2": """\
;; Copyright (c) 2016 Microsoft Corporation

(set-info :source |Written by D. B. Staple for GitHub issue #625.|)
(set-info :status unsat)

(declare-fun x () Int)
(declare-fun y () Int)
(assert (= y (abs x)))
(assert (distinct y (abs x)))
(check-sat-using (par-or
    smt smt smt smt smt
    smt smt smt smt smt
    smt smt smt smt smt
))
""",
}
# Incremental z3test regressions kept verbatim (regressions/smt2; unsatcore
# without the trailing blanks of two comment lines), with the zero-based
# index of the unsat query the tests certify: push and pop with scoped
# declarations, several check-sat queries, Z3's check-sat with assumption
# literals (defined symbols included), a BitVec constant declared in a scope
# the certified query does not see, and an unused one.
INCREMENTAL_INPUTS = {
    "incsat": ("""\

; Copyright (c) 2015 Microsoft Corporation
; test that incremental SAT solver works for QF_BV
(set-logic QF_BV)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)

(assert (or p q))
(check-sat)
(assert (or (not p) (not q)))
(check-sat)
(push)
(assert p)
(assert q)
(check-sat)
(pop)
(check-sat)

(declare-const x (_ BitVec 10))
(declare-const y (_ BitVec 10))
(declare-const z (_ BitVec 10))

(push)
(assert (not (= (bvor x y) (bvor y z))))
(check-sat)
(pop)""", 2),
    "t143": ("""\

; Copyright (c) 2015 Microsoft Corporation

(set-option :produce-models true)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(define-fun pOqOr () Bool (or p q r))
(define-fun np () Bool (not p))
(define-fun nq () Bool (not q))
(define-fun nr () Bool (not r))
(assert pOqOr)
(check-sat np)
(assert np)
(check-sat nq nr)""", 1),
    "3632": ("""\
(set-logic QF_BV)
(set-option :model_validate true)
(set-option :sat.local_search true)
(declare-const v0 Bool)
(declare-const v1 Bool)
(declare-const v2 Bool)
(declare-const v4 Bool)
(declare-const v5 Bool)
(declare-const v6 Bool)
(declare-const v7 Bool)
(declare-const v8 Bool)
(declare-const v9 Bool)
(declare-const v10 Bool)
(declare-const v11 Bool)
(declare-const v12 Bool)
(declare-const v13 Bool)
(declare-const v14 Bool)
(declare-const v15 Bool)
(declare-const v16 Bool)
(declare-const v17 Bool)
(declare-const bv_20-0 (_ BitVec 20))
(declare-const v18 Bool)
(assert (and v16 v5 v17 v4 v1 v15 v16 v9 v18))
(declare-const v20 Bool)
(push 1)
(declare-const v24 Bool)
(assert (= v14 v9 (=> v18 v24) (and v5 v7 v4 v7 (and v16 v5 v17 v4 v1 v15 v16 v9 v18) v0 v2 v8 v20) (and v7 (distinct v16 v11 v17 v6 v7 v2 v14 v16 v5) v18 v1 v14 v10 v4)))
;(push 1)
(check-sat)""", 0),
    "3732": ("""\
(declare-sort a)
(declare-fun b (a a) a)
(declare-fun c () a)
(declare-fun d () a)
(declare-fun e () a)
(declare-fun f () a)
(assert (= e d (b e c) f))
(assert (distinct f (b d c)))
(check-sat)
(check-sat-using (then qffd smt))""", 1),
    "unsatcore": ("""\

; Copyright (c) 2015 Microsoft Corporation
(set-option :produce-unsat-cores true)
(set-option :produce-models false)

(declare-const start25 Bool)
(declare-const bf07 Bool)
(declare-const bf19 Bool)
(declare-const lt06 Int)
(declare-const ef08 Int)
(declare-const ef110 Int)

(declare-fun whileM4 (Int) Int)

(assert start25)
(assert (=> start25 (distinct lt06 1)))
(assert (=> start25 (= lt06 (whileM4 0))))
(assert (=> (not bf07) (= ef08 0)))
(assert (=> bf07 (= ef08 (whileM4 (+ 0 1)))))
(assert (=> start25 (not (< (whileM4 0) 1))))
(assert (=> start25 (= (whileM4 0) ef08)))
(assert (=> start25 (and (=> bf07 (< 0 1)) (=> (< 0 1) bf07))))
(assert (=> (not bf19) (= ef110 (+ 0 1))))
(assert (=> bf19 (= ef110 (whileM4 (+ (+ 0 1) 1)))))
(assert (=> bf07 (not (< (whileM4 (+ 0 1)) 1))))
(assert (=> bf07 (= (whileM4 (+ 0 1)) ef110)))
(assert (=> bf07 (and (=> bf19 (< (+ 0 1) 1)) (=> (< (+ 0 1) 1) bf19))))

; (push)
(check-sat (not bf19))
; (pop)

(check-sat)
""", 0),
}
# z3test regressions/smt2 inputs (blank lines and trailing blanks trimmed)
# that the frontend rejected for commands that only print (simplify, apply),
# the :trace or :global-decls false options, or commands after exit, with
# the index of the unsat query the tests certify. abs is a single query
# inside a scope; t119 has no check-sat, so its query is the final state
# after two resets, with apply commands in between; 3570 states a unary +
# and a chained < over an Int numeral in a Real term; z3.29's second query
# is the unsat one, and its last assertion uses a declaration popped with
# its scope (Z3 reports an error and goes on). "output_commands" is not
# from z3test: every other command that only prints, define-const, and
# commands after exit that do not even parse.
OUTPUT_COMMAND_INPUTS = {
    "abs": ("""\
; Copyright (c) 2015 Microsoft Corporation
(declare-const a Int)
(declare-const b Int)
(simplify (abs a))
(push)
(assert (< (abs a) 0))
(check-sat)
""", 0),
    "t119": ("""\
; Copyright (c) 2015 Microsoft Corporation
(declare-const a Real)
(declare-const b Real)
(declare-const c Real)
(set-option :produce-models true)
(assert (= (+ (* 2.0 a) (* 3.0 b) (* 2.0 c)) 10.0))
(assert (>= c a))
(assert (>= c b))
(apply (and-then simplify solve-eqs) :print-model-converter false)
(assert (= (+ c b) 0.0))
(apply (and-then simplify solve-eqs) :print-model-converter false)
(apply (and-then simplify (! solve-eqs :theory-solver false)) :print-model-converter false)
(reset)
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(set-option :produce-models true)
(assert (= (+ (* 2 a) (* 3 b) (* 2 c)) 10))
(assert (>= c a))
(assert (>= c b))
(apply (and-then simplify solve-eqs) :print-model-converter false)
(assert (= (+ c b a) 1))
(apply (and-then simplify solve-eqs) :print-model-converter false)
(reset)
(declare-const a Int)
(declare-const b Int)
(declare-fun f (Int) Int)
(set-option :produce-models true)
(assert (= (+ a (f a)) 20))
(apply (and-then simplify solve-eqs) :print-model-converter false)
(assert (= (+ a (f a) b) 20))
(assert (>= b 10))
(apply (and-then simplify solve-eqs) :print-model-converter false)
""", 0),
    "3570": ("""\
(set-option :trace true)
(declare-fun a () Real)
(assert (< (+ a) 8 a))
(check-sat-using qfnia)
""", 0),
    "z3.29": ("""\
; Copyright (c) 2015 Microsoft Corporation
(set-option :auto-config true)
(set-option :produce-models true)
(set-option :global-decls false) ;; tests are executed using SMTLIB2_COMPLIANT=false
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(push)
(assert (= (+ x y) 10))
(assert (= (+ x (* 2 y)) 20))
(check-sat)
(pop) ; remove the two assertions
(push)
(assert (= (+ (* 3 x) y) 10))
(assert (= (+ (* 2 x) (* 2 y)) 21))
(check-sat)
(declare-const p Bool)
(pop)
(assert p) ; error, since declaration of p was removed from the stack
""", 1),
    "output_commands": ("""\
(set-option :global-declarations false)
(set-option :trace_file_name "z3.log")
(declare-const x Int)
(define-const y Int (+ x 1))
(display y)
(get-assertions)
(push)
(assert (< y x))
(check-sat)
(get-value (x y))
(eval y)
(pop)
(exit)
(assert (= x y)) (unbalanced "string
""", 0),
}
# Scripts with optimization commands, with the index of the unsat query the
# tests certify: z3test regressions/smt2 3402 and 3524 (blank lines and
# trailing blanks trimmed), QF_LIA fuzzer inputs with assert-soft that the
# frontend rejected; 3524 also folds distincts of 8 and 13 Booleans, false
# by pigeonhole, inside a rewrite, which Lean's grind could not prove
# (_boolean_distinct_facts). "objectives" is not from z3test: minimize,
# maximize, weighted soft assertions with an id, get-objectives, and the
# opt.* options, with the unsat query inside a scope.
OPTIMIZATION_INPUTS = {
    "3402": ("""\
(set-option :model_validate true)
(set-option :model true)
(declare-const v0 Bool)
(declare-const v1 Bool)
(declare-const v2 Bool)
(declare-const i1 Int)
(declare-const i2 Int)
(declare-const i5 Int)
(declare-const i6 Int)
(declare-const i7 Int)
(declare-const i12 Int)
(declare-const v3 Bool)
(declare-const v4 Bool)
(declare-const i16 Int)
(declare-const v5 Bool)
(declare-const v6 Bool)
(declare-const v7 Bool)
(declare-const v8 Bool)
(declare-const i17 Int)
(declare-const v9 Bool)
(declare-const i18 Int)
(assert (or v9 (= 48 i1) (distinct i5 i2)))
(assert-soft (or v9 v1 (and (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) v3 v4 v5 (>= i1 87) (=> (< 93 646) v6) v5 (=> (< 93 646) v6) (distinct i5 i2))))
(assert (or (distinct i5 i2) (distinct i5 i2) v9))
(assert (or (= 48 i1) (>= i1 87) (distinct i5 i2)))
(assert-soft (or (distinct i5 i2) v9 (>= i1 87)))
(assert (or v6 (distinct i5 i2) (distinct i5 i2)))
(assert (or (distinct i5 i2) v5 (distinct i5 i2)))
(assert (or (>= i1 87) v5 v5))
(assert (or (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) (= 48 i1) (and (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) v3 v4 v5 (>= i1 87) (=> (< 93 646) v6) v5 (=> (< 93 646) v6) (distinct i5 i2))))
(assert-soft (or v6 (distinct i5 i2) (= 48 i1)))
(assert (or v1 v9 (distinct i5 i2)))
(assert-soft (or v1 v5 v9))
(assert (or (distinct i5 i2) (distinct i5 i2) (= 48 i1)))
(assert-soft (or (>= i1 87) (>= i1 87) v1))
(assert (or v9 (and (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) v3 v4 v5 (>= i1 87) (=> (< 93 646) v6) v5 (=> (< 93 646) v6) (distinct i5 i2)) (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646))))
(assert (or (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) (distinct i5 i2) (distinct i5 i2)))
(assert-soft (or v1 v9 v9))
(assert (or (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) (= 48 i1) v1))
(assert (or (>= i1 87) (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) v9))
(assert (or (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) v5 (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646))))
(assert (or (>= i1 87) (>= i1 87) (>= i1 87)))
(assert (or (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) (= 48 i1) (and (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) v3 v4 v5 (>= i1 87) (=> (< 93 646) v6) v5 (=> (< 93 646) v6) (distinct i5 i2))))
(assert (or (distinct i5 i2) v1 v9))
(assert (or v1 v9 v1))
(assert (or v5 (distinct i5 i2) v6))
(assert-soft (or v5 v6 v1))
(assert-soft (or v5 (and (= (>= i1 87) v0 v6 v5 (= 48 i1) v5 v1 (>= i1 87) (< 93 646)) v3 v4 v5 (>= i1 87) (=> (< 93 646) v6) v5 (=> (< 93 646) v6) (distinct i5 i2)) v9))
(check-sat)
(exit)
;(set-option :smt.threads 2)
(assert (forall ((a Int) (b Int))
(exists ((x Int)) (and (< a (* 20 x)) (< (* 20 x) b)))))
(apply qe)
""", 0),
    "3524": ("""\
(set-option :model_validate true)
(set-option :model true)
(declare-const v0 Bool)
(declare-const v1 Bool)
(declare-const v2 Bool)
(declare-const i0 Int)
(declare-const i1 Int)
(declare-const i5 Int)
(declare-const i7 Int)
(declare-const i8 Int)
(declare-const i10 Int)
(declare-const v4 Bool)
(declare-const v5 Bool)
(declare-const v6 Bool)
(declare-const v7 Bool)
(declare-const v8 Bool)
(declare-const v9 Bool)
(declare-const i11 Int)
(declare-const v10 Bool)
(declare-const i12 Int)
(declare-const v12 Bool)
(declare-const v14 Bool)
(assert (or (and (=> (> i1 48) (> i1 48)) v0 (< 12 545) (distinct (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (<= i8 554) (distinct i5 831) v12 v2 (not (not v1)) v0 (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (=> v7 (> i1 48)) v6 (<= 60 i7)) v10) (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (> 60 i7)))
(assert-soft (or v14 (<= i0 20) (=> v7 (> i1 48))))
(assert-soft (or (< 12 545) v10 (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5)))
(assert (or (<= 60 i7) (and (=> (> i1 48) (> i1 48)) v0 (< 12 545) (distinct (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (<= i8 554) (distinct i5 831) v12 v2 (not (not v1)) v0 (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (=> v7 (> i1 48)) v6 (<= 60 i7)) v10) (<= i0 20)))
(assert (or (=> v7 (> i1 48)) v9 (and (=> (> i1 48) (> i1 48)) v0 (< 12 545) (distinct (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (<= i8 554) (distinct i5 831) v12 v2 (not (not v1)) v0 (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (=> v7 (> i1 48)) v6 (<= 60 i7)) v10)))
(assert (or (> 60 i7) (<= 60 i7) (>= i0 48)))
(assert-soft (or (distinct i5 831) (<= 60 i7) (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5)))
(assert-soft (or v10 (<= i0 20) v9))
(assert (or v10 (<= 60 i7) v10))
(assert (or (< 12 545) (and (=> (> i1 48) (> i1 48)) v0 (< 12 545) (distinct (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (<= i8 554) (distinct i5 831) v12 v2 (not (not v1)) v0 (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (=> v7 (> i1 48)) v6 (<= 60 i7)) v10) (> 60 i7)))
(assert (or v9 v9 v9))
(assert (or (>= i0 48) (and (=> (> i1 48) (> i1 48)) v0 (< 12 545) (distinct (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (<= i8 554) (distinct i5 831) v12 v2 (not (not v1)) v0 (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (=> v7 (> i1 48)) v6 (<= 60 i7)) v10) (>= i0 48)))
(assert (or (=> v7 (> i1 48)) v9 v9))
(assert (or (<= 60 i7) (distinct i5 831) (<= i0 20)))
(assert-soft (or (<= 60 i7) v10 (and (=> (> i1 48) (> i1 48)) v0 (< 12 545) (distinct (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (<= i8 554) (distinct i5 831) v12 v2 (not (not v1)) v0 (distinct (> i0 649) v1 (not v1) v0 (not v1) (>= i0 48) (> i0 649) v5) (=> v7 (> i1 48)) v6 (<= 60 i7)) v10)))
(assert-soft (or (>= i0 48) (distinct i5 831) v14))
(check-sat)
""", 0),
    "objectives": ("""\
(set-option :opt.priority box)
(set-option :opt.maxsat_engine maxres)
(declare-const x Int)
(declare-const y Int)
(assert (<= 0 x 10))
(minimize x)
(maximize (+ x y))
(assert-soft (< y 0) :weight 2 :id g)
(assert-soft (> x 3) :id g)
(check-sat)
(get-objectives)
(push)
(assert (> (+ x y) 20))
(assert (< y 5))
(check-sat)
(get-objectives)
(pop)
""", 1),
}
DEF_AXIOM_CLAUSES = [
    "(or (not p) p)",
    "(or (not (not p)) (not p))",
    "(or (not (and p q r)) p)",
    "(or (not (and p q r)) q)",
    "(or (not (and p q r)) r)",
    "(or (and p q r) (not p) (not q) (not r))",
    "(or (not (or p q r)) p q r)",
    "(or (or p q r) (not p))",
    "(or (or p q r) (not q))",
    "(or (or p q r) (not r))",
    "(or (not (=> p q)) (not p) q)",
    "(or (=> p q) p)",
    "(or (=> p q) (not q))",
    "(or (not (= p q)) p (not q))",
    "(or (not (= p q)) (not p) q)",
    "(or (= p q) p q)",
    "(or (= p q) (not p) (not q))",
    "(or (xor p q) p (not q))",
    "(or (xor p q) (not p) q)",
    "(or (not (xor p q)) p q)",
    "(or (not (xor p q)) (not p) (not q))",
    # The one-argument xor is its argument.
    "(or (xor p) (not p))",
    "(or (not (xor p)) p)",
    "(or (not (ite p q r)) (not p) q)",
    "(or (not (ite p q r)) p r)",
    "(or (ite p q r) (not p) (not q))",
    "(or (ite p q r) p (not r))",
    # The two condition-free ite gates Z3's sat.smt core also records.
    "(or (not (ite p q r)) q r)",
    "(or (ite p q r) (not q) (not r))",
]


def make_certificate(source, steps):
    """Build synthetic native-format steps over genuinely parsed Boolean ASTs.

    Original assertions are steps 0..n-1. Further steps are triples of
    (rule, earlier proof-step indices, SMT-LIB conclusion).
    """
    context = z3.Context(proof=True)
    original = proof_certificate.parse_propositional_assertions(source, context)
    extended = proof_certificate._assertion_commands(source)
    extended += "".join("(assert %s)" % conclusion for _, _, conclusion in steps)
    formulas = proof_certificate.parse_propositional_assertions(extended, context)
    solver = z3.Solver(ctx=context)
    solver.add(z3.BoolVal(False, ctx=context))
    assert solver.check() == z3.unsat
    certificate = proof_certificate._encode_proof(formulas, solver.proof())
    assert certificate["proof"] == len(certificate["nodes"]) - 1
    certificate["nodes"].pop()
    certificate["declarations"].pop()
    formula_roots = certificate["assertions"]
    certificate["assertions"] = formula_roots[:len(original)]
    proof_nodes, declarations = [], {}

    def add_step(rule, premises, conclusion):
        kind = {"asserted": z3.Z3_OP_PR_ASSERTED,
                "hypothesis": z3.Z3_OP_PR_HYPOTHESIS,
                "lemma": z3.Z3_OP_PR_LEMMA,
                "mp": z3.Z3_OP_PR_MODUS_PONENS,
                "rewrite": z3.Z3_OP_PR_REWRITE,
                "def-axiom": z3.Z3_OP_PR_DEF_AXIOM,
                "refl": z3.Z3_OP_PR_REFLEXIVITY,
                "symm": z3.Z3_OP_PR_SYMMETRY,
                "trans": z3.Z3_OP_PR_TRANSITIVITY,
                "trans*": z3.Z3_OP_PR_TRANSITIVITY_STAR,
                "iff-true": z3.Z3_OP_PR_IFF_TRUE,
                "iff-false": z3.Z3_OP_PR_IFF_FALSE,
                "monotonicity": z3.Z3_OP_PR_MONOTONICITY,
                "and-elim": z3.Z3_OP_PR_AND_ELIM,
                "not-or-elim": z3.Z3_OP_PR_NOT_OR_ELIM,
                "unit-resolution": z3.Z3_OP_PR_UNIT_RESOLUTION}[rule]
        domain = ("Proof",) * len(premises) + ("Bool",)
        key = (kind, domain)
        if key not in declarations:
            declarations[key] = len(certificate["declarations"])
            certificate["declarations"].append({
                "kind": kind, "name": rule, "domain": list(domain),
                "range": "Proof", "parameters": [],
            })
        certificate["nodes"].append({
            "declaration": declarations[key],
            "arguments": [proof_nodes[premise] for premise in premises] + [conclusion],
        })
        proof_nodes.append(len(certificate["nodes"]) - 1)

    for formula in certificate["assertions"]:
        add_step("asserted", [], formula)
    for (rule, premises, _), formula in zip(steps, formula_roots[len(original):]):
        add_step(rule, premises, formula)
    certificate["proof"] = proof_nodes[-1]
    certificate["rule_counts"] = dict(Counter(
        certificate["declarations"][certificate["nodes"][node]["declaration"]]["name"]
        for node in proof_nodes))
    certificate.update({
        "format": "z3-native-proof-dag", "format_version": 2,
        "z3_version": z3.get_full_version(), "fragment": "propositional",
        "result": "unsat", "verification": "unverified", "source_smt2": source, "query": 0,
    })
    return certificate


def time_step_clause():
    """A cnf lemma's structure over an assertion with a disjunction per time step, its steps, and the assertion.

    The shape of SMT-LIB QF_IDL planning plan-21: thirty steps of two
    8-atom cases each, then the step the clause is about, whose cases Z3's
    rewriter flattened and reordered in the clause. The structure to refute
    is the negated clause.
    """
    steps = [("or", ("and",) + tuple(("atom", 100 * step + k) for k in range(8)),
              ("and",) + tuple(("atom", 100 * step + 50 + k) for k in range(8))) for step in range(1, 31)]
    a, b, c, d, e = (("atom", k) for k in range(5))
    source = ("and",) + tuple(steps) + (("or", ("and", a, ("and", b, e)), ("and", c, d)),)
    clause = ("or", ("not", source), ("and", a, b, e), ("and", d, c))
    return ("not", clause), steps, source


def gate_inputs():
    """A structure refuted whatever its two gates g and h denote, the relevant gates, and g.

    g <-> h and g <-> not h: with g and h outside the relevant set, the
    refutation splits g by Classical.em on its name.
    """
    g = ("and", ("atom", 0), ("atom", 1))
    h = ("or", ("atom", 2), ("atom", 3))
    structure = ("and", ("iff", g, h), ("iff", g, ("not", h)))
    return structure, {structure, ("iff", g, h), ("iff", g, ("not", h)), ("not", h)}, g


def swept_frames(count, extra=False):
    """A clause tying two forms of one formula over count frames, and the names of its gates.

    The first form is the conjunction of (ite p false (ite q true a)) over
    the frames, the second the conjunction, in the other order, of what
    Z3's rewriter makes of each: (and (not p) (or q a)). The clause is
    (or (not first) second); with extra, the second form has one more
    conjunct and the clause does not hold. Every gate that would be a node
    of a certificate has a name, n<index> applied to _atoms, as
    _structure_names gives; the two branches of an ite have none.
    """
    true, false = ("true",), ("false",)
    named, first, second = [], [], []
    for frame in range(count):
        p, q, a = (("atom", 3 * frame + offset) for offset in range(3))
        inner = ("or", ("and", q, true), ("and", ("not", q), a))
        outer = ("or", ("and", p, false), ("and", ("not", p), inner))
        disjunction = ("or", q, a)
        rewritten = ("and", ("not", p), disjunction)
        named += [inner, outer, disjunction, rewritten]
        first.append(outer)
        second.insert(0, rewritten)
    if extra:
        second.append(("atom", 3 * count))
    first, second = ("and",) + tuple(first), ("and",) + tuple(second)
    clause = ("or", ("not", first), second)
    named += [first, second, clause]
    return clause, {structure: "(n%d _atoms)" % index for index, structure in enumerate(named)}


def opened_frames(count):
    """A clause tying two forms of one formula whose sweep ties a named gate on demand, and the gates' names.

    The first form is the conjunction over the frames of (or (and c a)
    (and (not c) e)), the second the conjunction, in the other order, of
    (ite c (or a false) e). The named gate (and c a) of the first form comes
    first, so it stands for its class, and the unnamed branch (and c (or a
    false)) of the ite shares that class: the link between the two frames
    reads through the branch and must read the named gate too (_open).
    """
    false = ("false",)
    named, first, second = [], [], []
    for frame in range(count):
        c, a, e = (("atom", 3 * frame + offset) for offset in range(3))
        conjunction, then = ("and", c, a), ("or", a, false)
        rewritten = ("or", conjunction, ("and", ("not", c), e))
        ite = ("or", ("and", c, then), ("and", ("not", c), e))
        named += [conjunction, then, rewritten, ite]
        first.append(rewritten)
        second.insert(0, ite)
    first, second = ("and",) + tuple(first), ("and",) + tuple(second)
    clause = ("or", ("not", first), second)
    named += [first, second, clause]
    return clause, {structure: "(n%d _atoms)" % index for index, structure in enumerate(named)}


def nested_conjunction(count):
    """A clause tying a conjunction nested count deep to the flat one over its operands, and the gates' names."""
    gates = [("or", ("atom", 2 * index), ("atom", 2 * index + 1)) for index in range(count)]
    named, nested = list(gates), gates[-1]
    for gate in reversed(gates[:-1]):
        nested = ("and", gate, nested)
        named.append(nested)
    flat = ("and",) + tuple(reversed(gates))
    clause = ("or", ("not", nested), flat)
    named += [flat, clause]
    return clause, {structure: "(n%d _atoms)" % index for index, structure in enumerate(named)}


def simplified_under_a_unit(depth):
    """A clause tying a formula nested depth levels deep to its form under a unit, and the gates' names.

    The formula is (or (and .. p) r) over the one of the level below, down
    to (or x (not u)); the second form is what it becomes with u true, x
    at the bottom, its operands in the other order. The clause is (or (not
    u) (not first) second). No gate of one form shares a class with a gate
    of the other, so nothing is linked: the two meet at x, 2 * depth gates
    down.
    """
    unit, x = ("atom", 0), ("atom", 1)
    first, second = ("or", x, ("not", unit)), x
    named = [first]
    for level in range(depth):
        p, r = ("atom", 2 * level + 2), ("atom", 2 * level + 3)
        conjunction, simplified = ("and", first, p), ("and", p, second)
        first, second = ("or", conjunction, r), ("or", r, simplified)
        named += [conjunction, simplified, first, second]
    clause = ("or", ("not", unit), ("not", first), second)
    named.append(clause)
    return clause, {structure: "(n%d _atoms)" % index for index, structure in enumerate(named)}


def chained_text(count, namespace="Z3Proofs.NativeCertificate.pchained"):
    """A Lean text laid out as proof_to_lean.reconstruct writes a certificate: `count` definitions,
    each over the one before it, a private lemma per definition with its `set_option .. in` and
    comment lines, and the theorem, which uses every lemma. Lean accepts it."""
    signature = "(_atoms : Nat -> Prop)"
    lines = ["import Init", "", "-- Original input SHA-256: chained", "-- Atom 0: \"p\"", "namespace " + namespace,
             "", "set_option maxRecDepth 100000", "", "structure Interpretation where", "  U : Type", "",
             "def formula_0 %s : Prop := _atoms 0" % signature]
    lines += ["def formula_%d %s : Prop := (And (formula_%d _atoms) (_atoms %d))" % (index, signature, index - 1, index)
              for index in range(1, count)]
    proof = "_h0"
    for index in range(count - 1, 0, -1):
        lines += ["", "set_option maxHeartbeats 1000000 in", "-- the left conjunct of formula_%d" % index,
                  "private theorem lemma_%d %s" % (index, signature),
                  "    : (formula_%d _atoms) -> (formula_%d _atoms) := by" % (index, index - 1),
                  "  intro _h", "  unfold formula_%d at _h" % index, "  exact _h.left"]
        proof = "(lemma_%d _atoms %s)" % (index, proof)
    lines += ["", "theorem unsat %s" % signature, "    (_h0 : (formula_%d _atoms))" % (count - 1),
              "    (_h1 : Not (formula_0 _atoms))", "    : False :=", "  _h1 %s" % proof, "", "end " + namespace, ""]
    return "\n".join(lines)


# x + 10 and x + 5 + 5 modulo 17, each step an ite, said to differ (depth 2
# of test_proof_to_lean_lia.modular_chains_instance).
MODULAR_CHAINS = """\
(set-logic QF_LIA)
(declare-const x Int)
(define-fun a1 () Int (let ((s (+ x 5))) (ite (< s 17) s (- s 17))))
(define-fun a2 () Int (let ((s (+ a1 5))) (ite (< s 17) s (- s 17))))
(define-fun b1 () Int (let ((s (+ x 10))) (ite (< s 17) s (- s 17))))
(assert (and (<= 0 x) (< x 17)))
(assert (not (= a2 b1)))
(check-sat)
"""


class TestProofToLean(unittest.TestCase):
    def setUp(self):
        self.certificate = proof_certificate.export_certificate(LITERAL)

    def test_real_native_refutations_generate_explicit_proof_terms(self):
        for source in [LITERAL, CLAUSE, REWRITE, CONJUNCTION, STRUCTURAL, BRANCHING, XOR, NESTED,
                       "(assert false)", "(assert (not true))"]:
            with self.subTest(source=source):
                certificate = proof_certificate.export_certificate(source)
                text = proof_to_lean.reconstruct(source, certificate)
                self.assertIn("theorem unsat", text)
                self.assertIn(": False :=", text)
                self.assertNotIn("sorry", text)
                self.assertNotIn("axiom ", text)
                self.assertNotIn("native_decide", text)
                self.assertNotIn("classical", text)
                # One binding per step, at the top level or inside the one
                # step using it (re-applications to hypotheses bind none),
                # except hypotheses other than a lemma's premise: their
                # users name the binder.
                nodes, declarations = certificate["nodes"], certificate["declarations"]
                rules = [declarations[node["declaration"]]["name"] for node in nodes]
                premises = {node["arguments"][0] for node, rule in zip(nodes, rules) if rule == "lemma"}
                direct = sum(1 for index, rule in enumerate(rules) if rule == "hypothesis" and index not in premises)
                self.assertEqual(len(re.findall(r"^ +let _step_\d+ (?!:= )", text, re.MULTILINE)),
                                 sum(certificate["rule_counts"].values()) - direct)

    def test_reconstruction_does_not_run_solver_search(self):
        for source in [LITERAL, REWRITE, CONJUNCTION, STRUCTURAL, BRANCHING, XOR]:
            certificate = proof_certificate.export_certificate(source)
            with patch.object(z3.Solver, "check", side_effect=AssertionError("solver oracle invoked")):
                proof_to_lean.reconstruct(source, certificate)

    def test_balanced_conjunctions_project_every_conjunct_at_logarithmic_depth(self):
        # The outlined proof's Inputs conjunction and its And.intro term are
        # balanced trees; _balanced_select must follow the tree _balanced
        # builds, and no path may be longer than the tree's height.
        def parse(text):
            if not text.startswith("("):
                return text
            depth, start, parts = 0, None, []
            for index, char in enumerate(text[1:-1], 1):
                if char == " " and depth == 0:
                    if start is not None:
                        parts.append(text[start:index])
                    start = None
                elif start is None:
                    start = index
                depth += (char == "(") - (char == ")")
            parts.append(text[start:len(text) - 1])
            self.assertEqual(len(parts), 3)
            self.assertEqual(parts[0], "And")
            return parse(parts[1]), parse(parts[2])

        self.assertEqual(proof_to_lean._balanced("And", [], "True"), "True")
        self.assertEqual(proof_to_lean._balanced_select(0, 1, "_inputs"), "_inputs")
        for count in range(1, 70):
            names = ["_h%d" % index for index in range(count)]
            tree = parse(proof_to_lean._balanced("And", names, "True"))
            for position, name in enumerate(names):
                path = proof_to_lean._balanced_select(position, count, "_inputs")
                self.assertTrue(path.startswith("_inputs"))
                fields = path[len("_inputs"):].split(".")[1:]
                self.assertLessEqual(len(fields), (count - 1).bit_length())
                node = tree
                for field in fields:
                    self.assertIsInstance(node, tuple)
                    node = node[int(field) - 1]
                self.assertEqual(node, name)

    def test_inputs_are_a_structure_over_chunks_of_the_assertions(self):
        # The hypothesis of the outlined lemmas: a structure (which Lean does
        # not unfold where a lemma is named, `proof_step_N _inputs`) whose
        # field is the balanced conjunction of the assertions, or above a
        # chunk of them of the chunks' definitions. _input_select must follow
        # the trees _input_definitions writes, and _input_term must build them.
        def parse(text):
            if not text.startswith("(") or " " not in text or text.startswith(("(formula_", "(Inputs_c")):
                return text
            depth, parts, start = 0, [], 1
            for index, char in enumerate(text[1:-1], 1):
                if char == " " and depth == 0:
                    parts.append(text[start:index])
                    start = index + 1
                depth += (char == "(") - (char == ")")
            parts.append(text[start:-1])
            self.assertEqual(len(parts), 3)
            self.assertIn(parts[0], ("And", "And.intro"))
            return parse(parts[1]), parse(parts[2])

        def leaves(tree):
            return leaves(tree[0]) + leaves(tree[1]) if isinstance(tree, tuple) else [tree]

        def follow(tree, fields):
            for field in fields:
                self.assertIsInstance(tree, tuple)
                tree = tree[int(field) - 1]
            return tree

        chunk = proof_to_lean._INPUT_CHUNK
        signature = "(_atoms : Nat -> Prop) (_vars : Nat -> Int)"
        for count in [1, 2, 3, chunk - 1, chunk, chunk + 1, 2 * chunk, 2 * chunk + 1, 5 * chunk + 7, 40 * chunk + 1]:
            graph = SimpleNamespace(assertions=list(range(100, 100 + count)), valuation=" _vars")
            lines = proof_to_lean._input_definitions(graph, signature)
            self.assertEqual(lines[-2], "private structure Inputs %s : Prop where" % signature)
            self.assertTrue(lines[-1].startswith("  all : "))
            field = parse(lines[-1][len("  all : "):])
            definitions = {}
            for line in lines[:-2]:
                if line:
                    name, body = re.fullmatch(r"private def (Inputs_c\d+) %s : Prop := (.*)" % re.escape(signature),
                                              line).groups()
                    definitions["(%s _atoms _vars)" % name] = parse(body)
            chunks = -(-count // chunk) if count > chunk else 0
            self.assertEqual(len(definitions), chunks)
            self.assertEqual(leaves(field), ["(Inputs_c%d _atoms _vars)" % index for index in range(chunks)]
                             or ["(formula_%d _atoms _vars)" % node for node in graph.assertions])
            self.assertTrue(all(len(leaves(tree)) <= chunk for tree in definitions.values()))
            term = proof_to_lean._input_term(count)
            self.assertTrue(term.startswith("(Inputs.mk ") and term.endswith(")"))
            proof = parse(term[len("(Inputs.mk "):-1])
            self.assertEqual(leaves(proof), ["_h%d" % position for position in range(count)])
            depth = (max(chunks, 1) - 1).bit_length() + (min(count, chunk) - 1).bit_length()
            for position, node in enumerate(graph.assertions):
                path = proof_to_lean._input_select(position, count)
                self.assertTrue(path.startswith("_inputs.all"))
                fields = path[len("_inputs.all"):].split(".")[1:]
                self.assertLessEqual(len(fields), depth)
                # The path passes a chunk's name where the field's tree ends,
                # and goes on in that chunk's definition.
                tree, passed = field, 0
                while isinstance(tree, tuple):
                    tree, passed = tree[int(fields[passed]) - 1], passed + 1
                if chunks:
                    self.assertEqual(tree, "(Inputs_c%d _atoms _vars)" % (position // chunk))
                    tree = follow(definitions[tree], fields[passed:])
                else:
                    self.assertEqual(passed, len(fields))
                self.assertEqual(tree, "(formula_%d _atoms _vars)" % node)
                self.assertEqual(follow(proof, fields), "_h%d" % position)

    def test_facts_of_a_cnf_lemma_are_the_binders_and_arguments_of_one_function(self):
        # The bridges and theory clauses of a cnf lemma's attempt: no `have`
        # (a tactic proof of the k-th would run over the k-1 before it), but
        # one `refine` by a function of the facts applied to their proofs,
        # in the same order, the goal left to the refutation. Every line
        # after the first is indented past the column of an alternative of
        # `first` (seven), a proof of several lines past its argument.
        self.assertEqual(proof_to_lean._stated_facts([], "(formula_9 _atoms)"), [])
        split = proof_to_lean._fact_tactics(["omega"], ["grind"])
        single = proof_to_lean._fact_tactics(["unfold formula_2 formula_1; grind"])
        facts = [("_f1", "(Iff (formula_1 _atoms) (formula_2 _atoms))", single),
                 ("_f2", "(Iff (a = b) (b = a))", "eq_comm"),
                 ("_f3", "(Or (Not (formula_3 _atoms)) (formula_4 _atoms))", split)]
        (tactic,) = proof_to_lean._stated_facts(facts, "(formula_9 _atoms)")
        lines = tactic.split("\n")
        self.assertEqual(lines[0], "refine (fun")
        self.assertEqual(lines[1:4], [" " * 12 + "(%s : %s)" % (name, statement) for name, statement, _ in facts])
        self.assertEqual(lines[4], " " * 12 + "=> (?_ : (formula_9 _atoms)))")
        self.assertEqual(lines[5:7], [" " * 10 + "(by first | ((unfold formula_2 formula_1; grind); done) | fail)",
                                      " " * 10 + "(eq_comm)"])
        self.assertEqual("\n".join(lines[7:]), " " * 10 + "(" + split + ")")
        self.assertTrue(all(len(line) - len(line.lstrip()) > 7 for line in lines[1:]))
        self.assertTrue(all(len(line) - len(line.lstrip()) > 10 for line in lines[8:]))
        self.assertNotIn("have ", tactic)
        self.assertNotIn("\n    | (", tactic)  # where the tests and `first` split the alternatives
        self.assertEqual(tactic.count("("), tactic.count(")"))

    def test_a_lemma_step_is_one_chain_linear_in_its_clause(self):
        # A `lemma` step of an outlined classical lemma: one function from
        # the refutations of the clause's literals to False (the premise
        # applied to them in the order of its hypotheses, a hypothesis whose
        # literal negates it proved by contradiction, a literal that
        # discharges nothing bound as `_`), under one classical_or_intro per
        # literal but the last. Through the negated clause every hypothesis
        # had an Or.inr per literal before its own.
        chain = proof_to_lean._cases_lemma
        self.assertEqual(chain(7, 1, [(0, False)]), "(classical_by_contradiction (fun _n0 => (_step_7 _n0)))")
        self.assertEqual(chain(7, 1, [(0, True)]),
                         "(classical_by_contradiction (fun _n0 => (_step_7 (classical_by_contradiction _n0))))")
        self.assertEqual(chain(7, 2, [(1, False), (0, False)]),
                         "(classical_or_intro classical_by_contradiction (fun _n0 _n1 => (_step_7 _n1 _n0)))")
        self.assertEqual(
            chain(9, 4, [(3, False), (1, True), (0, False)]),
            "(classical_or_intro (classical_or_intro (classical_or_intro classical_by_contradiction)) "
            "(fun _n0 _n1 _ _n3 => (_step_9 _n3 (classical_by_contradiction _n1) _n0)))")
        # One literal that discharges two hypotheses is bound once.
        self.assertIn("(fun _n0 _n1 => (_step_9 (classical_by_contradiction _n0) _n0 _n1))",
                      chain(9, 2, [(0, True), (0, False), (1, False)]))
        sizes = []
        for count in (16, 32, 64, 512, 1024):
            term = chain(3, count, [(position, False) for position in reversed(range(count))])
            self.assertEqual(term.count("("), term.count(")"))
            self.assertEqual(term.count("(classical_or_intro "), count - 1)
            self.assertNotIn("Or.in", term)
            sizes.append(len(term))
        self.assertLess(sizes[1], 2.1 * sizes[0])
        self.assertLess(sizes[2], 2.1 * sizes[1])
        self.assertLess(sizes[4], 2.1 * sizes[3])
        self.assertLess(sizes[4], 34 * 1024)  # a literal whose hypothesis is its negation: about 32 bytes
        # A literal that negates its hypothesis costs the proof by
        # contradiction besides, 29 bytes more.
        negated = chain(3, 1024, [(position, True) for position in reversed(range(1024))])
        self.assertEqual(negated.count("(classical_by_contradiction _n"), 1024)
        self.assertEqual(len(negated), sizes[4] + 29 * 1024)
        # The helper is by cases on the witness of classical_by_contradiction,
        # so a chain depends on the axioms of that witness (propext,
        # Classical.choice, Quot.sound), which Lean reports in test_proof_to_lean_uf's
        # test_lemma_step_chains_prove_their_clause_and_nothing_else.
        helper = "\n".join(proof_to_lean._CLASSICAL_DISJUNCT_LEMMA)
        self.assertIn("private theorem classical_or_intro {p q r : Prop} (g : r -> q) (f : Not p -> r) : p \\/ q :=",
                      helper)
        self.assertIn("(Classical.propDecidable p)", helper)
        self.assertIn("(Classical.propDecidable p)", "\n".join(proof_to_lean._CLASSICAL_CONTRADICTION_LEMMA))

    def test_tactics_of_a_fact_fail_when_they_do_not_prove_it(self):
        # A fact's tactics are an argument `(by ...)`, which Lean runs with
        # error recovery on: a failure under a bullet, or a goal left open,
        # would be logged and the fact admitted, and the lemma's fallback
        # never tried. So they are alternatives of a `first` that ends in
        # `fail` (no recovery in the ones before it), each closed by `done`
        # as a tactic of its own: after the parenthesized line, or on a line
        # at the column of the alternative's first tactic, where it is not
        # read into a `first` that ends that line.
        tactic = "unfold formula_2; first | omega | grind (splits := 64)"
        self.assertEqual(proof_to_lean._fact_tactics([tactic]), "by first | ((%s); done) | fail" % tactic)
        pad = " " * 16
        self.assertEqual(proof_to_lean._fact_tactics(["have _i0 : p := by", "  omega", "exact _i0"], [tactic]).split("\n"), [
            "by", pad + "first",
            pad + "  | (have _i0 : p := by", pad + "       omega", pad + "     exact _i0", pad + "     done)",
            pad + "  | (" + tactic, pad + "     done)",
            pad + "  | fail"])
        self.assertEqual(proof_to_lean._fact_tactics(["· omega", "· grind"]).split("\n"), [
            "by", pad + "first", pad + "  | (· omega", pad + "     · grind", pad + "     done)", pad + "  | fail"])

    def test_preprocessing_audit_requires_elimination_and_checked_evidence(self):
        successful = [{
            "pipeline": pipeline, "proofs_enabled": proofs, "result": "unsat",
            "preprocessing_observed": True, "branching_search_observed": True,
            "proof_status": "lean-checked" if proofs else "disabled",
            "diagnostics": [],
        } for pipeline in ("simplifier", "tactic") for proofs in (False, True)]
        with patch.object(proof_preprocessing, "_run_pipeline", side_effect=copy.deepcopy(successful)) as run:
            self.assertTrue(proof_preprocessing.audit_preprocessing(LITERAL, require_search=True)["complete"])
            self.assertEqual(run.call_count, 4)
        for index, field, value in [
            (0, "result", "sat"), (1, "result", "unknown"),
            (1, "preprocessing_observed", False), (1, "branching_search_observed", False),
            (1, "proof_status", "reconstruction-rejected"),
            (3, "proof_status", "lean-rejected"), (3, "proof_status", "native-proof-error"),
        ]:
            with self.subTest(index=index, field=field, value=value):
                runs = copy.deepcopy(successful)
                runs[index][field] = value
                with patch.object(proof_preprocessing, "_run_pipeline", side_effect=runs):
                    report = proof_preprocessing.audit_preprocessing(LITERAL, require_search=True)
                self.assertFalse(report["complete"])
        for require_search in [False, True]:
            runs = copy.deepcopy(successful)
            for run in runs:
                run["branching_search_observed"] = False
            with patch.object(proof_preprocessing, "_run_pipeline", side_effect=runs):
                report = proof_preprocessing.audit_preprocessing(LITERAL, require_search=require_search)
            self.assertEqual(report["complete"], not require_search)

    def test_preprocessing_audit_reports_reconstruction_and_lean_errors(self):
        source = Z3TEST_LEAN_INPUTS["boolean_solve_eqs"]
        errors = [
            (proof_to_lean.ReconstructionError("incorrect substitution proof"), "reconstruction-rejected"),
            (subprocess.CalledProcessError(1, ["lean"], output="bad proof", stderr="rejected"), "lean-rejected"),
        ]
        for pipeline, (error, status) in itertools.product(("simplifier", "tactic"), errors):
            with self.subTest(pipeline=pipeline, status=status):
                with patch.object(proof_preprocessing, "check_and_write", side_effect=error) as checker:
                    report = proof_preprocessing._run_pipeline(source, pipeline, True, 10000)
                self.assertEqual(report["proof_status"], status)
                self.assertTrue(report["diagnostics"])
                self.assertTrue(report["native_proof"])
                self.assertEqual(checker.call_args.args[0], source)
                certificate = checker.call_args.args[1]
                self.assertEqual(certificate["source_smt2"], source)
                self.assertEqual(certificate["verification"], "unverified")
                self.assertEqual(len(certificate["assertions"]), 5)
                proof_to_lean._bind_input(source, proof_to_lean._validate_graph(source, certificate))
                self.assertFalse(checker.call_args.args[2].exists())

    def test_preprocessing_audit_does_not_replay_non_unsat_results(self):
        source = "(declare-const p Bool)(assert p)"
        with patch.object(proof_preprocessing, "check_and_write") as checker:
            report = proof_preprocessing._run_pipeline(source, "simplifier", True, 10000)
        checker.assert_not_called()
        self.assertEqual(report["result"], "sat")
        self.assertEqual(report["proof_status"], "unavailable")
        self.assertTrue(report["diagnostics"])
        with patch.object(z3.Solver, "check", return_value=z3.unknown), \
                patch.object(z3.Solver, "reason_unknown", return_value="test resource limit"), \
                patch.object(proof_preprocessing, "check_and_write") as checker:
            report = proof_preprocessing._run_pipeline(source, "tactic", True, 10000)
        checker.assert_not_called()
        self.assertEqual(report["result"], "unknown")
        self.assertIn("unknown: test resource limit", report["diagnostics"])

    def test_preprocessing_audit_reports_missing_native_proofs(self):
        with patch.object(z3.Solver, "proof", side_effect=z3.Z3Exception("native proof is unavailable")), \
                patch.object(proof_preprocessing, "check_and_write") as checker:
            report = proof_preprocessing._run_pipeline(BRANCHING, "tactic", True, 10000)
        checker.assert_not_called()
        self.assertEqual(report["result"], "unsat")
        self.assertEqual(report["proof_status"], "native-proof-error")
        self.assertIn("native proof is unavailable", report["diagnostics"])
        self.assertNotIn("native_proof", report)

    def test_preprocessing_audit_requires_a_positive_timeout(self):
        for timeout in [0, -1, True, 1.0, "10"]:
            with self.subTest(timeout=timeout):
                with self.assertRaisesRegex(ValueError, "positive integer"):
                    proof_preprocessing.audit_preprocessing(LITERAL, timeout_ms=timeout)

    def test_def_axiom_signatures_are_checked(self):
        original = make_certificate(XOR, [
            ("def-axiom", [], "(or (not (xor p q)) (not p) (not q))"),
            ("unit-resolution", [3, 0, 1, 2], "false"),
        ])
        for key, value in [
            ("name", "forged"), ("domain", []), ("domain", ["Proof", "Bool"]),
            ("domain", ["Bool", "Bool"]), ("range", "Bool"), ("parameters", [1]),
        ]:
            with self.subTest(key=key, value=value):
                certificate = copy.deepcopy(original)
                declaration = next(decl for decl in certificate["declarations"] if decl["name"] == "def-axiom")
                declaration[key] = value
                with self.assertRaises(proof_to_lean.ReconstructionError):
                    proof_to_lean.reconstruct(XOR, certificate)
        source = LITERAL + "(assert false)"
        certificate = make_certificate(source, [
            ("def-axiom", [0], "(or p (not p))"), ("asserted", [], "false"),
        ])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid def-axiom"):
            proof_to_lean.reconstruct(source, certificate)

    def test_def_axiom_lemmas_are_independent_of_original_assertions(self):
        source = "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)"
        source += "(assert (or p q r))(assert false)"
        steps = [("def-axiom", [], clause) for clause in DEF_AXIOM_CLAUSES]
        steps.append(("asserted", [], "false"))
        certificate = make_certificate(source, steps)
        with patch.object(z3.Solver, "check", side_effect=AssertionError("solver oracle invoked")):
            text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(text.count("private theorem def_axiom_"), len(DEF_AXIOM_CLAUSES))
        lemmas = text.split("private theorem def_axiom_", 1)[1].split("theorem unsat", 1)[0]
        self.assertNotIn("_h0", lemmas)
        self.assertNotIn("_step_", lemmas)
        self.assertNotIn("cases ", lemmas)
        self.assertNotIn("of_decide_eq_true", lemmas)

    def test_forged_def_axioms_are_rejected_even_when_unused(self):
        source = "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)"
        source += "(assert (or p q r))(assert false)"
        for clause in [
            "false", "p", "(not p)", "(or p q)",
            "(or (not (and p q)) r)", "(or (and p q) (not p))",
            "(or (not (or p q)) p)", "(or (or p q) (not r))",
            "(or (not (=> p q)) p q)", "(or (=> p q) (not p))",
            "(or (not (= p q)) p q)", "(or (= p q) p (not q))",
            "(or (not (xor p q)) p (not q))", "(or (xor p q) p q)",
            "(or (not (ite p q r)) p q)", "(or (ite p q r) (not p) (not r))",
        ]:
            with self.subTest(clause=clause):
                certificate = make_certificate(source, [
                    ("def-axiom", [], clause), ("asserted", [], "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid def-axiom clause"):
                    proof_to_lean.reconstruct(source, certificate)

    def test_removing_a_required_def_axiom_literal_is_rejected(self):
        source = "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)"
        source += "(assert (or p q r))(assert false)"
        context = z3.Context()
        for clause in DEF_AXIOM_CLAUSES:
            parsed = proof_certificate.parse_propositional_assertions(
                source + "(assert %s)" % clause, context)[-1]
            for position in range(parsed.num_args()):
                damaged = "(or %s)" % " ".join(
                    arg.sexpr() for index, arg in enumerate(parsed.children()) if index != position)
                with self.subTest(clause=clause, removed=position):
                    certificate = make_certificate(source, [
                        ("def-axiom", [], damaged), ("asserted", [], "false"),
                    ])
                    with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid def-axiom clause"):
                        proof_to_lean.reconstruct(source, certificate)

    def test_false_gate_clause_polarities_are_rejected(self):
        source = "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)"
        source += "(assert (or p q r))(assert false)"
        gates = [
            ("(and p q r)", 3, lambda values: all(values)),
            ("(or p q r)", 3, lambda values: any(values)),
            ("(=> p q)", 2, lambda values: not values[0] or values[1]),
            ("(= p q)", 2, lambda values: values[0] == values[1]),
            ("(xor p q)", 2, lambda values: values[0] != values[1]),
            ("(xor p)", 1, lambda values: values[0]),
            ("(ite p q r)", 3, lambda values: values[1] if values[0] else values[2]),
        ]
        for gate, arity, evaluate in gates:
            for gate_sign in [False, True]:
                for signs in itertools.product([None, False, True], repeat=arity):
                    tautology = all(
                        evaluate(values) == gate_sign
                        or any(sign is not None and value == sign for value, sign in zip(values, signs))
                        for values in itertools.product([False, True], repeat=arity))
                    if tautology:
                        continue
                    literals = [gate if gate_sign else "(not %s)" % gate]
                    literals.extend(atom if sign else "(not %s)" % atom
                                    for atom, sign in zip("pqr", signs) if sign is not None)
                    clause = "(or %s)" % " ".join(literals)
                    with self.subTest(clause=clause):
                        certificate = make_certificate(source, [
                            ("def-axiom", [], clause), ("asserted", [], "false"),
                        ])
                        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid def-axiom clause"):
                            proof_to_lean.reconstruct(source, certificate)

    def test_invalid_def_axioms_never_invoke_lean_or_replace_an_artifact(self):
        source = "(declare-const p Bool)(assert p)"
        certificates = [
            (source, make_certificate(source, [
                ("def-axiom", [], "(not p)"), ("unit-resolution", [0, 1], "false"),
            ])),
            (LITERAL, make_certificate(LITERAL, [
                ("def-axiom", [], "p"), ("unit-resolution", [0, 1], "false"),
            ])),
        ]
        with tempfile.TemporaryDirectory() as directory, \
                patch.object(proof_to_lean.subprocess, "run") as checker:
            output = Path(directory) / "proof.lean"
            output.write_text("previous artifact")
            for original, certificate in certificates:
                with self.subTest(source=original):
                    with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid def-axiom clause"):
                        proof_to_lean.check_and_write(original, certificate, output)
                    checker.assert_not_called()
                    self.assertEqual(output.read_text(), "previous artifact")
                    self.assertEqual(list(Path(directory).iterdir()), [output])

    def test_mp_supports_implications_and_boolean_equalities(self):
        for relation in ["(=> p q)", "(= p q)"]:
            with self.subTest(relation=relation):
                source = "(declare-const p Bool)(declare-const q Bool)"
                source += "(assert p)(assert %s)(assert (not q))" % relation
                certificate = make_certificate(source, [
                    ("mp", [0, 1], "q"),
                    ("unit-resolution", [3, 2], "false"),
                ])
                text = proof_to_lean.reconstruct(source, certificate)
                self.assertEqual("Iff.mp" in text, relation.startswith("(= "))

    def test_incorrect_mp_steps_are_rejected_even_when_unused(self):
        source = "(declare-const p Bool)(declare-const q Bool)"
        source += """\
(assert p)(assert q)(assert (=> p q))(assert (= p q))
(assert (or p q))(assert false)
"""
        for premises, conclusion in [
            ([0, 2], "p"), ([1, 2], "q"), ([1, 3], "p"),
            ([0, 4], "q"), ([2, 0], "q"), ([0, 2], "false"),
        ]:
            with self.subTest(premises=premises, conclusion=conclusion):
                certificate = make_certificate(source, [
                    ("mp", premises, conclusion), ("asserted", [], "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "mp"):
                    proof_to_lean.reconstruct(source, certificate)

    def test_mp_and_rewrite_signatures_are_checked(self):
        original = proof_certificate.export_certificate(REWRITE)
        for rule, domains in [("mp", [[], ["Bool", "Proof", "Bool"], ["Proof", "Bool"]]),
                              ("rewrite", [[], ["Proof", "Bool"], ["Proof"]])]:
            for key, value in [("name", "forged")] + [("domain", domain) for domain in domains]:
                with self.subTest(rule=rule, key=key, value=value):
                    certificate = copy.deepcopy(original)
                    declaration = next(decl for decl in certificate["declarations"] if decl["name"] == rule)
                    declaration[key] = value
                    with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid " + rule):
                        proof_to_lean.reconstruct(REWRITE, certificate)
        for rule, premises in [("mp", [0]), ("mp", [0, 1, 2]), ("rewrite", [0])]:
            certificate = make_certificate(LITERAL + "(assert false)", [
                (rule, premises, "false"),
            ])
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid " + rule):
                proof_to_lean.reconstruct(LITERAL + "(assert false)", certificate)

    def test_rewrite_requires_a_boolean_equivalence(self):
        source = LITERAL + "(assert false)"
        for conclusion in ["p", "(=> p p)", "false"]:
            with self.subTest(conclusion=conclusion):
                certificate = make_certificate(source, [
                    ("rewrite", [], conclusion), ("asserted", [], "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "rewrite requires"):
                    proof_to_lean.reconstruct(source, certificate)

    def test_rewrite_lemmas_take_only_the_decidability_their_proof_uses(self):
        # A propositional rewrite is a direct proof term: propagation through
        # the gates plus Decidable.byContradiction and Decidable.em on atoms.
        # Cancelling a double negation needs p decidable; an implication
        # rewritten to a clause splits on p (q follows by propagation in
        # both branches); reordering a conjunction needs nothing; dropping a
        # double negation whose atom is already known from the conjunction
        # proposes a Decidable.byContradiction step that is discarded, so
        # that lemma needs nothing either; the witnesses of q, r, and s,
        # which no rewrite needs, are never introduced.
        source = "".join("(declare-const %s Bool)" % atom for atom in "pqrs")
        source += "(assert (or p q r s))(assert false)"
        certificate = make_certificate(source, [
            ("rewrite", [], "(= (not (not p)) p)"),
            ("rewrite", [], "(= (=> p q) (or q (not p)))"),
            ("rewrite", [], "(= (and p q r) (and r q p))"),
            ("rewrite", [], "(= (and p (not (not p))) p)"),
            ("asserted", [], "false"),
        ])
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(text.count("private theorem rewrite_"), 4)
        # The proof is a tactic script on the folded goal: the gates are
        # named by their definitions (no let, no unfold), and each direction
        # is a bullet under Iff.intro.
        self.assertEqual(text.count("  refine Iff.intro (fun (_f1 : (formula_"), 3)
        self.assertEqual(text.count("  refine Iff.intro (fun (_f1 : (Not (Not (_atoms 0)))) => ?_) (fun (_f3 : (_atoms 0)) => ?_)\n"
                                    "  · have _f2 : (_atoms 0) := (Decidable.byContradiction (fun _g => _f1 _g))\n"
                                    "    exact _f2\n"), 1)
        self.assertEqual(text.count("  refine Iff.intro (fun (_f1 : "), 4)
        self.assertNotIn("let _s0", text)
        self.assertNotIn("unfold", text)
        self.assertNotIn("cases _d", text)
        self.assertNotIn("of_decide_eq_true", text)
        self.assertEqual(text.count("  refute_with_decidable"), 1)
        self.assertEqual(text.count("    [_d0 : Decidable (_atoms 0)]"), 2)
        # The clause's direction is case analysis on the clause (Or.elim),
        # not a split; only the implication's direction splits on p.
        self.assertEqual(text.count("Decidable.em (_atoms 0)"), 1)
        self.assertEqual(text.count("Decidable.byContradiction"), 1)
        for atom in ("_d1", "_d2", "_d3"):
            self.assertNotIn(atom, text)
        for offset in (2, 3):
            self.assertIn("(@rewrite_%d _atoms)" % (len(certificate["nodes"]) - offset), text)
        statement = text.split("theorem unsat", 1)[1].split(": False :=", 1)[0]
        self.assertNotIn("Decidable", statement)

    def test_rewrites_the_prover_cannot_settle_fall_back_to_the_truth_table(self):
        # An equivalence that does not hold has a satisfying assignment, which
        # the prover reaches instead of a contradiction; the exhaustive truth
        # table over every atom is emitted (and Lean rejects it, see
        # test_lean_rejects_false_rewrites_without_publication). The same
        # fallback applies when the prover runs out of its step or size
        # budget on a valid one.
        source = "(declare-const p Bool)(declare-const q Bool)(assert (or p q))(assert false)"
        certificate = make_certificate(source, [
            ("rewrite", [], "(= (or p q) (and p q))"), ("asserted", [], "false"),
        ])
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertNotIn("Iff.intro", text)
        self.assertEqual((text.count("cases _d0"), text.count("cases _d1")), (1, 1))
        self.assertIn("all_goals exact of_decide_eq_true rfl", text)
        self.assertEqual(text.count("  refute_with_decidable"), 2)
        certificate = make_certificate(source, [
            ("rewrite", [], "(= (and p q) (and q p))"), ("asserted", [], "false"),
        ])
        self.assertNotIn("cases _d", proof_to_lean.reconstruct(source, certificate))
        with patch.object(proof_to_lean, "_STRUCTURAL_REWRITE_STEPS", 1):
            text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual((text.count("cases _d0"), text.count("cases _d1")), (1, 1))
        # Parity (xor-chain reassociation) is settled only by splitting on
        # every atom, so the term doubles per xor: eight atoms stay within
        # the budgets (a 380 KB term with the structures let-named, where
        # each step restating its proposition rendered ten megabytes), nine
        # exhaust the step budget, so the truth table is emitted instead and
        # fails fast.
        for count, direct in ((6, True), (8, True), (9, False)):
            with self.subTest(atoms=count):
                atoms = ["a%d" % index for index in range(count)]
                left, right = atoms[0], atoms[-1]
                for atom in atoms[1:]:
                    left = "(xor %s %s)" % (left, atom)
                for atom in reversed(atoms[:-1]):
                    right = "(xor %s %s)" % (atom, right)
                source = "".join("(declare-const %s Bool)" % atom for atom in atoms)
                source += "(assert (or %s))(assert false)" % " ".join(atoms)
                certificate = make_certificate(source, [
                    ("rewrite", [], "(= %s %s)" % (left, right)), ("asserted", [], "false"),
                ])
                text = proof_to_lean.reconstruct(source, certificate)
                self.assertEqual("Iff.intro" in text, direct)
                self.assertEqual(text.count("cases _d"), 0 if direct else count)
                self.assertLess(len(text), 2 * proof_to_lean._STRUCTURAL_REWRITE_CHARS)

    def test_boolean_structures_expand_as_the_lean_rendering_does(self):
        # xor, Boolean ite, distinct, and and/or of fewer than two arguments
        # are expanded exactly as _formula_body renders them, so the proof
        # terms built over the structures type-check against the definitions.
        source = "".join("(declare-const %s Bool)" % atom for atom in "pqr")
        source += "(assert (or p q r))(assert false)"
        shapes = ["(xor p q)", "(xor p)", "(ite p q r)", "(distinct p q r)", "(and p)",
                  "(=> p q)", "(= p q)", "(not true)"]
        certificate = make_certificate(source, [("rewrite", [], "(= %s %s)" % (shape, shape)) for shape in shapes]
                                       + [("asserted", [], "false")])
        graph = proof_to_lean._validate_graph(source, certificate)
        _, tables = proof_to_lean._bind_input(source, graph, "propositional", 0)
        atom_indices = {decl: index for index, decl in enumerate(sorted(tables["atoms"].values()))}
        p, q, r = (("atom", index) for index in range(3))
        expected = {
            "(xor p q)": ("or", ("and", p, ("not", q)), ("and", ("not", p), q)),
            "(xor p)": p,
            "(ite p q r)": ("or", ("and", p, q), ("and", ("not", p), r)),
            "(distinct p q r)": ("and", ("not", ("iff", p, q)), ("not", ("iff", p, r)), ("not", ("iff", q, r))),
            "(and p)": p,
            "(=> p q)": ("implies", p, q), "(= p q)": ("iff", p, q), "(not true)": ("not", ("true",)),
        }
        rewrites = [node for node in range(len(graph.nodes)) if graph.kind(node) == z3.Z3_OP_PR_REWRITE]
        for shape, node in zip(shapes, rewrites):
            with self.subTest(shape=shape):
                left, right = graph.arguments(graph.conclusion(node))
                structure = proof_to_lean._boolean_structure(graph, left, atom_indices)
                self.assertEqual(structure, expected[shape])
                # The rendering of the structure is the inlined rendering of
                # the node, up to the parentheses around atoms.
                inlined = proof_to_lean._inline(graph, left, atom_indices, {})
                self.assertEqual(proof_to_lean._render_structure(structure).replace("(", "").replace(")", ""),
                                 inlined.replace("(", "").replace(")", ""))

    def test_classical_prover_refutes_over_opaque_leaves(self):
        # The cnf lemmas of theory certificates (see _cnf_lemma) refute the
        # negated clause over the Boolean structure with the theory atoms as
        # opaque leaves rendered by name. Classically, a double negation of
        # any structure is cancelled by Classical.byContradiction, a split
        # is Classical.em on an atom or a leaf, and no decidability
        # instance is needed; a bridge between two leaves is an Iff fact in
        # scope that propagation reads like any other gate.
        a, b, c = (("leaf", node, "(formula_%d _atoms _vars)" % node) for node in (3, 5, 7))
        p = ("atom", 0)

        def prove(structure, facts=()):
            prover = proof_to_lean._PropositionalProver(structure, *[fact for fact, _ in facts], classical=True)
            lines = prover.refutation(structure, facts)
            self.assertEqual(prover.needed, set())
            return None if lines is None else "\n".join(lines)

        # (not S) or c from S = (or a b) and (or (not a) b), with c bridged
        # to b: propagation alone, so no split.
        source = ("and", ("or", a, b), ("or", ("not", a), b))
        clause = ("or", ("not", source), c)
        term = prove(("not", clause), [(("iff", b, c), "_bridge")])
        self.assertIsNotNone(term)
        # Without names from the caller, the and, or and iff structures are
        # bound by tactic lets, children first, and the hypothesis is stated
        # over the names; the proof is a tactic script ending in exact.
        self.assertTrue(term.startswith(
            "let _s0 : Prop := (Or (formula_3 _atoms _vars) (formula_5 _atoms _vars))\n"
            "let _s1 : Prop := (Or (Not (formula_3 _atoms _vars)) (formula_5 _atoms _vars))\n"
            "let _s2 : Prop := (And _s0 _s1)\nlet _s3 : Prop := (Or (Not _s2) (formula_7 _atoms _vars))\n"
            "let _s4 : Prop := (Iff (formula_5 _atoms _vars) (formula_7 _atoms _vars))\n"
            "refine (fun (_f1 : (Not _s3)) => ?_)\nhave _f2 := "), term)
        self.assertTrue(term.endswith(")"), term)
        self.assertIn("\nexact (False.elim (", term)
        self.assertNotIn(";", term)
        self.assertIn("Classical.byContradiction (fun _g => ", term)
        self.assertIn("(Iff.mp _bridge _g)", term)  # c false gives b false through the bridge
        self.assertNotIn("Classical.em", term)
        self.assertNotIn("Decidable", term)
        self.assertNotIn("have _bridge", term)
        # Without the bridge, c is unrelated to b, and the prover reaches a
        # satisfying assignment after splitting.
        self.assertIsNone(prove(("not", clause)))
        # An unsatisfiable conjunction of clauses over a leaf and an atom is
        # refuted by case analysis on a true disjunction with two undetermined
        # disjuncts (Or.elim on its proof), each case closing by propagation;
        # no excluded middle is needed, and none for two leaves either.
        mixed = ("and", ("or", a, p), ("or", ("not", a), ("not", p)), ("or", a, ("not", p)), ("or", ("not", a), p))
        term = prove(("not", ("not", mixed)))
        self.assertIsNotNone(term)
        self.assertIn("(Or.elim _f", term)
        self.assertNotIn("Classical.em", term)
        self.assertNotIn("Decidable", term)
        source = ("and", ("or", a, b), ("or", ("not", a), ("not", b)), ("or", a, ("not", b)), ("or", ("not", a), b))
        term = prove(("not", ("not", source)))
        self.assertIsNotNone(term)
        self.assertNotIn("Classical.em", term)
        prover = proof_to_lean._PropositionalProver(mixed, ("false",))
        lines = prover.implication(mixed, ("false",))
        self.assertIsNotNone(lines)
        term = "\n".join(lines)
        self.assertNotIn("Decidable", term)
        self.assertEqual(prover.needed, set())
        # A target that no assumed disjunction settles splits on an atom:
        # Decidable.em on the atom (a leaf is never split), recorded as
        # needed, or Classical.em on an atom or a leaf in classical mode.
        # The split is a refine with one hole per case and a bullet each.
        for structure, split in ((("or", p, ("not", p)), "Decidable.em (_atoms 0)"),):
            prover = proof_to_lean._PropositionalProver(("true",), structure)
            lines = prover.implication(("true",), structure)
            self.assertIsNotNone(lines)
            term = "\n".join(lines)
            self.assertIn("\nrefine (Or.elim (%s) (fun _f3 => ?_) (fun _f6 => ?_))\n· have " % split, term)
            self.assertEqual(sum(line.startswith("· ") for line in lines), 2)
            self.assertEqual(lines[-1], "  exact _f7")
            self.assertEqual(prover.needed, {0})
        for operand, split in ((p, "(_atoms 0)"), (a, "(formula_3 _atoms _vars)")):
            structure = ("or", ("and", operand, operand), ("not", operand))
            prover = proof_to_lean._PropositionalProver(("true",), structure, classical=True)
            lines = prover.implication(("true",), structure)
            self.assertIsNotNone(lines)
            term = "\n".join(lines)
            self.assertIn("\nrefine (Or.elim (Classical.em %s)" % split, term)
            self.assertEqual(prover.needed, set())
            # The disjunction of an operand and its negation is no case of
            # an implication: it is one of its facts, by excluded middle.
            structure = ("or", operand, ("not", operand))
            prover = proof_to_lean._PropositionalProver(("true",), structure, classical=True)
            term = "\n".join(prover.implication(("true",), structure))
            self.assertNotIn("refine (Or.elim", term)
            self.assertIn(" := (Or.elim (Classical.em %s) (fun _g => (Or.inl _g)) (fun _g => (Or.inr _g)))\n"
                          % split, term)
            self.assertEqual(prover.needed, set())
        self.assertIsNone(proof_to_lean._PropositionalProver(("true",), ("or", a, ("not", a))).implication(
            ("true",), ("or", a, ("not", a))))  # a leaf is not split without classical mode

    def test_prover_drops_splits_and_steps_the_proof_does_not_use(self):
        # The search splits a true disjunction whenever propagation stops,
        # the one with the fewest open disjuncts and earliest indexed first,
        # whether or not the conflict involves it. Here (x or y) is split
        # first, and its first branch refutes the four clauses over a and b
        # without x: that branch proves the goal before the split, so the
        # split and its branch for y are dropped (backjumping), and the
        # steps that propagation wrote but the proof does not use are gone.
        x, y, a, b = (("leaf", node, "(formula_%d _atoms _vars)" % node) for node in (2, 4, 6, 8))
        clauses = ("and", ("or", x, y), ("or", a, b), ("or", ("not", a), b), ("or", a, ("not", b)),
                   ("or", ("not", a), ("not", b)))
        prover = proof_to_lean._PropositionalProver(clauses, classical=True)
        lines = prover.refutation(clauses)
        self.assertIsNotNone(lines)
        term = "\n".join(lines)
        self.assertEqual(term.count("refine (Or.elim"), 1, term)  # one split, over the clauses on a and b
        proof = term.split("refine (fun (_f1", 1)[1]
        self.assertNotIn("_f1.1", proof)  # (x or y) is neither projected nor split
        self.assertNotIn("Or.elim _f2 ", proof)
        defined = re.findall(r"have (_f\d+)", term)
        for name in defined:
            self.assertRegex(term.split("have %s " % name, 1)[1], r"\b%s\b" % name, term)
        # Every have is used, the ones before a case analysis by a branch.
        self.assertEqual(proof_to_lean._needed_lines(
            ["have _f2 := _f1.1", "have _f3 := _f1.2", "exact (False.elim (_f3 _f9))"]),
            (["have _f3 := _f1.2", "exact (False.elim (_f3 _f9))"], {"_f1", "_f9"}))
        kept, used = proof_to_lean._needed_lines(
            ["have _f2 := _f1.1", "have _f3 := _f1.2", "have _f4 := _f1.3",
             "refine (Or.elim _f2 (fun _f5 => ?_) (fun _f6 => ?_))"],
            (["· exact (_f5 _f3)", "· exact _f6"], {"_f3", "_f5", "_f6"}))
        self.assertEqual(kept, ["have _f2 := _f1.1", "have _f3 := _f1.2",
                                "refine (Or.elim _f2 (fun _f5 => ?_) (fun _f6 => ?_))", "· exact (_f5 _f3)",
                                "· exact _f6"])
        self.assertIn("_f1", used)
        self.assertNotIn("_f2", used)
        # An inline step (a refutation of a wide false disjunction's
        # disjunct) is written in its use when it has one: not when a later
        # line uses it twice, nor when a branch uses it. One written in
        # another is written where that one is.
        lines = ["have _f3 := (mt (@Or.inr _ _) _f1)", "have _f4 := (mt (@Or.inl _ _) _f3)",
                 "have _f5 := (mt (@Or.inl _ _) _f1)", "have _f6 := (mt (@Or.inl _ _) _f1)",
                 "have _f7 := (resolve_second (resolve_second _f2 _f4) _f5)"]
        self.assertEqual(proof_to_lean._needed_lines(lines + ["exact (False.elim (_f7 _f5))"],
                                                     inline={"_f3", "_f4", "_f5", "_f6"}),
                         (["have _f5 := (mt (@Or.inl _ _) _f1)",
                           "have _f7 := (resolve_second (resolve_second _f2 (mt (@Or.inl _ _) (mt (@Or.inr _ _) _f1)))"
                           " _f5)", "exact (False.elim (_f7 _f5))"], {"_f1", "_f2"}))
        kept, used = proof_to_lean._needed_lines(lines + ["refine (Or.elim _f7 (fun _f8 => ?_) (fun _f9 => ?_))"],
                                                 (["· exact (_f8 _f6)", "· exact (_f9 _f5)"], {"_f5", "_f6"}),
                                                 inline={"_f3", "_f4", "_f5", "_f6"})
        self.assertEqual(kept[:3], ["have _f5 := (mt (@Or.inl _ _) _f1)", "have _f6 := (mt (@Or.inl _ _) _f1)",
                                    "have _f7 := (resolve_second (resolve_second _f2 (mt (@Or.inl _ _) "
                                    "(mt (@Or.inr _ _) _f1))) _f5)"])
        self.assertEqual(used, {"_f1", "_f2", "_f8", "_f9"})  # the branch hypotheses too (see _prove)

    def test_prover_searches_again_over_the_gates_an_unsat_core_needs(self):
        # A cnf lemma refutes an assertion with a disjunction per time step
        # (SMT-LIB QF_IDL planning plan-21) and a clause Z3 derived from one
        # step's disjunction. The search splits the true disjunction with
        # the fewest open disjuncts, earliest first, so it went through the
        # cases of every earlier step, each propagating that case's
        # conjunction, and ran out of its budget before reaching the step
        # the clause is about. z3's unsat core of the propositional
        # abstraction (_relevant_structures) names the gates a refutation
        # needs, and the search restricted to them splits that step alone.
        # Lean checks the refutation in test_proof_to_lean_integration.
        structure, steps, source = time_step_clause()

        def refute(relevant=None):
            prover = proof_to_lean._PropositionalProver(structure, classical=True, relevant=relevant)
            return prover, prover.refutation(structure)

        with patch.object(proof_to_lean, "_STRUCTURAL_REWRITE_CHARS", 3000):
            prover, lines = refute()
            self.assertIsNone(lines)
            self.assertTrue(prover._exhausted())
            relevant = proof_to_lean._relevant_structures(prover.order, [structure])
            self.assertIsNotNone(relevant)
            self.assertFalse(relevant & set(steps))
            self.assertIn(source[-1], relevant)
            prover, lines = refute(relevant)
        self.assertIsNotNone(lines)
        term = "\n".join(lines)
        self.assertNotIn("Classical.em", term)  # no atom split
        self.assertEqual(term.count("refine (Or.elim _f"), 1, term)  # one case split, over the clause's step
        # A satisfiable abstraction has no core; one z3 does not decide
        # within the resource limit neither.
        self.assertIsNone(proof_to_lean._relevant_structures(prover.order, [source]))
        with patch.object(proof_to_lean, "_RELEVANCE_RLIMIT", 1):
            self.assertIsNone(proof_to_lean._relevant_structures(prover.order, [structure]))
        with self.assertRaisesRegex(ValueError, "classical"):
            proof_to_lean._PropositionalProver(structure, relevant=relevant)

    def test_restricted_search_splits_the_inputs_of_the_relevant_gates(self):
        # A gate outside the relevant set does not propagate: the core does
        # not need its definition, so for the refutation it is an input
        # like an atom, and the search splits it (Classical.em on its name)
        # when propagation and the case splits stop. Here g <-> h and
        # g <-> not h refute each other whatever g and h denote; their
        # atoms are read by no relevant gate and are never split. Lean
        # checks the refutation in test_proof_to_lean_integration.
        structure, relevant, g = gate_inputs()
        prover = proof_to_lean._PropositionalProver(structure, classical=True, relevant=relevant)
        lines = prover.refutation(structure)
        self.assertIsNotNone(lines)
        term = "\n".join(lines)
        self.assertIn("refine (Or.elim (Classical.em %s)" % prover.named[g], term)
        self.assertNotIn("Classical.em (_atoms", term)

    def test_sweep_relates_two_forms_of_a_formula_gate_by_gate(self):
        # A cnf lemma whose search gives up is swept (_PropositionalProver.
        # sweep): the gates of the assertion and of the clause Z3 logged
        # over its rewriter's form are put in classes, each named gate is
        # linked to the representative or the canonical gate of its class,
        # and each link is a theorem proved over the few gates between its
        # ends. Lean checks the declarations in test_proof_to_lean_integration.
        def sweep(count, **options):
            clause, names = swept_frames(count, **options)
            prover = proof_to_lean._PropositionalProver(("not", clause), classical=True, names=names, joined=[],
                                                        scope=("lemma", " _atoms"))
            return clause, prover, prover.sweep(("not", clause), [])

        clause, prover, (declarations, refutation) = sweep(3)
        first, second = clause[1][1], clause[2]
        # The two forms and their frames share classes; the classes follow
        # the rewriter: (ite p false e) is (and (not p) e), (ite q true a)
        # is (or q a), and the conjunction is the flat set of its members.
        self.assertEqual(prover.classes[first], prover.classes[second])
        for outer, rewritten in zip(first[1:], reversed(second[1:])):
            self.assertEqual(prover.classes[outer], prover.classes[rewritten])
            self.assertEqual(prover.classes[outer[2][2]], prover.classes[rewritten[2]])
        self.assertEqual(len(prover.keys[prover.classes[first]][1]), 6)
        # The canonical gates are definitions, stated before the links; a
        # link is an Iff between a gate and its class's gate or
        # representative, and a fact of the later ones by its name.
        kinds = [statement is None for _, statement, _ in declarations]
        self.assertEqual(kinds, sorted(kinds, reverse=True))
        self.assertTrue(all(name.startswith("lemma_k") for name, statement, _ in declarations if statement is None))
        links = [(name, statement, lines) for name, statement, lines in declarations if statement is not None]
        self.assertEqual([name for name, _, _ in links], sorted((name for name, _, _ in links),
                                                                 key=lambda name: int(name[7:])))
        for name, statement, lines in links:
            self.assertTrue(name.startswith("lemma_s") and statement.startswith("(Iff ("), (name, statement))
            self.assertEqual(lines[0][:17], "refine Iff.intro ")
            later = int(name[7:])
            self.assertTrue(all(int(used) < later for line in lines for used in re.findall(r"lemma_s(\d+)", line)))
        text = "\n".join(refutation)
        self.assertIn("(lemma_s", text)  # the clause is refuted through the links of the two forms
        self.assertNotIn("Classical.em", text)
        # The declarations grow linearly with the frames, and so do their
        # characters: one canonical gate over all frames, the rest per frame.
        sizes = {}
        for count in (4, 8, 16):
            _, _, (declarations, _) = sweep(count)
            sizes[count] = (len(declarations), sum(len(statement or "") + sum(map(len, lines))
                                                   for _, statement, lines in declarations))
        self.assertEqual(sizes[16][0] - sizes[8][0], 2 * (sizes[8][0] - sizes[4][0]))
        self.assertLess(sizes[16][1], 2.5 * sizes[8][1])
        # A clause that does not hold is not refuted, and a link the
        # classes do not give is proved only if it holds: the classes are
        # hints, the searches are what is stated.
        self.assertIsNone(sweep(3, extra=True)[2])
        clause, names = swept_frames(3)
        prover = proof_to_lean._PropositionalProver(("not", clause), classical=True, names=names, joined=[],
                                                    scope=("lemma", " _atoms"))
        wrong = ("iff", clause[1][1][1], clause[2][1])  # the first frame of one form, the last of the other
        prover._index(wrong)
        prover.links.insert(0, wrong)
        declarations, _ = prover.sweep(("not", clause), [])
        self.assertNotIn(prover._render(wrong), [statement for _, statement, _ in declarations])
        self.assertIn(wrong[1], prover.failed)
        # A sweep states its links outside the proof: it needs the caller's names.
        with self.assertRaises(ValueError):
            proof_to_lean._PropositionalProver(("not", clause), classical=True, joined=[])

    def test_sweep_ties_a_named_gate_a_link_reads_through(self):
        # A named gate that stands for its class has no link, and a search
        # takes it for an input, as it takes an atom. The link of a frame
        # of opened_frames needs what is under it (the unnamed branch of
        # the ite it is tied to is read through): when a link's search
        # fails, the named gates it met without a fact are tied to their
        # canonical gates (_open) and the search is repeated.
        def sweep(count):
            clause, names = opened_frames(count)
            prover = proof_to_lean._PropositionalProver(("not", clause), classical=True, names=names, joined=[],
                                                        scope=("lemma", " _atoms"))
            return clause, prover, prover.sweep(("not", clause), [])

        clause, prover, found = sweep(3)
        self.assertIsNotNone(found)
        self.assertEqual(prover.failed, set())
        conjunctions = [frame[1] for frame in clause[1][1][1:]]
        self.assertTrue(all(conjunction in prover.gates for conjunction in conjunctions))
        self.assertIn("(lemma_s", "\n".join(found[1]))
        with patch.object(proof_to_lean._PropositionalProver, "_open", lambda self, untied, blocks: False):
            clause, prover, found = sweep(3)
        self.assertIsNone(found)
        self.assertNotEqual(prover.failed, set())
        self.assertFalse(any(conjunction in prover.gates for conjunction in conjunctions))

    def test_sweep_gives_up_beyond_its_limits(self):
        # A link's search has its own limits; the sweep as a whole has two.
        # n nested conjunctions have and classes of 2 to n members: beyond
        # _SWEEP_MEMBERS members the formula is not swept (the thousand
        # nested ands of QF_IDL FISCHER6-4-ninc have two million; their
        # sweep took half an hour without an end, and now none of the
        # time). And a sweep stops once its links and its failed searches
        # have written more than it may (_SWEEP_CHARS for the sweeps of a
        # file), not after the last link: here over thirty frames, four
        # links each. The limits as they are, on a conjunction a thousand
        # deep: test_proof_to_lean_integration (its structures are too deep
        # for an interpreter that does not cache the hash of a tuple).
        def sweep(family, count, **options):
            clause, names = family(count)
            prover = proof_to_lean._PropositionalProver(("not", clause), classical=True, names=names, joined=[],
                                                        scope=("lemma", " _atoms"))
            return prover, prover.sweep(("not", clause), [], **options)

        prover, found = sweep(swept_frames, 30)
        self.assertIsNotNone(found)
        links, written = len(prover.proved), prover.spent
        declarations = sum(len(statement or "") + sum(map(len, lines)) for _, statement, lines in found[0])
        self.assertTrue(declarations <= written < 2 * declarations, (declarations, written))
        self.assertIsNotNone(sweep(swept_frames, 30, chars=written)[1])
        prover, found = sweep(swept_frames, 30, chars=written // 2)
        self.assertIsNone(found)
        self.assertTrue(0 < len(prover.proved) < links, len(prover.proved))
        self.assertLess(prover.spent, written // 2 + proof_to_lean._SWEEP_LINK_CHARS)
        with patch.object(proof_to_lean, "_SWEEP_CHARS", written // 2):  # the default of chars
            self.assertIsNone(sweep(swept_frames, 30)[1])
        prover, found = sweep(nested_conjunction, 30)
        self.assertIsNotNone(found)
        members = sum(range(2, 31)) + 30 * 2  # the nested ands' classes and those of the thirty ors
        self.assertEqual(prover.members, members)
        with patch.object(proof_to_lean, "_SWEEP_MEMBERS", members - 1):
            prover, found = sweep(nested_conjunction, 30)
            self.assertIsNone(found)
            self.assertIsNone(prover.links)
            self.assertEqual(prover.proved, {})
        with patch.object(proof_to_lean, "_SWEEP_MEMBERS", members):
            self.assertIsNotNone(sweep(nested_conjunction, 30)[1])

    def test_sweep_reads_through_the_gates_inside_a_nested_conjunction(self):
        # An and whose parents are all ands has its class flattened into
        # theirs: it is not linked (_swept_structures, `inner`) and a search
        # reads through it. With a link for every prefix of a conjunction
        # nested n deep, each to a canonical gate of the prefix's width, a
        # sweep wrote 0.2, 0.9, and 3.6 million characters for 50, 100, and
        # 200 levels, and 15 of the 16 million a file may hold for 400
        # (QF_IDL qlock-4-10-8, whose one assertion nests 395, got no
        # further than 316). Now the outermost and is tied to the flat
        # conjunction by one link, proved through the chain.
        def sweep(clause, names):
            prover = proof_to_lean._PropositionalProver(("not", clause), classical=True, names=names, joined=[],
                                                        scope=("lemma", " _atoms"))
            return prover, prover.sweep(("not", clause), [])

        spent = {}
        for count in (50, 100, 200):
            clause, names = nested_conjunction(count)
            prover, (declarations, refutation) = sweep(clause, names)
            nested, flat = clause[1][1], clause[2]
            self.assertEqual(len(prover.inner), count - 2)  # every nested and but the outermost
            self.assertNotIn(nested, prover.inner)
            self.assertEqual(prover.failed, set())
            self.assertEqual(prover.definitions, [])  # no canonical gate: the two forms are the ends of the link
            (name, statement, lines), = declarations
            self.assertEqual(statement, "(Iff %s %s)" % (names[flat], names[nested]))
            self.assertIn("(%s _atoms)" % name, "\n".join(refutation))
            self.assertLess(len(lines), 5 * count)
            spent[count] = prover.spent
        self.assertLess(spent[200], 2.5 * spent[100])
        self.assertLess(spent[100], 2.5 * spent[50])
        self.assertLess(spent[200], 50000)
        # An and that is also under a gate of another kind is tied as
        # before: what is outside its and parents may need it as a whole.
        a, b, c, d = (("atom", index) for index in range(4))
        inside = ("and", a, b)  # its canonical gate is (and b a): the flat conjunction is read first
        conjunction, disjunction, flat = ("and", inside, c), ("or", inside, d), ("and", c, b, a)
        clause = ("or", flat, ("not", conjunction), ("not", disjunction))
        names = {structure: "(n%d _atoms)" % index
                 for index, structure in enumerate([inside, conjunction, disjunction, flat, clause])}
        prover, found = sweep(clause, names)
        self.assertIsNotNone(found)
        self.assertEqual(prover.inner, set())
        self.assertIn(inside, prover.proved)

    def test_sweep_refutes_a_clause_simplified_under_a_unit_rounds_further_down(self):
        # The refutation of a swept clause reads the gates above the links,
        # the operands of the canonical gates it meets tied a few rounds
        # down, and what is below that is an input. When Z3 logged the
        # clause over the formula simplified under a unit, no gate of one
        # form is in a class with a gate of the other, and the two meet
        # only at the atoms: the search ends in an assignment of the inputs
        # at the cut. It is then repeated a round further down, up to
        # _SWEEP_DEPTH rounds, each with its openings (QF_IDL qlock-4-10-8
        # and -9: five rounds; with the three there were, their lemmas were
        # left to the unfolded fallback, which ran out of heartbeats).
        searches, read = [], []
        refutation = proof_to_lean._PropositionalProver.refutation

        def counted(self, structure, facts=()):
            searches.append(len(self.relevant))
            read.append((frozenset(self.relevant), tuple(facts)))
            return refutation(self, structure, facts)

        def sweep(depth, family=simplified_under_a_unit):
            del searches[:], read[:]
            clause, names = family(depth)
            prover = proof_to_lean._PropositionalProver(("not", clause), classical=True, names=names, joined=[],
                                                        scope=("lemma", " _atoms"))
            with patch.object(proof_to_lean._PropositionalProver, "refutation", counted):
                return prover, prover.sweep(("not", clause), [])

        rounds, openings = proof_to_lean._SWEEP_ROUNDS[-1], proof_to_lean._SWEEP_OPENINGS
        self.assertLess(rounds, proof_to_lean._SWEEP_DEPTH)
        for depth in (1, 2, 3, 4):
            prover, found = sweep(depth)
            self.assertIsNotNone(found, depth)
            self.assertEqual(prover.links, [])
            self.assertNotIn("Classical.em", "\n".join(found[1]))
            self.assertEqual(searches, sorted(searches))  # each search reads at least the gates of the one before
            self.assertEqual(len(set(read)), len(read))  # and never the gates and facts of one that failed
            if depth > 1:
                self.assertGreater(len(searches), openings)
        # Beyond the last round the clause is left to the lemma's other
        # proofs, after a bounded number of searches.
        prover, found = sweep(5)
        self.assertIsNone(found)
        self.assertLessEqual(len(searches), openings * (proof_to_lean._SWEEP_DEPTH - rounds + 1))
        self.assertEqual(len(set(read)), len(read))
        # A round further down that meets no gate the search before did not
        # read, and nothing to open, is not searched: a clause that does
        # not hold costs the searches of its openings, not one more for
        # every round (eight searches, the last six the same one).
        prover, found = sweep(30, lambda count: swept_frames(count, extra=True))
        self.assertIsNone(found)
        self.assertEqual(len(prover.proved), 92)  # the links of the frames, and what the refutation opened
        self.assertEqual(len(set(read)), len(read))
        self.assertLessEqual(len(searches), openings)
        with patch.object(proof_to_lean, "_SWEEP_DEPTH", rounds):  # as it was
            self.assertIsNotNone(sweep(1)[1])
            self.assertIsNone(sweep(2)[1])
            self.assertLessEqual(len(searches), openings)
        # A search that runs out of its limits is not repeated further
        # down: more gates do not make it shorter.
        with patch.object(proof_to_lean, "_STRUCTURAL_REWRITE_STEPS", 2):
            self.assertIsNone(sweep(3)[1])
            self.assertLessEqual(len(searches), openings)

    def test_sweep_classes_follow_the_rewriter(self):
        # The classes of _swept_structures on single rules: equal classes
        # for a formula and what Z3's rewriter makes of it, distinct ones
        # for formulas that differ. Joined leaves share a class, or have
        # complementary ones.
        a, b, c = (("atom", index) for index in range(3))
        x, y, z = (("leaf", node, "(formula_%d _atoms _vars)" % node) for node in (3, 5, 7))
        true, false = ("true",), ("false",)

        def ite(condition, then, other):
            return ("or", ("and", condition, then), ("and", ("not", condition), other))

        same = [(ite(a, false, true), ("not", a)), (ite(a, true, false), a), (ite(a, false, b), ("and", ("not", a), b)),
                (ite(a, true, b), ("or", a, b)), (ite(a, b, true), ("or", ("not", a), b)),
                (ite(a, b, false), ("and", a, b)), (ite(a, b, a), ("and", a, b)), (ite(a, a, b), ("or", a, b)),
                (ite(a, b, ("not", b)), ("iff", a, b)), (ite(true, b, c), b), (ite(a, b, b), b),
                (ite(("not", a), b, c), ite(a, c, b)), (ite(a, b, c), ("or", ("and", b, a), ("and", c, ("not", a)))),
                (("and", a, ("and", b, c)), ("and", ("and", c, a), b, true)), (("or", a, ("or", b, false)), ("or", b, a)),
                (("and", a, ("not", a), b), false), (("or", b, ("not", b)), true), (("not", ("not", a)), a),
                (("implies", a, b), ("or", ("not", a), b)), (("iff", a, false), ("not", a)), (("iff", true, a), a),
                (("iff", ("not", a), b), ("not", ("iff", b, a))), (("iff", ("not", a), ("not", b)), ("iff", a, b)),
                (("and", x, a), ("and", a, y)), (("or", x, z), true), (("iff", y, ("not", z)), true)]
        differ = [(("and", a, b), ("or", a, b)), (ite(a, b, c), ite(a, c, b)), (("iff", a, b), ("iff", a, c)),
                  (("not", ("and", a, b)), ("or", ("not", a), ("not", b))), (x, c)]
        joined = [("iff", x, y), ("iff", x, ("not", z))]
        roots = [side for pair in same + differ for side in pair]
        prover = proof_to_lean._PropositionalProver(*roots, *joined, classical=True, names={}, joined=joined,
                                                    scope=("lemma", ""))
        for left, right in same:
            self.assertEqual(prover.classes[left], prover.classes[right], (left, right))
        for left, right in differ:
            self.assertNotEqual(prover.classes[left], prover.classes[right], (left, right))

    def test_structural_rule_signatures_are_checked(self):
        source = "(declare-const p Bool)(declare-const q Bool)"
        source += "(assert (= p p))(assert (and p q))(assert (not (or p q)))(assert false)"
        rules = [
            ("refl", [], "(= p p)"), ("symm", [0], "(= p p)"),
            ("trans", [0, 0], "(= p p)"),
            ("iff-true", [0], "(= (= p p) true)"),
            ("iff-false", [2], "(= (or p q) false)"),
            ("monotonicity", [0], "(= (not p) (not p))"),
            ("and-elim", [1], "p"), ("not-or-elim", [2], "(not p)"),
        ]
        for rule, premises, conclusion in rules:
            original = make_certificate(source, [
                (rule, premises, conclusion), ("asserted", [], "false"),
            ])
            for key, value in [("name", "forged"), ("domain", []),
                               ("domain", ["Proof"]), ("domain", ["Bool", "Bool"])]:
                with self.subTest(rule=rule, key=key, value=value):
                    certificate = copy.deepcopy(original)
                    declaration = next(decl for decl in certificate["declarations"] if decl["name"] == rule)
                    declaration[key] = value
                    with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid " + rule):
                        proof_to_lean.reconstruct(source, certificate)
        for rule, premises in [
            ("refl", [0]), ("symm", []), ("symm", [0, 0]),
            ("trans", [0]), ("trans", [0, 0, 0]),
            ("iff-true", []), ("iff-true", [0, 0]),
            ("iff-false", []), ("iff-false", [2, 2]),
            ("and-elim", []), ("and-elim", [1, 1]),
            ("not-or-elim", []), ("not-or-elim", [2, 2]),
        ]:
            with self.subTest(rule=rule, premises=premises):
                certificate = make_certificate(source, [
                    (rule, premises, "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid " + rule):
                    proof_to_lean.reconstruct(source, certificate)

    def test_incorrect_equivalence_steps_are_rejected_even_when_unused(self):
        source = "".join("(declare-const %s Bool)" % atom for atom in "pqr")
        source += """\
(assert (= p q))(assert (= q r))(assert (= r q))
(assert (=> p q))(assert (=> q r))(assert false)
"""
        for rule, premises, conclusion in [
            ("refl", [], "(= p q)"), ("refl", [], "(=> p p)"),
            ("symm", [0], "(= p q)"), ("symm", [0], "(= q r)"),
            ("symm", [3], "(=> q p)"), ("symm", [3], "(= q p)"),
            ("trans", [0, 1], "(= p q)"), ("trans", [0, 2], "(= p r)"),
            ("trans", [1, 0], "(= p r)"), ("trans", [3, 4], "(= p r)"),
            ("trans", [0, 1], "(=> p r)"),
        ]:
            with self.subTest(rule=rule, premises=premises, conclusion=conclusion):
                certificate = make_certificate(source, [
                    (rule, premises, conclusion), ("asserted", [], "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, rule):
                    proof_to_lean.reconstruct(source, certificate)

    def test_iff_constant_steps_validate_the_fact_and_both_endpoints(self):
        source = "(declare-const p Bool)(declare-const q Bool)"
        source += "(assert p)(assert (not q))(assert (not (not p)))(assert false)"
        for rule, premise, conclusion in [
            ("iff-true", 0, "(= q true)"), ("iff-true", 0, "(= p false)"),
            ("iff-true", 0, "(= true p)"), ("iff-true", 0, "(=> p true)"),
            ("iff-true", 1, "(= q true)"), ("iff-true", 0, "true"),
            ("iff-false", 0, "(= p false)"), ("iff-false", 1, "(= p false)"),
            ("iff-false", 1, "(= q true)"), ("iff-false", 1, "(= false q)"),
            ("iff-false", 2, "(= p false)"), ("iff-false", 1, "false"),
        ]:
            with self.subTest(rule=rule, premise=premise, conclusion=conclusion):
                certificate = make_certificate(source, [
                    (rule, [premise], conclusion), ("asserted", [], "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, rule):
                    proof_to_lean.reconstruct(source, certificate)

    def test_transitivity_star_signatures_are_checked(self):
        source = "(declare-const p Bool)(declare-const q Bool)"
        source += "(assert (= p q))(assert false)"
        original = make_certificate(source, [
            ("trans*", [0], "(= p q)"), ("asserted", [], "false"),
        ])
        for key, value in [
            ("name", "trans"), ("domain", []), ("domain", ["Proof"]),
            ("domain", ["Bool", "Bool"]), ("domain", ["Proof", "Bool", "Proof"]),
            ("range", "Bool"), ("parameters", [1]),
        ]:
            with self.subTest(key=key, value=value):
                certificate = copy.deepcopy(original)
                declaration = next(decl for decl in certificate["declarations"] if decl["name"] == "trans*")
                declaration[key] = value
                with self.assertRaises(proof_to_lean.ReconstructionError):
                    proof_to_lean.reconstruct(source, certificate)

    def test_invalid_transitivity_star_steps_are_rejected_even_when_unused(self):
        source = "".join("(declare-const %s Bool)" % atom for atom in "pqrs")
        source += "(assert (= p q))(assert (= r s))(assert (=> q r))(assert false)"
        for premises, conclusion in [
            ([], "(= p q)"), ([0], "(= p r)"), ([0, 1], "(= p s)"),
            ([0, 1], "(= p r)"), ([0, 2], "(= p q)"),
            ([2], "(= p p)"), ([0, 3], "(= p q)"),
            ([0], "(=> p q)"), ([0], "p"), ([0], "false"),
        ]:
            with self.subTest(premises=premises, conclusion=conclusion):
                certificate = make_certificate(source, [
                    ("trans*", premises, conclusion), ("asserted", [], "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, r"trans\*"):
                    proof_to_lean.reconstruct(source, certificate)

    def test_transitivity_star_uses_only_supplied_equivalence_paths(self):
        atoms = "pqr"
        edges = [("p", "q"), ("r", "q"), ("p", "r")]
        source = "".join("(declare-const %s Bool)" % atom for atom in atoms)
        source += "".join("(assert (= %s %s))" % edge for edge in edges) + "(assert false)"
        for selected in itertools.product([False, True], repeat=len(edges)):
            premises = [index for index in reversed(range(len(edges))) if selected[index]]
            for left, right in itertools.product(atoms, repeat=2):
                reachable = {left}
                for _ in atoms:
                    for index in premises:
                        first, second = edges[index]
                        if first in reachable or second in reachable:
                            reachable.update((first, second))
                certificate = make_certificate(source, [
                    ("trans*", premises, "(= %s %s)" % (left, right)),
                    ("asserted", [], "false"),
                ])
                with self.subTest(premises=premises, left=left, right=right):
                    if right in reachable:
                        proof_to_lean.reconstruct(source, certificate)
                    else:
                        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "no equivalence path"):
                            proof_to_lean.reconstruct(source, certificate)

    def test_transitivity_star_preserves_hypotheses_from_unused_evidence(self):
        source = "".join("(declare-const %s Bool)" % atom for atom in "pqrs")
        source += "(assert (= p q))(assert p)(assert (not q))(assert (= r s))"
        for hypothesis in ["(= r s)", "(= p q)"]:
            with self.subTest(hypothesis=hypothesis):
                certificate = make_certificate(source, [
                    ("hypothesis", [], hypothesis),
                    ("trans*", [0, 4], "(= p q)"),
                    ("mp", [1, 5], "q"),
                    ("unit-resolution", [2, 6], "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "undischarged hypotheses"):
                    proof_to_lean.reconstruct(source, certificate)
        source = LITERAL + "(declare-const r Bool)(declare-const s Bool)(assert (= r s))"
        certificate = make_certificate(source, [
            ("hypothesis", [], "(= r s)"),
            ("trans*", [3], "(= p p)"),
            ("mp", [0, 4], "p"),
            ("unit-resolution", [1, 5], "false"),
        ])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "undischarged hypotheses"):
            proof_to_lean.reconstruct(source, certificate)

    def test_invalid_transitivity_star_never_publishes_a_proof(self):
        source = "".join("(declare-const %s Bool)" % atom for atom in "pqr")
        source += "(assert (= p q))(assert p)(assert (not r))"
        certificate = make_certificate(source, [
            ("trans*", [0], "(= p r)"),
            ("mp", [1, 3], "r"),
            ("unit-resolution", [2, 4], "false"),
        ])
        with tempfile.TemporaryDirectory() as directory, \
                patch.object(proof_to_lean.subprocess, "run") as checker:
            output = Path(directory) / "proof.lean"
            output.write_text("previous artifact")
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "no equivalence path"):
                proof_to_lean.check_and_write(source, certificate, output)
            checker.assert_not_called()
            self.assertEqual(output.read_text(), "previous artifact")
            self.assertEqual(list(Path(directory).iterdir()), [output])

    def test_monotonicity_requires_matching_heads_and_oriented_evidence(self):
        source = "".join("(declare-const %s Bool)" % atom for atom in "pqrs")
        source += "(assert (= p q))(assert (= r s))(assert (=> p q))(assert (= q p))(assert false)"
        for premises, conclusion in [
            ([0], "(= (and p r) (or q r))"),
            ([0], "(= (or p r) (or q r s))"),
            ([], "(= (not p) (not q))"),
            ([3], "(= (not p) (not q))"),
            ([2], "(= (not p) (not q))"),
            ([0], "(= (and p r) (and q s))"),
            ([0, 1], "(= (and p r) (and s q))"),
            ([0], "(=> (not p) (not q))"),
            ([0], "(= p q)"),
        ]:
            with self.subTest(premises=premises, conclusion=conclusion):
                certificate = make_certificate(source, [
                    ("monotonicity", premises, conclusion), ("asserted", [], "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "monotonicity"):
                    proof_to_lean.reconstruct(source, certificate)

    def test_monotonicity_reuses_argument_evidence_without_atom_cases(self):
        source = "".join("(declare-const %s Bool)" % atom for atom in "pqrs")
        source += "(assert (= p q))(assert (= r s))"
        source += "(assert (and p r p q))(assert (not (and q s q q)))"
        certificate = make_certificate(source, [
            ("monotonicity", [1, 0, 0], "(= (and p r p q) (and q s q q))"),
            ("mp", [2, 4], "(and q s q q)"),
            ("unit-resolution", [5, 3], "false"),
        ])
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertEqual(text.count("and_congr"), 3)
        self.assertNotIn("cases _d", text)
        self.assertNotIn("refute_with_decidable", text)

    def test_elimination_requires_an_immediate_operand(self):
        source = "".join("(declare-const %s Bool)" % atom for atom in "pqr")
        source += """\
(assert (and p q r))(assert (not (or p q r)))
(assert (and (and p q) r))(assert (not (or (or p q) r)))
(assert (or p q r))(assert (not p))(assert false)
"""
        for rule, premise, conclusion in [
            ("and-elim", 0, "(and p q)"), ("and-elim", 0, "(not p)"),
            ("and-elim", 2, "p"), ("and-elim", 4, "p"),
            ("not-or-elim", 1, "p"), ("not-or-elim", 1, "(not (and p q))"),
            ("not-or-elim", 3, "(not p)"), ("not-or-elim", 4, "(not p)"),
            ("not-or-elim", 5, "(not p)"),
        ]:
            with self.subTest(rule=rule, premise=premise, conclusion=conclusion):
                certificate = make_certificate(source, [
                    (rule, [premise], conclusion), ("asserted", [], "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, rule):
                    proof_to_lean.reconstruct(source, certificate)

    def test_invalid_structural_step_never_replaces_an_artifact(self):
        source = LITERAL + "(assert false)"
        certificate = make_certificate(source, [
            ("symm", [0], "(= p p)"), ("asserted", [], "false"),
        ])
        with tempfile.TemporaryDirectory() as directory, \
                patch.object(proof_to_lean.subprocess, "run") as checker:
            output = Path(directory) / "proof.lean"
            output.write_text("previous artifact")
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "symm"):
                proof_to_lean.check_and_write(source, certificate, output)
            checker.assert_not_called()
            self.assertEqual(output.read_text(), "previous artifact")
            self.assertEqual(list(Path(directory).iterdir()), [output])

    def test_one_argument_xor_is_its_argument_and_no_other_arity_passes(self):
        # Z3's parser accepts (xor p), its rewriter reads it as p, and n-ary
        # xor is binarized; the reconstructor renders the unary node as its
        # argument (so the legacy core's rewrite (= (xor p) p) is an
        # identity) and rejects every other arity than one and two.
        certificate = proof_certificate.export_certificate(UNARY_XOR)
        self.assertGreaterEqual(certificate["rule_counts"]["rewrite"], 3)
        with patch.object(z3.Solver, "check", side_effect=AssertionError("solver oracle invoked")):
            text = proof_to_lean.reconstruct(UNARY_XOR, certificate)
        xor = next(index for index, decl in enumerate(certificate["declarations"])
                   if decl["kind"] == z3.Z3_OP_XOR)
        unary = [index for index, node in enumerate(certificate["nodes"])
                 if node["declaration"] == xor and len(node["arguments"]) == 1]
        self.assertEqual(len(unary), 3)
        definitions = text.split("theorem unsat", 1)[0]
        for node in unary:
            argument = certificate["nodes"][node]["arguments"][0]
            self.assertIn("def formula_%d (_atoms : Nat -> Prop) : Prop := (formula_%d _atoms)\n" % (node, argument),
                          definitions)
        argument = certificate["nodes"][unary[0]]["arguments"][0]
        for arguments in [[], [argument] * 3]:
            tampered = copy.deepcopy(certificate)
            tampered["nodes"][unary[0]]["arguments"] = arguments
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "wrong number of arguments"):
                proof_to_lean.reconstruct(UNARY_XOR, tampered)

    def test_duplicate_assertions_remain_in_the_theorem(self):
        source = "(declare-const p Bool)(assert p)(assert p)(assert (not p))"
        text = proof_to_lean.reconstruct(source, proof_certificate.export_certificate(source))
        self.assertEqual(text.count("    (_h"), 3)

    def test_different_original_source_is_rejected(self):
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "source does not match"):
            proof_to_lean.reconstruct(LITERAL + "\n", self.certificate)

    def test_matching_source_text_does_not_authorize_changed_assertions(self):
        self.certificate["assertions"][1] = self.certificate["assertions"][0]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "assertions do not match"):
            proof_to_lean.reconstruct(LITERAL, self.certificate)

    def test_matching_source_text_does_not_authorize_changed_symbols(self):
        for decl in self.certificate["declarations"]:
            if decl["kind"] == z3.Z3_OP_UNINTERPRETED:
                decl["name"] = "different_atom"
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "assertions do not match"):
            proof_to_lean.reconstruct(LITERAL, self.certificate)

    def test_duplicate_symbol_names_cannot_merge_distinct_declarations(self):
        certificate = copy.deepcopy(self.certificate)
        variable = certificate["nodes"][certificate["assertions"][0]]["declaration"]
        certificate["declarations"].append(copy.deepcopy(certificate["declarations"][variable]))
        for node in certificate["nodes"]:
            node["arguments"] = [arg + 1 if arg >= 1 else arg for arg in node["arguments"]]
        certificate["nodes"].insert(1, {
            "declaration": len(certificate["declarations"]) - 1, "arguments": [],
        })
        certificate["assertions"] = [arg + 1 if arg >= 1 else arg for arg in certificate["assertions"]]
        certificate["proof"] += 1
        certificate["nodes"][certificate["assertions"][1]]["arguments"] = [1]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "ambiguous Boolean symbol"):
            proof_to_lean.reconstruct(LITERAL, certificate)

    def test_unjustified_asserted_fact_is_rejected(self):
        source = "(declare-const p Bool)(assert p)"
        certificate = make_certificate(source, [("asserted", [], "false")])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "not an original assertion"):
            proof_to_lean.reconstruct(source, certificate)

    def test_incorrect_intermediate_resolvent_is_rejected(self):
        source = "(declare-const p Bool)(declare-const q Bool)"
        source += "(assert (or p q))(assert (not p))(assert (not q))"
        certificate = make_certificate(source, [
            ("unit-resolution", [0, 1], "p"),
            ("unit-resolution", [3, 1], "false"),
        ])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "incorrect unit-resolution"):
            proof_to_lean.reconstruct(source, certificate)

    def test_unmatched_unit_is_rejected_even_in_an_unused_step(self):
        source = "(declare-const p Bool)(declare-const q Bool)"
        source += "(assert (or p q))(assert p)(assert (not p))"
        certificate = make_certificate(source, [
            ("unit-resolution", [0, 1], "q"),
            ("unit-resolution", [1, 2], "false"),
        ])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "unmatched unit"):
            proof_to_lean.reconstruct(source, certificate)

    def test_unsupported_native_rules_are_rejected(self):
        for kind, name in [(z3.Z3_OP_PR_TH_LEMMA, "th-lemma"),
                           (z3.Z3_OP_PR_REWRITE_STAR, "rewrite*"),
                           (z3.Z3_OP_PR_MODUS_PONENS_OEQ, "mp~"),
                           (z3.Z3_OP_PR_DEF_INTRO, "intro-def")]:
            certificate = copy.deepcopy(self.certificate)
            for decl in certificate["declarations"]:
                if decl["kind"] == z3.Z3_OP_PR_ASSERTED:
                    decl["kind"], decl["name"] = kind, name
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "unsupported native proof rule"):
                proof_to_lean.reconstruct(LITERAL, certificate)

    def test_hypothesis_and_lemma_signatures_are_checked(self):
        original = proof_certificate.export_certificate(BRANCHING)
        for rule, domains in [
            ("hypothesis", [[], ["Proof", "Bool"], ["Proof"]]),
            ("lemma", [[], ["Bool"], ["Proof", "Proof", "Bool"], ["Bool", "Bool"]]),
        ]:
            for key, value in [("name", "forged")] + [("domain", domain) for domain in domains]:
                with self.subTest(rule=rule, key=key, value=value):
                    certificate = copy.deepcopy(original)
                    declaration = next(decl for decl in certificate["declarations"] if decl["name"] == rule)
                    declaration[key] = value
                    with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid " + rule):
                        proof_to_lean.reconstruct(BRANCHING, certificate)
        source = LITERAL + "(assert false)"
        for rule, premises in [("hypothesis", [0]), ("lemma", []), ("lemma", [0, 1])]:
            with self.subTest(rule=rule, premises=premises):
                certificate = make_certificate(source, [(rule, premises, "false")])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "invalid " + rule):
                    proof_to_lean.reconstruct(source, certificate)

    def test_open_hypotheses_cannot_prove_unsat(self):
        source = "(declare-const p Bool)(assert p)"
        for steps in [
            [("hypothesis", [], "false")],
            [("hypothesis", [], "(not p)"), ("unit-resolution", [0, 1], "false")],
            [
                ("hypothesis", [], "(not p)"),
                ("unit-resolution", [0, 1], "false"),
                ("lemma", [2], "p"),
                ("unit-resolution", [3, 1], "false"),
            ],
        ]:
            with self.subTest(steps=steps):
                certificate = make_certificate(source, steps)
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "undischarged hypotheses"):
                    proof_to_lean.reconstruct(source, certificate)

    def test_a_lemma_does_not_close_its_shared_premise_globally(self):
        source = "(declare-const p Bool)(assert p)"
        certificate = make_certificate(source, [
            ("hypothesis", [], "(not p)"),
            ("unit-resolution", [0, 1], "false"),
            ("lemma", [2], "p"),
        ])
        certificate["proof"] = certificate["nodes"][certificate["proof"]]["arguments"][0]
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "undischarged hypotheses"):
            proof_to_lean.reconstruct(source, certificate)

    def test_hypotheses_are_not_implicitly_original_assertions(self):
        certificate = make_certificate(LITERAL, [
            ("hypothesis", [], "p"), ("unit-resolution", [2, 1], "false"),
        ])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "undischarged hypotheses"):
            proof_to_lean.reconstruct(LITERAL, certificate)

    def test_hypotheses_propagate_even_through_unused_congruence_evidence(self):
        source = "(declare-const p Bool)(declare-const q Bool)"
        source += "(assert p)(assert (not p))(assert (= q q))"
        certificate = make_certificate(source, [
            ("hypothesis", [], "(= q q)"),
            ("monotonicity", [3], "(= (not p) (not p))"),
            ("mp", [1, 4], "(not p)"),
            ("unit-resolution", [0, 5], "false"),
        ])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "undischarged hypotheses"):
            proof_to_lean.reconstruct(source, certificate)

    def test_lemma_requires_false_even_when_unused(self):
        source = LITERAL + "(assert false)"
        certificate = make_certificate(source, [
            ("lemma", [0], "(not p)"), ("asserted", [], "false"),
        ])
        with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "lemma requires a proof of false"):
            proof_to_lean.reconstruct(source, certificate)

    def test_lemma_must_discharge_all_hypotheses_even_when_unused(self):
        source = "(declare-const p Bool)(declare-const q Bool)"
        source += "(assert (or (not p) (not q)))(assert false)"
        for conclusion in ["(not p)", "(not q)", "(or p q)", "false"]:
            with self.subTest(conclusion=conclusion):
                certificate = make_certificate(source, [
                    ("hypothesis", [], "p"), ("hypothesis", [], "q"),
                    ("unit-resolution", [0, 2, 3], "false"),
                    ("lemma", [4], conclusion), ("asserted", [], "false"),
                ])
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "discharge every hypothesis"):
                    proof_to_lean.reconstruct(source, certificate)

    def test_scope_errors_never_replace_an_artifact(self):
        source = "(declare-const p Bool)(assert p)"
        certificate = make_certificate(source, [
            ("hypothesis", [], "(not p)"), ("unit-resolution", [0, 1], "false"),
        ])
        with tempfile.TemporaryDirectory() as directory, \
                patch.object(proof_to_lean.subprocess, "run") as checker:
            output = Path(directory) / "proof.lean"
            output.write_text("previous artifact")
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "undischarged hypotheses"):
                proof_to_lean.check_and_write(source, certificate, output)
            checker.assert_not_called()
            self.assertEqual(output.read_text(), "previous artifact")
            self.assertEqual(list(Path(directory).iterdir()), [output])

    def test_invalid_indices_and_cycles_are_rejected(self):
        root = self.certificate["proof"]
        for value in [-1, True, 0.0, "0", len(self.certificate["nodes"]), root]:
            with self.subTest(value=value):
                certificate = copy.deepcopy(self.certificate)
                certificate["nodes"][root]["arguments"][0] = value
                with self.assertRaises(proof_to_lean.ReconstructionError):
                    proof_to_lean.reconstruct(LITERAL, certificate)

    def test_wrong_argument_sort_and_arity_are_rejected(self):
        root = self.certificate["proof"]
        for arguments in [[self.certificate["assertions"][0]] * 3, [], [0]]:
            certificate = copy.deepcopy(self.certificate)
            certificate["nodes"][root]["arguments"] = arguments
            with self.assertRaises(proof_to_lean.ReconstructionError):
                proof_to_lean.reconstruct(LITERAL, certificate)

    def test_invalid_headers_and_shapes_are_rejected(self):
        mutations = [
            ("format_version", True), ("format_version", 1), ("result", "sat"),
            ("verification", "verified"), ("fragment", "arithmetic"),
            ("source_smt2", None), ("z3_version", ""), ("query", -1), ("query", "0"), ("query", True),
            ("nodes", {}), ("declarations", []), ("assertions", "0"),
            ("proof", True), ("proof", -1), ("rule_counts", {}),
        ]
        for field, value in mutations:
            with self.subTest(field=field, value=value):
                certificate = copy.deepcopy(self.certificate)
                certificate[field] = value
                with self.assertRaises(proof_to_lean.ReconstructionError):
                    proof_to_lean.reconstruct(LITERAL, certificate)

    def test_the_certified_query_is_rebuilt_from_the_script(self):
        # The certificate names the query; the reconstructor rebuilds that
        # query's snapshot from the original script, so pointing the same
        # proof at another query (whose assertions differ) or at a query the
        # script does not have is rejected, and the Lean file names the query.
        source, query = INCREMENTAL_INPUTS["t143"]
        certificate = proof_certificate.export_certificate(source, query)
        self.assertEqual(certificate["query"], 1)
        text = proof_to_lean.reconstruct(source, certificate)
        self.assertIn("-- Certified query: check-sat 2 of 2 (zero-based index 1)", text)
        self.assertNotIn("Certified query", proof_to_lean.reconstruct(LITERAL, self.certificate))
        for query, error in [(0, proof_to_lean.ReconstructionError), (2, proof_certificate.ProofExportError)]:
            with self.subTest(query=query):
                tampered = dict(certificate, query=query)
                with self.assertRaises(error):
                    proof_to_lean.reconstruct(source, tampered)

    def test_missing_and_unexpected_fields_are_rejected(self):
        for target in ["header", "node", "declaration"]:
            for remove in [True, False]:
                with self.subTest(target=target, remove=remove):
                    certificate = copy.deepcopy(self.certificate)
                    record = certificate if target == "header" else certificate[target + "s"][0]
                    if remove:
                        del record[next(iter(record))]
                    else:
                        record["unexpected"] = True
                    with self.assertRaises(proof_to_lean.ReconstructionError):
                        proof_to_lean.reconstruct(LITERAL, certificate)

    def test_forged_declarations_are_rejected(self):
        for key, value in [("kind", True), ("kind", -1), ("range", "Int"),
                           ("domain", ["Proof"]), ("parameters", [1])]:
            with self.subTest(key=key, value=value):
                certificate = copy.deepcopy(self.certificate)
                certificate["declarations"][0][key] = value
                with self.assertRaises(proof_to_lean.ReconstructionError):
                    proof_to_lean.reconstruct(LITERAL, certificate)
        certificate = copy.deepcopy(self.certificate)
        for decl in certificate["declarations"]:
            if decl["kind"] == z3.Z3_OP_FALSE:
                decl["name"] = "true"
        with self.assertRaises(proof_to_lean.ReconstructionError):
            proof_to_lean.reconstruct(LITERAL, certificate)

    def test_false_proof_root_and_rule_count_claims_are_rejected(self):
        certificate = copy.deepcopy(self.certificate)
        certificate["proof"] = certificate["assertions"][0]
        with self.assertRaises(proof_to_lean.ReconstructionError):
            proof_to_lean.reconstruct(LITERAL, certificate)
        for value in [True, 100, 0, "1"]:
            certificate = copy.deepcopy(self.certificate)
            certificate["rule_counts"]["unit-resolution"] = value
            with self.assertRaises(proof_to_lean.ReconstructionError):
                proof_to_lean.reconstruct(LITERAL, certificate)

    def test_duplicate_json_keys_are_rejected(self):
        for text in ['{"proof": 0, "proof": 1}', '{"node": {"arguments": [], "arguments": [0]}}']:
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "duplicate JSON field"):
                proof_to_lean.load_certificate(io.StringIO(text))

    def test_symbols_cannot_inject_lean_declarations(self):
        name = "|p\naxiom injected : False\n|"
        source = "(declare-const %s Bool)(assert %s)(assert (not %s))" % (name, name, name)
        text = proof_to_lean.reconstruct(source, proof_certificate.export_certificate(source))
        self.assertIn("\\naxiom injected", text)
        self.assertNotIn("\naxiom injected", text)
        self.assertNotIn(name, text)

    def test_deep_input_preserves_formula_sharing(self):
        source = "(declare-const p Bool)(assert " + "(not " * 1200 + "p"
        source += ")" * 1200 + ")(assert false)"
        certificate = proof_certificate.export_certificate(source)
        text = proof_to_lean.reconstruct(source, certificate)
        boolean_nodes = sum(certificate["declarations"][node["declaration"]]["range"] == "Bool"
                            for node in certificate["nodes"])
        self.assertEqual(text.count("\ndef formula_"), boolean_nodes)
        self.assertLess(len(text), 200_000)

    def test_publication_requires_a_successful_lean_check(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "proof.lean"
            output.write_text("old proof")
            with patch.object(proof_to_lean.subprocess, "run",
                              side_effect=subprocess.CalledProcessError(1, ["lean"], stderr="rejected")):
                with self.assertRaises(subprocess.CalledProcessError):
                    proof_to_lean.check_and_write(LITERAL, self.certificate, output)
            self.assertEqual(output.read_text(), "old proof")
            self.assertEqual(list(Path(directory).iterdir()), [output])
            with patch.object(proof_to_lean.subprocess, "run") as checker:
                proof_to_lean.check_and_write(LITERAL, self.certificate, output)
            checker.assert_called_once()
            self.assertTrue(checker.call_args.kwargs["check"])
            self.assertEqual(checker.call_args.args[0][0], str(proof_to_lean._CHECK_LEAN))
            self.assertIn("theorem unsat", output.read_text())
            self.assertEqual(list(Path(directory).iterdir()), [output])

    def test_bad_certificate_never_invokes_lean_or_creates_an_output(self):
        with tempfile.TemporaryDirectory() as directory, \
                patch.object(proof_to_lean.subprocess, "run") as checker:
            self.certificate["source_smt2"] = "different"
            output = Path(directory) / "proof.lean"
            with self.assertRaises(proof_to_lean.ReconstructionError):
                proof_to_lean.check_and_write(LITERAL, self.certificate, output)
            checker.assert_not_called()
            self.assertEqual(list(Path(directory).iterdir()), [])

    def test_missing_checker_and_wrong_output_extension_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "proof.lean"
            with patch.object(proof_to_lean, "_CHECK_LEAN", Path(directory) / "missing-checker"):
                with self.assertRaises(OSError):
                    proof_to_lean.check_and_write(LITERAL, self.certificate, output)
            self.assertEqual(list(Path(directory).iterdir()), [])
            with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "must end in .lean"):
                proof_to_lean.check_and_write(LITERAL, self.certificate, output.with_suffix(".json"))

    def test_folded_ite_gates_are_reverted_unfolded_and_introduced(self):
        # Integral ite gates are stated over the folded definitions, reverted,
        # rewritten by the fallback's one unfold, and introduced again
        # (proof_to_lean._folded_ite_gates): every definition a gate names
        # must be in that unfold, or the gate no longer matches the goal's
        # terms. test_proof_to_lean_lia checks the same shape in Lean.
        text = proof_to_lean.reconstruct(
            MODULAR_CHAINS, proof_certificate.export_clause_log_certificate(MODULAR_CHAINS))
        lemmas = [block for block in text.split("\n\n") if "have _g" in block]
        self.assertGreater(len(lemmas), 5)
        for block in lemmas:
            gates = re.findall(r"have (_g\d+_[01]) : (.*) := fun _h => ite_eq_(?:left|right) _h\n", block)
            self.assertEqual(len(gates), block.count("have _g"), block)
            names = " ".join(name for name, _ in gates)
            match = re.search(r"\n *revert %s\n *unfold (.*)\n *intro %s\n" % (names, names), block)
            self.assertIsNotNone(match, block)
            unfolded = set(match.group(1).split())
            for _, statement in gates:
                self.assertNotIn("@ite", statement)
                self.assertLessEqual(set(re.findall(r"(?:term|formula)_\d+", statement)), unfolded, statement)
        self.assertNotIn("sorry", text)


class TestCertificateModules(unittest.TestCase):
    """proof_to_lean.modules: a certificate above _MODULE_CHARS is checked as a chain of modules, one
    Lean process each, because one process keeps what it elaborated of the whole file (no Lean here;
    test_proof_to_lean_integration checks chains in Lean)."""

    @staticmethod
    def body(module):
        """The lines of a module between its namespace's options and its end."""
        lines = module.split("\n")
        start = next(index for index, line in enumerate(lines) if line.startswith("namespace "))
        end = lines.index("end " + lines[start][len("namespace "):])
        return lines[:start], lines[start + 4:end], lines[end + 1:]

    def test_a_text_within_the_limit_is_one_module(self):
        text = chained_text(40)
        self.assertEqual(proof_to_lean.modules(text), [(None, text)])
        self.assertEqual(proof_to_lean.modules(text, len(text)), [(None, text)])
        self.assertGreater(len(proof_to_lean.modules(text, len(text) // 2)), 1)
        # The limit in force is read at the call, so a test or a caller can lower it.
        with patch.object(proof_to_lean, "_MODULE_CHARS", 2000):
            self.assertGreater(len(proof_to_lean.modules(text)), 3)
        self.assertEqual((proof_to_lean._MODULE_CHARS, proof_to_lean._MODULE_SIZE), (8000000, 1000000))
        # Above the limit a module holds _MODULE_SIZE characters of declarations, not the limit.
        coarse = proof_to_lean.modules(text, 4000)
        self.assertEqual(coarse, proof_to_lean.modules(text, 4000, 4000))
        with patch.object(proof_to_lean, "_MODULE_CHARS", 4000), patch.object(proof_to_lean, "_MODULE_SIZE", 1000):
            modules = proof_to_lean.modules(text)
            self.assertEqual(modules, proof_to_lean.modules(text, 4000, 1000))
            self.assertGreater(len(modules), 2 * len(coarse))
            self.assertLessEqual(max(len(module) for _, module in modules[:-1]), 1000 + 400)
            self.assertEqual(proof_to_lean.modules(text[:4000]), [(None, text[:4000])])

    def test_a_large_text_is_split_into_a_chain_of_modules(self):
        text = chained_text(40) + "\n#print axioms Z3Proofs.NativeCertificate.pchained.unsat\n"
        limit = 2000
        modules = proof_to_lean.modules(text, limit)
        names = [name for name, _ in modules]
        self.assertGreater(len(modules), 5)
        self.assertIsNone(names[-1])
        self.assertEqual(len(set(names)), len(names))
        for index, name in enumerate(names[:-1]):
            self.assertRegex(name, r"\AZ3Certificate_[0-9a-f]{16}_%d\Z" % index)
        # The indices are zero-padded to one width: sorted by name the modules are in checking
        # order, so `check_lean.sh --chain DIR/Z3Certificate_<digest>_*.lean LAST` is the chain.
        finer = [name for name, _ in proof_to_lean.modules(text, limit, 500)[:-1]]
        self.assertGreater(len(finer), 11)
        self.assertLess(len(finer), 100)
        self.assertEqual(finer, ["%s_%02d" % (names[0][:-2], index) for index in range(len(finer))])
        self.assertEqual(sorted(finer), finer)
        original, declarations = self.body(text)[1], []
        for index, (name, module) in enumerate(modules):
            head, body, tail = self.body(module)
            # Imports: Init and the module before it, which imports the ones before that.
            imports = [line for line in module.split("\n") if line.startswith("import ")]
            self.assertEqual(imports, ["import Init"] + (["import " + names[index - 1]] if index else []))
            self.assertEqual(head[:len(imports)], imports)
            # The namespace and its options are those of the text, in every module.
            self.assertIn("\nnamespace Z3Proofs.NativeCertificate.pchained\n\nset_option maxRecDepth 100000\n\n",
                          module)
            self.assertEqual(module.count("namespace "), 1)
            # Whole declarations: a module starts at one and never ends on a prefix line.
            self.assertTrue(body[0].startswith(("def ", "theorem ", "structure ", "set_option ")), body[0])
            last = [line for line in body if line][-1]
            self.assertFalse(last.startswith(("set_option ", "-- ")), last)
            self.assertLessEqual(sum(len(line) + 1 for line in body), limit)
            self.assertFalse([line for line in body if line.startswith("private ")])
            declarations += body
            if name is None:
                self.assertIn("-- Original input SHA-256: chained", head)
                self.assertIn("-- Atom 0: \"p\"", head)
                self.assertIn("chain of %d modules" % len(modules), module)
                self.assertIn(names[0], module)
                self.assertIn("\ntheorem unsat ", module)
                self.assertEqual(tail, ["", "#print axioms Z3Proofs.NativeCertificate.pchained.unsat", ""])
            else:
                self.assertNotIn("theorem unsat", module)
                self.assertNotIn("#print", module)
                self.assertEqual(tail, [""])
        # Nothing is lost, reordered, or rewritten but the `private` of the declarations.
        self.assertEqual(declarations, [line[len("private "):] if line.startswith("private ") else line
                                        for line in original])
        self.assertEqual(sum(line.startswith("private theorem ") for line in original), 39)
        # A lemma's option and comment lines stay with it.
        for _, module in modules:
            self.assertEqual(module.count("set_option maxHeartbeats 1000000 in\n-- the left conjunct of formula_"),
                             module.count("\ntheorem lemma_"))
        # The names are the text's: another text has other modules.
        self.assertNotEqual(names[0], proof_to_lean.modules(chained_text(41), limit)[0][0])
        self.assertEqual(modules, proof_to_lean.modules(text, limit))

    def test_the_number_of_modules_is_linear_in_the_text(self):
        counts = []
        for size in (50, 100, 200):
            text = chained_text(size)
            modules = proof_to_lean.modules(text, 3000)
            counts.append(len(modules))
            # (The last module holds the theorem, whose one proof term names every lemma.)
            self.assertLessEqual(max(len(module) for _, module in modules[:-1]), 3000 + 400)
            self.assertLess(abs(len(modules) - len(text) / 3000), 0.25 * len(modules) + 2)
        self.assertLess(counts[2], 2.3 * counts[1])
        self.assertLess(counts[1], 2.3 * counts[0])
        # A declaration above the limit is a module of its own, not an error.
        text = chained_text(12)
        modules = proof_to_lean.modules(text, 40)
        self.assertEqual(len(modules), text.count("\ndef ") + text.count(" theorem ") + text.count("\ntheorem ") + 1)

    def test_only_a_module_above_the_serial_size_is_elaborated_serially(self):
        # `reconstruct` turns on serial elaboration for a text above _SERIAL_ELABORATION_CHARS, for
        # the memory of one process that reads all of it. The modules of a chain are elaborated in
        # parallel (test_proof_to_lean_chain_time), unless one is itself above that size.
        option = "set_option maxRecDepth 100000\n"
        serial = chained_text(40).replace(option, option + "set_option Elab.async false\n", 1)
        self.assertEqual(serial.count("Elab.async"), 1)
        self.assertEqual(proof_to_lean.modules(serial), [(None, serial)])  # one file keeps it
        modules = proof_to_lean.modules(serial, 2000)
        self.assertGreater(len(modules), 5)
        self.assertFalse([name for name, module in modules if "Elab.async" in module])
        # A module above the serial size, here a lowered one, keeps the option, the others drop it.
        lengths = sorted(len(module) for _, module in modules)
        with patch.object(proof_to_lean, "_SERIAL_ELABORATION_CHARS", lengths[-2] - 1):
            kept = proof_to_lean.modules(serial, 2000)
        self.assertEqual([name for name, _ in kept], [name for name, _ in modules])
        self.assertEqual(sum("\nset_option maxRecDepth 100000\nset_option Elab.async false\n" in module
                             for _, module in kept), sum(length >= lengths[-2] for length in lengths))
        for (_, module), (_, original) in zip(kept, modules):
            self.assertEqual(module.replace("set_option Elab.async false\n", ""), original)

    def test_a_text_that_is_not_laid_out_as_a_certificate_is_not_split(self):
        text = chained_text(20)
        marker = "\ndef formula_7 "
        self.assertIn(marker, text)
        for label, changed in (
                ("an axiom", text.replace(marker, "\naxiom absurd : False" + marker)),
                ("an instance", text.replace(marker, "\ninstance : Inhabited Nat := (Inhabited.mk 0)" + marker)),
                ("an open command", text.replace(marker, "\nopen Classical" + marker)),
                ("an option for the rest of the file", text.replace(marker, "\nset_option maxHeartbeats 0" + marker)),
                ("a section", text.replace(marker, "\nsection\nend" + marker)),
                ("a block comment", text.replace(marker, "\n/- def formula_7 -/" + marker)),
                ("a second namespace", text + text.partition("\n")[2]),
                ("no namespace", text.replace("namespace ", "-- ").replace("\nend ", "\n-- ")),
                ("a block comment after a line comment",
                 text.replace(marker, "\n-- then\n/- def formula_7 -/" + marker)),
                ("a block comment opened inside a declaration",
                 text.replace(marker, " /-\n-- hidden" + marker).replace("\ndef formula_9 ", " -/\ndef formula_9 ")),
                ("a command before the namespace", text.replace("\nnamespace ", "\nopen Classical\nnamespace ")),
                ("an option before the namespace",
                 text.replace("\nnamespace ", "\nset_option maxHeartbeats 0\nnamespace ")),
                ("text before the first declaration", text.replace("\nstructure ", "\n  trivial\nstructure "))):
            with self.subTest(label=label):
                self.assertEqual(proof_to_lean.modules(changed), [(None, changed)])  # one file, as it is
                with self.assertRaisesRegex(proof_to_lean.ReconstructionError, "cannot split Lean text"):
                    proof_to_lean.modules(changed, 2000)
        # A line comment cannot open a block comment: `/-` in one (an SMT symbol named in the
        # header, or in the comment of a lemma) does not stop the split, and stays where it was.
        changed = text.replace("-- Atom 0: \"p\"", "-- Atom 0: \"a/-b\"").replace(
            "-- the left conjunct of formula_7\n", "-- the left conjunct of formula_7, a/-b\n")
        self.assertEqual(changed.count("/-"), 2)
        modules = proof_to_lean.modules(changed, 2000)
        self.assertEqual(len(modules), len(proof_to_lean.modules(text, 2000)))
        self.assertIn("\n-- Atom 0: \"a/-b\"\n", modules[-1][1])
        self.assertEqual(sum(module.count("/-") for _, module in modules), 2)
        self.assertEqual(sum("formula_7, a/-b\ntheorem lemma_7 " in module for _, module in modules), 1)

    def test_modules_are_written_next_to_the_file_and_checked_as_a_chain(self):
        text = chained_text(30)
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "proof.lean"
            self.assertEqual(proof_to_lean.write_modules(text, output), [output])
            self.assertEqual(output.read_text(), text)
            self.assertEqual(proof_to_lean.check_command([output]), [str(proof_to_lean._CHECK_LEAN), str(output)])
            modules = proof_to_lean.modules(text, 2000)
            paths = proof_to_lean.write_modules(text, output, 2000)
            self.assertEqual(paths, [Path(directory) / (name + ".lean") for name, _ in modules[:-1]] + [output])
            self.assertEqual([path.read_text() for path in paths], [module for _, module in modules])
            self.assertEqual(sorted(Path(directory).iterdir()), sorted(paths))
            self.assertEqual(proof_to_lean.check_command(paths),
                             [str(proof_to_lean._CHECK_LEAN), "--chain"] + [str(path) for path in paths])

    def test_a_split_certificate_is_published_with_its_modules_only_after_the_chain_is_checked(self):
        certificate = proof_certificate.export_certificate(BRANCHING)
        text = proof_to_lean.reconstruct(BRANCHING, certificate)
        with tempfile.TemporaryDirectory() as directory, patch.object(proof_to_lean, "_MODULE_CHARS", 600):
            directory = Path(directory)
            modules = proof_to_lean.modules(text)
            self.assertGreater(len(modules), 3)
            output = directory / "proof.lean"
            output.write_text("old proof")
            commands = []

            def checker(command, **options):
                # What Lean is given: the staged chain in its order, nothing published yet.
                commands.append(command)
                self.assertTrue(options["check"])
                self.assertEqual(command[:2], [str(proof_to_lean._CHECK_LEAN), "--chain"])
                paths = [Path(path) for path in command[2:]]
                self.assertEqual([path.name for path in paths],
                                 [name + ".lean" for name, _ in modules[:-1]] + ["proof.lean"])
                self.assertEqual([path.read_text() for path in paths], [module for _, module in modules])
                self.assertEqual({path.parent for path in paths}, {paths[0].parent})
                self.assertEqual(sorted(directory.iterdir()), sorted([output, paths[0].parent]))
                # The chain's compiled modules go to the staging directory, removed with it.
                self.assertEqual(options["env"]["Z3_LEAN_CHAIN_DIR"], str(paths[0].parent.resolve()))
                self.assertIn("PATH", options["env"])  # the caller's environment, plus that
                self.assertEqual(output.read_text(), "old proof")
                if len(commands) == 1:
                    raise subprocess.CalledProcessError(1, command, stderr="rejected")

            with patch.object(proof_to_lean.subprocess, "run", side_effect=checker):
                with self.assertRaises(subprocess.CalledProcessError):
                    proof_to_lean.check_and_write(BRANCHING, certificate, output)
                self.assertEqual(output.read_text(), "old proof")
                self.assertEqual(list(directory.iterdir()), [output])
                published = proof_to_lean.check_and_write(BRANCHING, certificate, output)
            self.assertEqual(len(commands), 2)
            self.assertEqual(published, [directory / (name + ".lean") for name, _ in modules[:-1]] + [output])
            self.assertEqual([path.read_text() for path in published], [module for _, module in modules])
            self.assertEqual(sorted(directory.iterdir()), sorted(published))
        # Under the limit in force nothing changes: one file, checked alone.
        with tempfile.TemporaryDirectory() as directory, patch.object(proof_to_lean.subprocess, "run") as checker:
            output = Path(directory) / "proof.lean"
            self.assertEqual(proof_to_lean.check_and_write(BRANCHING, certificate, output), [output])
            self.assertEqual(checker.call_args.args[0][0], str(proof_to_lean._CHECK_LEAN))
            self.assertEqual(len(checker.call_args.args[0]), 2)
            self.assertEqual(output.read_text(), text)


if __name__ == "__main__":
    unittest.main()
