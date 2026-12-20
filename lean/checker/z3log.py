############################################
# Copyright (c) 2026 Microsoft Corporation
#
# Write Z3's sat.smt clause log for an SMT-LIB input, and trim it.
############################################
"""usage: z3log.py Z3 INPUT.smt2 OUT_PREFIX

Writes OUT_PREFIX.log, Z3's sat.smt clause log for the input, and OUT_PREFIX.trim.log, the log
trimmed to the clauses the refutation uses. Needs lean/python on PYTHONPATH."""
import sys, time
import proof_certificate as pc, proof_clause_log as pcl
z3exe, src, out = sys.argv[1:4]
source = open(src, encoding="utf-8").read()
commands, index, _ = pc.query_snapshot(source, None)
t = time.time(); text = pcl.run_clause_log(z3exe, commands, 600, 8192); t1 = time.time() - t
open(out + ".log", "w").write(text)
t = time.time(); trimmed = pcl.trim_clause_log(z3exe, text, 600, 8192); t2 = time.time() - t
open(out + ".trim.log", "w").write(str(trimmed))
print("%s solve %.1fs log %d bytes; trim %.1fs %d bytes" % (out, t1, len(text), t2, len(str(trimmed))))
