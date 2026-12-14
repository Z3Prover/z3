/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

`z3check CERTIFICATE`: the compiled checker (route C of doc/certified-checker-plan.md).
Exit 0 when the empty clause is derived.
-/
import Z3Checker

open Z3Checker

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: z3check CERTIFICATE"; return 2
  let t0 ← IO.monoMsNow
  let text ← IO.FS.readFile path
  match parse text with
  | .error e => IO.eprintln s!"parse error: {e}"; return 2
  | .ok cert =>
    let t1 ← IO.monoMsNow
    let r := check cert
    -- force the result before reading the clock
    let summary := s!"empty clause {if r.empty then "derived" else "NOT derived"}; steps checked {r.checked}, failed {r.failed}, obligations {r.obligations.size}"
    IO.println summary
    let t2 ← IO.monoMsNow
    IO.println s!"nodes {cert.nodes.size}, steps {cert.steps.size}; parse {t1 - t0} ms, check {t2 - t1} ms"
    return if r.empty then 0 else 1
