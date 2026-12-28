/-
Copyright (c) 2026 Microsoft Corporation. All rights reserved.

The soundness proof of the checker (`Z3Checker.check_sound`, `Z3Checker.check_unsat`), and that
the property an asserted `arr` node states has a model (`Z3Checker.readOverWrite_model`).
-/
import Z3Checker.Proof.Sound
import Z3Checker.Proof.StoreModel
