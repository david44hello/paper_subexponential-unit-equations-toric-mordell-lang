# ToricUnitEquationsLean

Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization accompanying *Breaking the Exponential Barrier for Unit Equations and Toric Mordell–Lang: Iterated Sumsets Are Near-Maximal* (`v1.03`).

This library verifies **22 declarations** in `ToricUnitEquations.Paper.Statements` with zero `sorry`, zero custom `axiom` declarations, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
- **13 standalone lemmas or partial algebraic/scalar results** (zero extra hypotheses);
- **8 conditional deductions** (explicit typed hypotheses);
- **1 isolated-data example** (`isolated_data_examples`, witnessing separate inhabitance of the four specific data types `OAI26TruncatedVojtaInput`, `GlobalPrepANTInput`, `ToricVarietyInterface`, and `ConnectedSubtorus` — `FamilyStratificationEngine` is not witnessed, and joint satisfiability is not asserted).

**Open inputs and effectivity gap:**
- **Theorem 1.1** (`theorem_1_1_unit_equations`) takes the upstream numerical inequality `OAI26TruncatedVojtaInput` plus open in-paper inputs `GlobalPrepANTInput` and `FamilyStratificationEngine`.
- **Theorem 1.3** (`theorem_1_3_toric_mordell_lang`) takes Theorem 1.1 (`∀ m ≥ 1, UnitEquationBound m`), the open in-paper input `ToricVarietyInterface`, and the classical Smith minor-cover input `SmithMinorWitnessInput`.
- **Corollary 1.2** additionally takes the classical `DirichletSUnitRankInput`; the joint declaration **Corollary 6.5** (`corollary_6_5_sunit_and_laurent_ml`) takes all four inputs (`hMT1`, `DirichletSUnitRankInput`, `ToricVarietyInterface`, `SmithMinorWitnessInput`), while its Laurent branch uses only `hMT1` and `SmithMinorWitnessInput`; **Theorem 1.4** (`theorem_1_4_iterated_sumsets`) follows from Theorem 1.1 alone.
- All formalized bounds yield existential quantitative constants only; algorithmic Turing-effectivity and linked geometric instances are not formalized.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the module-by-module guide and checker summary, [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the full claim-to-declaration map, and [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for input classifications, classical references, and route differences.

## How to Verify
Install Lean 4 (`leanprover/lean4:v4.35.0`, e.g. via `elan`), then run from `lean/`:

```bash
lake build && lake env lean PrintAxioms.lean
```

The command exits with code `0` (emitting compiler warnings, including Lean 4.35 module-mode notices, with zero errors) and prints all 22 `#check` / `#print axioms` entries ending with:

```text
'ToricUnitEquations.Paper.isolated_data_examples' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Licensed under the Apache License 2.0 (see [`../LICENSE`](../LICENSE)).
