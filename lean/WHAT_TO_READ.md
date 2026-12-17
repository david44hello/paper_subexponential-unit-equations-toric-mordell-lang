# What to Read — Verification Guide

This Lean 4 (`v4.35.0` / Mathlib `v4.35.0`) formalization accompanies *Breaking the Exponential Barrier for Unit Equations and Toric Mordell–Lang: Iterated Sumsets Are Near-Maximal* (`v1.03`).

## Scope Summary (Read First)
`ToricUnitEquations.Paper.Statements` contains **22 formalized declarations** = **13 standalone lemmas or partial algebraic/scalar results**, **8 conditional deductions**, and **1 isolated-data example**, all checked with zero `sorry`, zero custom `axiom` declarations, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
- **Theorem 1.1** (`theorem_1_1_unit_equations`) is conditional on the upstream numerical inequality `OAI26TruncatedVojtaInput` (OpenAI Dec 2026 preprint, commit `0a7d702`, §1.1 Thm. A, p. 2) plus the open in-paper inputs `GlobalPrepANTInput` and `FamilyStratificationEngine`.
- **Proposition 5.1** (`proposition_5_1_family_bound`) is conditional on those same three inputs together with the full smaller-arity `UnitEquationBound m` hypothesis (`∀ m, 1 ≤ m → m ≤ n - 1 → UnitEquationBound m`, instantiated at `ε/2` in the proof).
- **Theorem 1.3** (`theorem_1_3_toric_mordell_lang`) is conditional on Theorem 1.1 (`∀ m ≥ 1, UnitEquationBound m`), the open in-paper geometric input `ToricVarietyInterface`, and the classical Smith minor-cover input `SmithMinorWitnessInput`.
- **Corollary 1.2** additionally takes the classical `DirichletSUnitRankInput`. The joint Lean declaration **Corollary 6.5** (`corollary_6_5_sunit_and_laurent_ml`) takes all four inputs (`hMT1`, `DirichletSUnitRankInput`, `ToricVarietyInterface`, `SmithMinorWitnessInput`), while its Laurent branch uses only `hMT1` and `SmithMinorWitnessInput`.
- **Theorem 1.4** (`theorem_1_4_iterated_sumsets`) is a pure Mathlib deduction from Theorem 1.1 (`∀ m ≥ 1, UnitEquationBound m`) alone.
- **Effectivity gap and abstract interfaces:** all bounds establish existential quantitative constants only; algorithmic Turing-effectivity of search procedures is not formalized. `isolated_data_examples` checks separate inhabitance of only the four specific data types listed in `C19` (`OAI26TruncatedVojtaInput`, `GlobalPrepANTInput`, `ToricVarietyInterface`, and `ConnectedSubtorus`); `FamilyStratificationEngine` is also abstract and is not witnessed, and no linked geometric instances are constructed.

For full input classifications, classical citations, and route differences, see [`AUDIT_NOTES.md`](AUDIT_NOTES.md) and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv).

## Trust Surface (`ToricUnitEquations/Defs/` and `Paper/Statements.lean`)
1. `ToricUnitEquations/Defs/UnitEquations.lean` — Multiplicative rank `dim_ℚ(Γ ⊗_ℤ ℚ)` via `TensorProduct ℤ ℚ (Additive G)`, non-degenerate unit-equation solutions, $S$-unit subgroups `𝒪_{K,S}ˣ`, projective classes `[u_0 : ... : u_n]`, and `DirichletSUnitRankInput` (classical scalar $S$-unit rank bound; e.g. P. Fili and Z. Miner, *Acta Arith.* 162 (2014), §1.1, p. 355).
2. `ToricUnitEquations/Defs/Sumsets.lean` — Iterated sumset `hA`, ordered additive energies `E_h(A)` and `E_h^{nt}(A)`, and generated subgroup `⟨A⟩ ⊂ Kˣ`.
3. `ToricUnitEquations/Defs/ToricML.lean` — Complex torus `(ℂˣ)^n`, `monomialBox`, `laurentBox`, connected algebraic subtori via saturated sublattices of `ℤ^n`, `satClosure`, `ToricVarietyInterface` (open in-paper Lemmas 6.1 & 6.4), and `SmithMinorWitnessInput` (generic Smith minor-cover witness over `ℤ`, a consequence of the cited classical results including the refereed paper D. Eisenbud and B. Sturmfels, *Binomial Ideals*, *Duke Math. J.* 84 (1996), Thm. 2.1 & Cor. 2.2, together with R. P. Stanley, *Smith Normal Form in Combinatorics*, Thms. 2.1(4) & 2.4; strictly separated from Hadamard bounds).
4. `ToricUnitEquations/Defs/CoreEngine.lean` — Weighted heights, block supports, Wronskian valuation regimes, prefix slices, `OAI26TruncatedVojtaInput` (Dec 2026 OpenAI preprint commit `0a7d702`, §1.1 Thm. A, p. 2), `GlobalPrepANTInput` (open in-paper ANT prep), and `FamilyStratificationEngine` (open in-paper AG stratification).
5. `ToricUnitEquations/Paper/Statements.lean` — All 22 declarations (`13` standalone lemmas/partial results, `8` conditional deductions, `1` isolated-data example) with zero `sorry` and zero custom `axiom` declarations.

## Proof Modules (`ToricUnitEquations/Proofs/`)
- `SegreHadamard.lean` — Lemma 2.3 (exact Segre height additivity and presentation cancellation), **Lemma 2.4 Steps 1–2 (algebraic monomial span and scalar logarithmic discriminant inequality only** — the Dedekind-domain ideal-discriminant bridge is in `GlobalPrepANTInput`), and **Prop. 4.2(1) (scalar product-formula base-boundary charge inequality only** — geometric base-boundary spreading 4.2(2) is in `FamilyStratificationEngine`).
- `Compression.lean` — Lemma 2.5 (full deterministic rank-based contact compression), Remark 2.7 (`log(1-δ) ≥ -2δ` scalar budget), and Prop. 2.6 (conditional on `GlobalPrepANTInput`).
- `Wronskian.lean` — **Theorem 3.1 Step 1 (algebraic rank-`n` cofactor proportionality only)** and **Step 3 (scalar 3-regime pole-order cancellation at `M = 2 n^2` only** — geometric bigness and SNC compactifications are in `FamilyStratificationEngine`).
- `AmplificationAnchors.lean` — **Prop. 4.3 core (arithmetic amplification contradiction only** — geometric fiber-power construction is in `FamilyStratificationEngine`) and **Prop. 4.4(2) / Cor. 4.5 (covering count inequality, proper-prefix containment, and Segre base-height bound only**, without pairwise disjointness of `R t`).
- `VarDropFamily.lean` — `TensorProduct` rank monotonicity, unconditional `n = 1` base case, Lemma 5.4 (full variable reduction over any extension `L/K`, conditional on smaller-arity bounds `1 ≤ m ≤ n - 1` at `ε/2`), Prop. 5.1 (well-founded lexicographic induction on `(fiberDim, baseDim)` conditional on `OAI26TruncatedVojtaInput`, `GlobalPrepANTInput`, `FamilyStratificationEngine`, and full smaller-arity `UnitEquationBound m` used at `ε/2`), Theorem 1.1 (strong induction on `n ≥ 1` conditional on `OAI26TruncatedVojtaInput`, `GlobalPrepANTInput`, `FamilyStratificationEngine`), Corollary 1.2 (inhomogeneous + homogeneous projective $S$-unit equations conditional on `UnitEquationBound n` and `DirichletSUnitRankInput`), and `isolated_data_examples`.
- `DescentSmith.lean` — `|monomialBox n D| = C(n+D, n)`, Lemma 6.2 (`K`-basis descent), Hadamard determinant inequality via Gram–Schmidt, and Lemma 6.3 (`|det B₀| ≤ (√2 D)^ρ ≤ 2^{n/2} D^n`).
- `ToricML.lean` — Torus duality (`evalChar_eq_one_on_subtorus_iff`), strengthened `K`-basis descent, minimal vanishing partitions & `Bell(m) ≤ m^m`, existence of maximal translates, Theorem 1.3 (covering, all maximal translates, uniqueness, count bound `L ≤ C_ML exp(ε r)`, individual `projDeg ≤ D^n`, and total `∑ projDeg ≤ D^n * C_ML exp(ε r)`, conditional on Theorem 1.1, `ToricVarietyInterface`, and `SmithMinorWitnessInput`), and Corollary 6.5 (joint declaration taking `hMT1`, `DirichletSUnitRankInput`, `ToricVarietyInterface`, and `SmithMinorWitnessInput`, with the Laurent branch using only `hMT1` and `SmithMinorWitnessInput` via the shifted box at degree `2 n D₀`, yielding component index `2^{n/2} (2 n D₀)^n`).
- `Sumsets.lean` — Theorem 1.4 (**pure Mathlib deduction** from `∀ m ≥ 1, UnitEquationBound m` alone: ordered `E_h^{nt}(A)`, `E_h(A)`, and `|hA| ≥ C(N+h-1,h) - (1/2) C_sum N^{h-1+δ}` for all `N ≥ 1`).

## How to Verify
From `lean/`, run:

```bash
lake build && lake env lean PrintAxioms.lean
```

This builds all modules (exit `0`, zero errors, `141` compiler warnings including `91` Lean 4.35 module-mode notices) and prints `#check` and `#print axioms` for all 22 declarations, confirming dependence solely on `[propext, Classical.choice, Quot.sound]`.

## Independent Verification & External Checker Summary
On the frozen Lean proof and Comparator tree (byte-identical to the current tree across all `.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, and `comparator/` files):
- **Cold build & axiom probes:** `3,301`-job cold build passed in `67.18 s` (exit `0`, zero errors, `141` warnings including `91` module-mode notices); all `22/22` standard-only axiom probes passed.
- **Native replay & whole-library export:** `14` library modules inventoried, `13` nonempty modules replayed natively (`ToricUnitEquations.lean` contains no declarations), `659/659` requested constants present (including `42` private), depending only on `[propext, Classical.choice, Quot.sound]`. **All seven export checker runs passed** on the `40,300`-record whole-library export:
  1. Lean kernel (`default` mode),
  2. Lean kernel (`paranoid` mode),
  3. `Lean4Lean` (`40,297`),
  4. `con-leche` (`verified` mode, `40,300`),
  5. `con-ron` (`verified` mode, `40,300`; peak RSS `7,861,580 KiB` ≈ `7.5 GiB`),
  6. bundled `NanoDa` (`42,066`, zero type-checker errors; one pretty-printer error printing the axiom list, independently verified by probes and inventory),
  7. standalone `NanoDa 0.4.32` (`42,066`, zero type-checker errors; one pretty-printer error printing the axiom list, independently verified by probes and inventory).
  *(Bundled `NanoDa` and standalone `NanoDa 0.4.32` are two runs of one implementation.)*
- **Comparator (both modes, `22/22` targets on each side, exit `0`, `Your solution is okay!`):**
  - `lake comparator` (standard mode): `149.39 s`.
  - `lake comparator --paranoid` (paranoid mode): `924.69 s` — accepted on the targeted export (distinct from the whole-library export) by Lean paranoid, `Lean4Lean` (`40,107`), bundled `NanoDa`, `con-leche` (`40,110`, verified), `con-ron` (`40,110`, verified), and Lean default.
- **Resource note:** full external export replay requires substantially more memory than `lake build` (e.g. `con-ron` peaked at `7,861,580 KiB` ≈ `7.5 GiB` RSS).

For detailed input classifications, classical citations, route differences, and open scope, see [`AUDIT_NOTES.md`](AUDIT_NOTES.md) and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv). For Comparator instructions, see [`../comparator/README.md`](../comparator/README.md).
