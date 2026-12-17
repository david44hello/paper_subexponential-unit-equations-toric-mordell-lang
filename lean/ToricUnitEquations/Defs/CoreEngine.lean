import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import ToricUnitEquations.Defs.UnitEquations

/-!
# Definitions for the Core Engine (Sections 2–5)

Definitions for:
- Exact Segre height presentations (Lemma 2.3)
- Deterministic rank-based contact compression (Lemma 2.5)
- Relative Wronskian cofactors & 3-regime pole cancellation (Theorem 3.1 Steps 1 & 3)
- Height-ordered greedy anchor cuts (Proposition 4.4(2) & Corollary 4.5)
- Explicit separation of:
  1. the **UNREFEREED** `[OAI26]` Theorem A inequality (`OAI26TruncatedVojtaInput`),
  2. the open in-paper arithmetic preparation interface (`GlobalPrepANTInput`), and
  3. the open in-paper geometric family stratification interface (`FamilyStratificationEngine`),
     with `badFams`, `B_Northcott`, and `sliceFams` constructed AFTER the Vojta output `(Z₀, C)`
     and all fiber/slice base witnesses guarded on nonempty buckets and actual branch points.
-/

noncomputable section

namespace ToricUnitEquations

/-- Coset `a · Γ ⊆ (Kˣ)^n`. -/
def unitCoset {K : Type*} [Field K] {n : ℕ}
    (Γ : Subgroup (Fin n → Kˣ)) (a : Fin n → Kˣ) : Set (Fin n → Kˣ) :=
  {y | ∃ g ∈ Γ, a * g = y}

/-- Normalized non-degenerate solutions to `y_1 + ... + y_n = 1` in the coset `a · Γ`. -/
def cosetSolSet {K : Type*} [Field K] {n : ℕ}
    (Γ : Subgroup (Fin n → Kˣ)) (a : Fin n → Kˣ) : Set (Fin n → Kˣ) :=
  {y | y ∈ unitCoset Γ a ∧ IsUnitSol (fun _ => 1) y ∧ IsNonDegenerate (fun _ => 1) y}

/-- Abstract weighted projective height over a finite set of places `M` with local
multiplicities `n_v ≥ 0` and degree `deg > 0`. -/
structure PlaceWeightSystem (M : Type*) [Fintype M] where
  deg : ℝ
  deg_pos : 0 < deg
  mult : M → ℝ
  mult_nonneg : ∀ v, 0 ≤ mult v

/-- Projective height `h([y_0 : ... : y_m]) = (1/deg) ∑_v n_v log max_j |y_j|_v`
for a tuple of non-negative local norms with positive max at each place. -/
noncomputable def weightedHeight {M : Type*} [Fintype M] (W : PlaceWeightSystem M)
    {m : ℕ} (normVal : M → Fin (m + 1) → ℝ) : ℝ :=
  (1 / W.deg) * ∑ v : M, W.mult v * Real.log (Finset.univ.sup' Finset.univ_nonempty (normVal v))

/-- Segre product of two local norm tuples: `|f_{1,α} f_{2,β}|_v = |f_{1,α}|_v * |f_{2,β}|_v`. -/
def segreNorm {M : Type*} {m₁ m₂ : ℕ}
    (f₁ : M → Fin (m₁ + 1) → ℝ) (f₂ : M → Fin (m₂ + 1) → ℝ) :
    M → Fin (m₁ + 1) × Fin (m₂ + 1) → ℝ :=
  fun v p => f₁ v p.1 * f₂ v p.2

/-- Support of a block vector `v(P) ∈ ⊕_{ω ∈ Ω} ℚ^{b_ω}`. -/
def blockSupp {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {b : Ω → ℕ}
    (v : (ω : Ω) → Fin (b ω) → ℚ) : Finset Ω :=
  Finset.univ.filter (fun ω => ∃ i : Fin (b ω), v ω i ≠ 0)

/-- Union of supports `𝒰(𝒮) := ⋃_{P ∈ 𝒮} supp(P)`. -/
def suppUnion {α Ω : Type*} [Fintype Ω] [DecidableEq Ω] {b : Ω → ℕ}
    (v : α → (ω : Ω) → Fin (b ω) → ℚ) (S : Finset α) : Finset Ω :=
  S.biUnion (fun P => blockSupp (v P))

/-- The three prime-divisor valuation regimes in Theorem 3.1 Step 3. -/
inductive WronskianRegime where
  /-- Regime 1: `E ⊂ D` (log lattices matching `K_W + D`). -/
  | boundary
  /-- Regime 2 (key): `E ⊄ D`, `v|_k` nontrivial (log splitting + unit `t_ℓ` yields `b_v ≥ e_k ≥ 1`). -/
  | interiorBaseNontrivial
  /-- Regime 3: `E ⊄ D`, `v|_k` trivial (ordinary lattices matching `K_W + D`). -/
  | interiorBaseTrivial
  deriving DecidableEq

/-- Proper prefix predicate for a subset `Z ⊆ (Fin N → α)` at prefix `a : Fin t → α`
(`t ≤ N - 1`): there exists a completion `(a_0, ..., a_{t-1}, rest)` outside `Z`. -/
def IsProperPrefix {α : Type*} {N : ℕ} (Z : Set (Fin N → α))
    (t : ℕ) (a : Fin t → α) : Prop :=
  ∃ f : Fin N → α, (∀ (i : Fin t) (hi : i.1 < N), f ⟨i.1, hi⟩ = a i) ∧ f ∉ Z

/-- Fiber slice `V_{b, (a_1, ..., a_t)} := {y : ∀ rest, (a_1, ..., a_t, y, rest) ∈ Z}`. -/
def prefixSlice {α : Type*} {N : ℕ} (Z : Set (Fin N → α))
    (t : ℕ) (ht : t < N) (a : Fin t → α) : Set α :=
  {y | ∀ f : Fin N → α,
    (∀ (i : Fin t) (hi : i.1 < N), f ⟨i.1, hi⟩ = a i) →
    f ⟨t, ht⟩ = y → f ∈ Z}

/-- **UNREFEREED upstream premise** (OpenAI preprint Dec 11, 2026, commit `0a7d702`,
§1.1, Theorem A, p. 2, eq. (1.1)).
Abstract numerical form of the projective specialization used in Proposition 4.3:
for every variety datum `V` (intended interpretation: a smooth projective integral `ℚ`-variety
`W` with reduced GNC divisor `D`, big line bundle `A`, finite height presentations, and model
over `ℤ[S_0^{-1}]`, or a finite tagged family thereof taking componentwise proper closed sets
and `max C`), degree bound `d ≥ 1`, and rational `η > 0`, there exist `Z₀` proper closed
containing the boundary and `C ≥ 1` such that
`h_L(w) ≤ d(ℚ(w)) + N_{S_0}^{(1)}(D, w) + η * h_A(w) + C` for all `w ∉ Z₀` of residue degree `≤ d`.
The existence of geometric models and algorithmic computability are outside this abstract form. -/
structure OAI26TruncatedVojtaInput where
  VarietyData : Type
  Point : VarietyData → Type
  InBoundary : (V : VarietyData) → Set (Point V)
  IsProperClosed : (V : VarietyData) → Set (Point V) → Prop
  resDeg : (V : VarietyData) → Point V → ℕ
  rootDisc : (V : VarietyData) → Point V → ℝ
  hL : (V : VarietyData) → Point V → ℝ
  hA : (V : VarietyData) → Point V → ℝ
  contactCount : (V : VarietyData) → Point V → ℝ
  vojta_ineq :
    ∀ (V : VarietyData) (d : ℕ) (_ : 1 ≤ d) (η : ℚ) (_ : 0 < η),
      ∃ (Z₀ : Set (Point V)) (C : ℕ),
        1 ≤ C ∧ IsProperClosed V Z₀ ∧ InBoundary V ⊆ Z₀ ∧
        ∀ w : Point V, w ∉ Z₀ → resDeg V w ≤ d →
          hL V w ≤ rootDisc V w + contactCount V w + (η : ℝ) * hA V w + (C : ℝ)

/-- Open in-paper algebraic-number-theory preparation interface for Proposition 2.6
(packaging subfield count `≤ d^d`, the Hadamard ideal-discriminant bound `d(F) ≤ 3 d H(y)`,
and the valuation block homomorphism of rank `≤ r + 1` with `w_F(supp_F(y)) ≤ 2n H(y)`),
strictly separated from our proved Lemma 2.5 (`lem:compression`) and Remark 2.7 (`rem:delta`). -/
structure GlobalPrepANTInput (n : ℕ) where
  H : ∀ {K : Type} [Field K] [NumberField K], (Fin n → Kˣ) → ℝ
  H_ge_one : ∀ {K : Type} [Field K] [NumberField K] (y : Fin n → Kˣ), 1 ≤ H y
  coordField : ∀ {K : Type} [Field K] [NumberField K], (Fin n → Kˣ) → Subfield K
  rootDisc : ∀ {K : Type} [Field K] [NumberField K], Subfield K → ℝ
  suppWeight : ∀ {K : Type} [Field K] [NumberField K],
    Subfield K → Finset (Fin n → Kˣ) → ℝ
  suppWeight_mono : ∀ {K : Type} [Field K] [NumberField K] (F : Subfield K)
    {S₁ S₂ : Finset (Fin n → Kˣ)}, S₁ ⊆ S₂ → suppWeight F S₁ ≤ suppWeight F S₂
  subfield_pigeonhole :
    ∀ {K : Type} [Field K] [NumberField K] (d : ℕ),
      1 ≤ d → Module.finrank ℚ K ≤ d →
      ∀ (T₀ : Finset (Fin n → Kˣ)), T₀.Nonempty →
        ∃ (F : Subfield K) (P : Finset (Fin n → Kˣ)),
          P ⊆ T₀ ∧ P.Nonempty ∧
          (∀ y ∈ P, coordField y = F) ∧
          (T₀.card : ℝ) ≤ (d : ℝ) ^ d * (P.card : ℝ)
  disc_le_three_d_H :
    ∀ {K : Type} [Field K] [NumberField K] (d : ℕ),
      1 ≤ d → Module.finrank ℚ K ≤ d →
      ∀ (F : Subfield K) (y : Fin n → Kˣ),
        coordField y = F → rootDisc F ≤ 3 * (d : ℝ) * H y
  valuation_block_data :
    ∀ {K : Type} [Field K] [NumberField K]
      (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
      ∀ (a : Fin n → Kˣ) (F : Subfield K) (P : Finset (Fin n → Kˣ)),
        P.Nonempty → (∀ y ∈ P, y ∈ unitCoset Γ a ∧ coordField y = F) →
        ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω)
          (w : Ω → ℝ) (v : (Fin n → Kˣ) → Ω → Fin n → ℚ),
          (∀ ω, 0 < w ω) ∧
          Module.finrank ℚ (Submodule.span ℚ (Set.range (fun y : P => v y.1))) ≤ multRank Γ + 1 ∧
          (∀ y ∈ P, ∑ ω ∈ blockSupp (v y), w ω ≤ 2 * (n : ℝ) * H y) ∧
          (∀ S : Finset (Fin n → Kˣ), S ⊆ P →
            suppWeight F S ≤ ∑ ω ∈ suppUnion v S, w ω)

/-- Prepared arithmetic hypothesis on a finite solution set `S ⊆ cosetSolSet Γ a`
over a fixed subfield `F ⊆ K` with constants `C_0, C_1`. -/
structure PreparedFamilySet {n : ℕ} (ant : GlobalPrepANTInput n)
    {K : Type} [Field K] [NumberField K]
    (Γ : Subgroup (Fin n → Kˣ)) (a : Fin n → Kˣ)
    (F : Subfield K) (C₀ C₁ : ℚ) (baseH : ℝ) (S : Finset (Fin n → Kˣ)) : Prop where
  subset_sol : ∀ y ∈ S, y ∈ cosetSolSet Γ a
  same_field : ∀ y ∈ S, ant.coordField y = F
  comp_bound : S.Nonempty →
    ∀ y ∈ S, ant.rootDisc F + ant.suppWeight F S ≤ (C₀ : ℝ) * ant.H y
  base_bound : S.Nonempty →
    ∀ y ∈ S, 1 + baseH ≤ (C₁ : ℝ) * ant.H y

/-- Open in-paper algebraic-geometry family stratification interface connecting our proved
combinatorial/inductive core (Lemma 2.5, Prop 4.3 amplification, Prop 4.4 greedy anchor cuts,
Lemma 5.4 variable drop, Prop 5.1 lexicographic induction, Theorem 1.1) to:
1. the **UNREFEREED** `[OAI26]` Theorem A inequality (`vojta`), and
2. the open in-paper algebraic-geometry constructions of Sections 3–5 (smooth SNC fiber-power
   models, Wronskian bigness, Stein base normalization, base-boundary charge, Northcott cutoff,
   and slice families; note a single `V` may encode a finite tagged family of integral models
   using common maxima `C_lift, C_2` before `N` and componentwise proper closed `Z₀` with `max C`).
Quantifier order matches the paper: `μ, C_lift, C₂, N, V` are chosen BEFORE `vojta.vojta_ineq`;
`badFams`, `B_Northcott`, and `sliceFams` are produced AFTER `(Z₀, C)` (still before `K, Γ, S`).
Base-point witnesses for `S_bad` and slice buckets `R` are required ONLY when nonempty, with
anchor prefixes restricted to points of `S_amp`. The combinatorial properness `Z_b ≠ Set.univ`
on `Option (Fin n → Kˣ)` (using `none` as a marker outside the finite set for geometric
completions outside the fiber slice) avoids requiring a `K`-rational point outside `Z_b`. -/
structure FamilyStratificationEngine (n : ℕ) (vojta : OAI26TruncatedVojtaInput)
    (ant : GlobalPrepANTInput n) where
  Family : Type
  fiberDim : Family → ℕ
  baseDim : Family → ℕ
  BasePt : Family → (K : Type) → [Field K] → [NumberField K] → Subfield K → Type
  baseHeight : ∀ (Y : Family) {K : Type} [Field K] [NumberField K] {F : Subfield K},
    BasePt Y K F → ℝ
  inFiber : ∀ (Y : Family) {K : Type} [Field K] [NumberField K] {F : Subfield K},
    BasePt Y K F → (Fin n → Kˣ) → Prop
  /-- Top-level family `(Spec ℚ, X_n^∘)` with `h(b) = 0`, containing normalized non-degenerate
  unit-equation solutions with exact coordinate field `F`. -/
  rootFamily : Family
  root_base_pt : ∀ (K : Type) [Field K] [NumberField K] (F : Subfield K), BasePt rootFamily K F
  root_base_height : ∀ (K : Type) [Field K] [NumberField K] (F : Subfield K),
    baseHeight rootFamily (root_base_pt K F) = 0
  root_in_fiber : ∀ (K : Type) [Field K] [NumberField K] (F : Subfield K) (y : Fin n → Kˣ),
    IsUnitSol (fun _ => 1) y → IsNonDegenerate (fun _ => 1) y → ant.coordField y = F →
    inFiber rootFamily (root_base_pt K F) y
  /-- Zero-dimensional Bézout bound `D_fin(B, Y)` when `p = 0` (open in-paper geometric step). -/
  zero_dim_bound :
    ∀ (Y : Family), fiberDim Y = 0 →
      ∃ D_fin : ℕ, ∀ {K : Type} [Field K] [NumberField K] {F : Subfield K}
        (b : BasePt Y K F) (S : Finset (Fin n → Kˣ)),
        (∀ y ∈ S, inFiber Y b y) → S.card ≤ D_fin
  /-- Geometric stratification & fiber-power model for `fiberDim Y > 0` (open in-paper geometric
  construction; `badFams`, `B_Northcott`, and `sliceFams` depend on the Vojta output `(Z₀, C)`). -/
  step_decompose :
    ∀ (Y : Family), 0 < fiberDim Y → ∀ (d : ℕ), 1 ≤ d → ∀ (C₀ C₁ : ℚ), 1 ≤ C₀ → 1 ≤ C₁ →
      ∃ (μ : ℕ) (C_lift : ℚ) (C₂ : ℕ),
        1 ≤ C_lift ∧ 1 ≤ C₂ ∧
        let M : ℕ := 2 * n ^ 2
        let C₁' : ℚ := C_lift * C₁
        let N : ℕ := Int.toNat ⌊(2 * (M : ℚ) * (C₀ + (C₂ : ℚ) * C₁') + C₁' : ℚ)⌋ + 2
        ∃ (V : vojta.VarietyData),
          ∀ (Z₀ : Set (vojta.Point V)) (C : ℕ),
            1 ≤ C → vojta.IsProperClosed V Z₀ → vojta.InBoundary V ⊆ Z₀ →
            (∀ w : vojta.Point V, w ∉ Z₀ → vojta.resDeg V w ≤ d →
              vojta.hL V w ≤ vojta.rootDisc V w + vojta.contactCount V w +
                (1 / (2 * (M : ℝ))) * vojta.hA V w + (C : ℝ)) →
            let H_thr : ℝ := 2 * (M : ℝ) * (C : ℝ) + (N : ℝ) - 1
            ∃ (badFams : List Family) (B_Northcott : ℕ) (sliceFams : Fin N → Family),
              (∀ Y' ∈ badFams,
                fiberDim Y' < fiberDim Y ∨ (fiberDim Y' = fiberDim Y ∧ baseDim Y' < baseDim Y)) ∧
              (∀ t : Fin N, fiberDim (sliceFams t) < fiberDim Y) ∧
              (∀ {K : Type} [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
                ∀ {F : Subfield K} (Γ : Subgroup (Fin n → Kˣ)) (a : Fin n → Kˣ)
                  (b : BasePt Y K F) (S : Finset (Fin n → Kˣ)),
                  (∀ y ∈ S, inFiber Y b y) →
                  PreparedFamilySet ant Γ a F C₀ C₁ (baseHeight Y b) S →
                  ∃ (S_bad : Fin badFams.length → Finset (Fin n → Kˣ))
                    (S_lin : Fin μ → Finset (Fin n → Kˣ))
                    (S_amp : Fin μ → Finset (Fin n → Kˣ)),
                    (∀ y ∈ S,
                      (∃ i, y ∈ S_bad i) ∨ (∃ j, y ∈ S_lin j) ∨ (∃ j, y ∈ S_amp j)) ∧
                    (∀ i : Fin badFams.length,
                      S_bad i ⊆ S ∧
                      ((S_bad i).Nonempty →
                        ∃ b' : BasePt (badFams.get i) K F,
                          (∀ y ∈ S_bad i, inFiber (badFams.get i) b' y) ∧
                          PreparedFamilySet ant Γ a F C₀ C₁ (baseHeight (badFams.get i) b') (S_bad i))) ∧
                    (∀ j : Fin μ,
                      S_lin j ⊆ S ∧
                      ∃ (μ_vec : Fin (n + 1) → K),
                        (¬ ∃ c : K, ∀ idx, μ_vec idx = c) ∧
                        (∀ y ∈ S_lin j,
                          μ_vec 0 * (-1 : K) +
                          ∑ idx : Fin n, μ_vec idx.succ * (y idx : K) = 0)) ∧
                    (∀ j : Fin μ,
                      S_amp j ⊆ S ∧
                      ∃ (b_h : ℝ),
                        (S_amp j).Nonempty →
                        (∀ y ∈ S_amp j, 1 + b_h ≤ (C₁' : ℝ) * ant.H y) ∧
                        ((S_amp j).filter (fun y => ant.H y ≤ H_thr)).card ≤ B_Northcott ∧
                        ∃ (Z_b : Set (Fin N → Option (Fin n → Kˣ))),
                          (Z_b ≠ Set.univ) ∧
                          (∀ f : Fin N → (Fin n → Kˣ),
                            (∀ i, f i ∈ (S_amp j).filter (fun y => H_thr < ant.H y)) →
                            (fun i => some (f i)) ∉ Z_b →
                            ∃ w : vojta.Point V,
                              w ∉ Z₀ ∧
                              vojta.resDeg V w ≤ d ∧
                              vojta.hL V w - (1 / (2 * (M : ℝ))) * vojta.hA V w =
                                (1 / (2 * (M : ℝ))) * ((∑ i : Fin N, (ant.H (f i) - 1)) - b_h) ∧
                              vojta.rootDisc V w + vojta.contactCount V w ≤
                                (C₂ : ℝ) * (1 + b_h) +
                                ant.rootDisc F +
                                ant.suppWeight F ((S_amp j).filter (fun y => H_thr < ant.H y))) ∧
                          (∀ (t : Fin N) (a_pref : Fin t.1 → (Fin n → Kˣ))
                             (R : Finset (Fin n → Kˣ)),
                            (∀ ℓ, a_pref ℓ ∈ S_amp j) →
                            IsProperPrefix Z_b t.1 (fun ℓ => some (a_pref ℓ)) →
                            (∀ y ∈ R, some y ∈ prefixSlice Z_b t.1 t.2 (fun ℓ => some (a_pref ℓ))) →
                            R ⊆ S_amp j → R.Nonempty →
                            ∃ b_t : BasePt (sliceFams t) K F,
                              baseHeight (sliceFams t) b_t =
                                b_h + ∑ ℓ : Fin t.1, (ant.H (a_pref ℓ) - 1) ∧
                              (∀ y ∈ R, inFiber (sliceFams t) b_t y))))

end ToricUnitEquations
