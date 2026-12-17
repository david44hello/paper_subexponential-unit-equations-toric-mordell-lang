import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Data.Set.Card

/-!
# Definitions for Unit Equations and $S$-Unit Equations

Mathlib definitions of multiplicative rank `dim_ℚ(Γ ⊗_ℤ ℚ)`, non-degenerate solutions to
`a_1 x_1 + ... + a_n x_n = 1`, $S$-unit subgroups `𝒪_{K,S}ˣ`, homogeneous projective classes
`[u_0 : ... : u_n] ∈ ℙ^n(K)`, and the classical Dirichlet $S$-unit scalar rank input.
-/

noncomputable section

namespace ToricUnitEquations

/-- The rational tensor product `ℚ ⊗_ℤ (Additive G)` of a commutative multiplicative group `G`.
Its `ℚ`-vector-space dimension equals `dim_ℚ(Γ ⊗_ℤ ℚ)` and annihilates torsion. -/
abbrev QTensor (G : Type*) [CommGroup G] : Type _ :=
  TensorProduct ℤ ℚ (Additive G)

/-- Multiplicative rank `r := dim_ℚ(Γ ⊗_ℤ ℚ)` of a commutative multiplicative group `G`
(allowing arbitrary torsion). -/
noncomputable def multRank (G : Type*) [CommGroup G] : ℕ :=
  Module.finrank ℚ (QTensor G)

/-- Finite multiplicative rank predicate: `dim_ℚ(Γ ⊗_ℤ ℚ) < ∞`. -/
abbrev FiniteMultRank (G : Type*) [CommGroup G] : Prop :=
  Module.Finite ℚ (QTensor G)

/-- Linear unit equation `a_1 x_1 + ... + a_n x_n = 1` over a field `K`. -/
def IsUnitSol {K : Type*} [Field K] {n : ℕ}
    (a x : Fin n → Kˣ) : Prop :=
  ∑ j : Fin n, (a j : K) * (x j : K) = 1

/-- Non-degeneracy of a unit-equation solution: no proper nonempty subsum
`∑_{j ∈ I} a_j x_j` (`∅ ≠ I ⊂neq {1, ..., n}`) vanishes. -/
def IsNonDegenerate {K : Type*} [Field K] {n : ℕ}
    (a x : Fin n → Kˣ) : Prop :=
  ∀ I : Finset (Fin n), I.Nonempty → I ≠ Finset.univ →
    ∑ j ∈ I, (a j : K) * (x j : K) ≠ 0

/-- The set of non-degenerate solutions `x ∈ Γ` to `∑_{j=1}^n a_j x_j = 1`. -/
def unitSolSet {K : Type*} [Field K] {n : ℕ}
    (Γ : Subgroup (Fin n → Kˣ)) (a : Fin n → Kˣ) : Set (Fin n → Kˣ) :=
  {x | x ∈ Γ ∧ IsUnitSol a x ∧ IsNonDegenerate a x}

/-- Quantitative subexponential unit-equation bound `ℳ(n)`:
for every degree bound `d ≥ 1` and rational `ε > 0`, there exists `C ≥ 1` (independent of
`K, Γ, r, a`) such that for every number field `K` with `[K : ℚ] ≤ d`, every finite-rank
subgroup `Γ ⊂ (Kˣ)^n`, and every `a ∈ (Kˣ)^n`, the set of non-degenerate solutions to
`a_1 x_1 + ... + a_n x_n = 1` in `Γ` is finite of cardinality at most `C * exp(ε * r)`.
Algorithmic computability of the constant is not formalized. -/
def UnitEquationBound (n : ℕ) : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (ε : ℚ), 0 < ε →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K ≤ d →
        ∀ (Γ : Subgroup (Fin n → Kˣ)), FiniteMultRank Γ →
          ∀ (a : Fin n → Kˣ),
            (unitSolSet Γ a).Finite ∧
            ((unitSolSet Γ a).ncard : ℝ) ≤
              C * Real.exp ((ε : ℝ) * (multRank Γ : ℝ))

/-- The $S$-unit subgroup `𝒪_{K,S}ˣ ⊂ Kˣ` for a finite set `S` of finite places
(`HeightOneSpectrum (NumberField.RingOfIntegers K)`): units having valuation `1` at every
finite place outside `S`. -/
def sUnitSubgroup (K : Type) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    Subgroup Kˣ where
  carrier := {u : Kˣ | ∀ v, v ∉ S → v.valuation K (u : K) = 1}
  mul_mem' {x y} hx hy v hv := by
    simp only [Units.val_mul, map_mul, hx v hv, hy v hv, mul_one]
  one_mem' v _ := by
    simp only [Units.val_one, map_one]
  inv_mem' {x} hx v hv := by
    have h1 : v.valuation K ((x⁻¹ : Kˣ) : K) * v.valuation K (x : K) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    rw [hx v hv, mul_one] at h1
    exact h1

/-- The $n$-fold product `(𝒪_{K,S}ˣ)^n ⊂ (Kˣ)^n`. -/
def sUnitPowSubgroup (K : Type) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (n : ℕ) : Subgroup (Fin n → Kˣ) :=
  Subgroup.pi Set.univ (fun _ => sUnitSubgroup K S)

/-- Projective scaling equivalence on `(Kˣ)^{n+1}`: `u ~ v ↔ ∃ c : Kˣ, ∀ j, u j = c * v j`. -/
def projUnitSetoid (K : Type*) [Field K] (n : ℕ) : Setoid (Fin (n + 1) → Kˣ) where
  r u v := ∃ c : Kˣ, ∀ j, u j = c * v j
  iseqv :=
    { refl := fun u => ⟨1, fun j => by simp⟩
      symm := fun ⟨c, hc⟩ => ⟨c⁻¹, fun j => by simp [hc j]⟩
      trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ * c₂, fun j => by simp [h₁ j, h₂ j, mul_assoc]⟩ }

/-- Projective classes `[u_0 : ... : u_n] ∈ ℙ^n(K)` with all coordinates nonzero. -/
abbrev ProjUnitTuple (K : Type*) [Field K] (n : ℕ) : Type _ :=
  Quotient (projUnitSetoid K n)

/-- Homogeneous non-degenerate equation `∑_{j=0}^n a_j u_j = 0` with no vanishing proper
nonempty subsum. -/
def IsHomogNonDegenerateSol {K : Type*} [Field K] {n : ℕ}
    (a u : Fin (n + 1) → Kˣ) : Prop :=
  (∑ j : Fin (n + 1), (a j : K) * (u j : K) = 0) ∧
  (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ →
    ∑ j ∈ I, (a j : K) * (u j : K) ≠ 0)

/-- Projective classes `[u_0 : ... : u_n] ∈ ℙ^n(K)` represented in `(𝒪_{K,S}ˣ)^{n+1}`
solving the non-degenerate homogeneous equation `∑_{j=0}^n a_j u_j = 0`. -/
def homogSUnitSolSet (K : Type) [Field K] [NumberField K]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
    {n : ℕ} (a : Fin (n + 1) → Kˣ) : Set (ProjUnitTuple K n) :=
  {q | ∃ u : Fin (n + 1) → Kˣ,
    Quotient.mk (projUnitSetoid K n) u = q ∧
    (∀ j, u j ∈ sUnitSubgroup K S) ∧
    IsHomogNonDegenerateSol a u}

/-- Classical refereed input (Dirichlet's $S$-unit theorem; e.g. Fili–Miner, Acta Arith. 162
(2014), §1.1, p. 355): for any number field `K` with `[K : ℚ] ≤ d` and finite set `S` of finite
places of `K`, `𝒪_{K,S}ˣ` has finite multiplicative rank at most `d - 1 + |S|`. -/
structure DirichletSUnitRankInput : Prop where
  finite_rank :
    ∀ (K : Type) [Field K] [NumberField K]
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))),
      FiniteMultRank (sUnitSubgroup K S)
  rank_le :
    ∀ (K : Type) [Field K] [NumberField K] (d : ℕ),
      1 ≤ d → Module.finrank ℚ K ≤ d →
      ∀ (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))),
        multRank (sUnitSubgroup K S) ≤ d - 1 + S.card

end ToricUnitEquations
