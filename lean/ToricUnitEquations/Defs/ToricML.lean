import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ToricUnitEquations.Defs.UnitEquations

/-!
# Definitions for Uniform Toric Mordell–Lang

Mathlib definitions of:
- Complex algebraic torus `𝔾_{m,ℂ}^n = (Fin n → ℂˣ)`
- Monomial exponent box `ℳ_{n,D}` (`|ℳ_{n,D}| = C(n+D, n)`) and Laurent box `[-D₀, D₀]^n`
- Monomial kernels `G_R` and connected algebraic subtori `H` (via saturated sublattices of `ℤ^n`)
- Connected identity component `G_R^∘` (via lattice saturation)
- Explicit open in-paper intersection-theory interface (`ToricVarietyInterface`, using `projDeg`
  directly on translates for degree consistency) and pure Smith normal form minor-witness input
  (`SmithMinorWitnessInput`, strictly separated from the proved Hadamard determinant bound).
-/

noncomputable section

namespace ToricUnitEquations

/-- The complex algebraic torus `𝔾_{m,ℂ}^n = (ℂˣ)^n`. -/
abbrev ComplexTorus (n : ℕ) : Type := Fin n → ℂˣ

/-- Exponent box `ℳ_{n,D} := {α ∈ ℤ_{≥0}^n : ∑ α_i ≤ D}`. -/
def monomialBox (n D : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range (D + 1))).filter
    (fun α => ∑ i : Fin n, α i ≤ D)

/-- Box cardinality `M_{n,D} := |ℳ_{n,D}| = C(n + D, n)`. -/
def Mbox (n D : ℕ) : ℕ := Nat.choose (n + D) n

/-- Laurent exponent box `[-D_0, D_0]^n`. -/
def laurentBox (n D₀ : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc (-(D₀ : ℤ)) (D₀ : ℤ))

/-- Evaluate a nonnegative monomial `x^α` on `x ∈ (ℂˣ)^n`. -/
def evalMonomial {n : ℕ} (α : Fin n → ℕ) (x : ComplexTorus n) : ℂ :=
  ∏ i : Fin n, ((x i : ℂ) ^ (α i))

/-- Evaluate a Laurent character `x^β` (`β ∈ ℤ^n`) on `x ∈ (ℂˣ)^n`. -/
def evalChar {n : ℕ} (β : Fin n → ℤ) (x : ComplexTorus n) : ℂˣ :=
  ∏ i : Fin n, (x i) ^ (β i)

/-- Evaluate a complex polynomial supported on `ℳ_{n,D}` at `x ∈ (ℂˣ)^n`. -/
def evalBoxPoly {n D : ℕ} (c : (Fin n → ℕ) → ℂ) (x : ComplexTorus n) : ℂ :=
  ∑ α ∈ monomialBox n D, c α * evalMonomial α x

/-- Evaluate a Laurent polynomial supported on `[-D_0, D_0]^n` at `x ∈ (ℂˣ)^n`. -/
def evalLaurentPoly {n D₀ : ℕ} (c : (Fin n → ℤ) → ℂ) (x : ComplexTorus n) : ℂ :=
  ∑ β ∈ laurentBox n D₀, c β * (evalChar β x : ℂ)

/-- Embed `(Kˣ)^n` into `(ℂˣ)^n` for a subfield `K ⊂ ℂ`. -/
def embedTorus {n : ℕ} (K : Subfield ℂ) : (Fin n → Kˣ) →* ComplexTorus n where
  toFun x i := Units.map K.subtype.toMonoidHom (x i)
  map_one' := by ext i; simp
  map_mul' x y := by ext i; simp

/-- The coset `a · Γ` embedded inside `𝔾_{m,ℂ}^n`. -/
def embeddedCoset {n : ℕ} (K : Subfield ℂ)
    (Γ : Subgroup (Fin n → Kˣ)) (a : Fin n → Kˣ) : Set (ComplexTorus n) :=
  {y | ∃ x ∈ Γ, embedTorus K (a * x) = y}

/-- A saturated sublattice `L ≤ ℤ^n`: `k • β ∈ L` (`k ≠ 0`) implies `β ∈ L`.
By torus duality over `ℂ`, saturated sublattices of `ℤ^n` biject with connected
algebraic subtori `H ⊂ 𝔾_{m,ℂ}^n`. -/
structure ConnectedSubtorus (n : ℕ) where
  lattice : AddSubgroup (Fin n → ℤ)
  saturated : ∀ (k : ℤ) (β : Fin n → ℤ), k ≠ 0 → k • β ∈ lattice → β ∈ lattice

/-- The subgroup of `ℂ`-points of a connected algebraic subtorus `H ⊂ 𝔾_{m,ℂ}^n`. -/
def ConnectedSubtorus.toSubgroup {n : ℕ} (H : ConnectedSubtorus n) :
    Subgroup (ComplexTorus n) where
  carrier := {x | ∀ β ∈ H.lattice, evalChar β x = 1}
  mul_mem' {x y} hx hy β hβ := by
    have hx' : evalChar β x = 1 := hx β hβ
    have hy' : evalChar β y = 1 := hy β hβ
    change (∏ i, (x i * y i) ^ β i) = 1
    simp only [mul_zpow, Finset.prod_mul_distrib]
    exact by rw [show (∏ i, x i ^ β i) = 1 from hx', show (∏ i, y i ^ β i) = 1 from hy', mul_one]
  one_mem' β _ := by
    simp only [evalChar, Pi.one_apply, one_zpow, Finset.prod_const_one]
  inv_mem' {x} hx β hβ := by
    have hx' : evalChar β x = 1 := hx β hβ
    change (∏ i, (x i)⁻¹ ^ β i) = 1
    simp only [inv_zpow, Finset.prod_inv_distrib]
    rw [show (∏ i, x i ^ β i) = 1 from hx', inv_one]

/-- Translate `g · H ⊂ 𝔾_{m,ℂ}^n` of a connected algebraic subtorus `H`. -/
def subtorusTranslate {n : ℕ} (g : ComplexTorus n) (H : ConnectedSubtorus n) :
    Set (ComplexTorus n) :=
  {y | ∃ h ∈ H.toSubgroup, y = g * h}

/-- A translate `g · H ⊆ X` is maximal among connected-subtorus translates contained in `X`. -/
def IsMaximalTranslate {n : ℕ} (X : Set (ComplexTorus n))
    (g : ComplexTorus n) (H : ConnectedSubtorus n) : Prop :=
  subtorusTranslate g H ⊆ X ∧
  ∀ (g' : ComplexTorus n) (H' : ConnectedSubtorus n),
    subtorusTranslate g' H' ⊆ X →
    subtorusTranslate g H ⊆ subtorusTranslate g' H' →
    subtorusTranslate g' H' = subtorusTranslate g H

/-- Monomial kernel `G_R := {x ∈ (ℂˣ)^n : ∀ β ∈ R, x^β = 1}` for a set `R ⊆ ℤ^n`. -/
def monomialKernel {n : ℕ} (R : Set (Fin n → ℤ)) : Subgroup (ComplexTorus n) where
  carrier := {x | ∀ β ∈ R, evalChar β x = 1}
  mul_mem' {x y} hx hy β hβ := by
    have hx' : evalChar β x = 1 := hx β hβ
    have hy' : evalChar β y = 1 := hy β hβ
    change (∏ i, (x i * y i) ^ β i) = 1
    simp only [mul_zpow, Finset.prod_mul_distrib]
    exact by rw [show (∏ i, x i ^ β i) = 1 from hx', show (∏ i, y i ^ β i) = 1 from hy', mul_one]
  one_mem' β _ := by
    simp only [evalChar, Pi.one_apply, one_zpow, Finset.prod_const_one]
  inv_mem' {x} hx β hβ := by
    have hx' : evalChar β x = 1 := hx β hβ
    change (∏ i, (x i)⁻¹ ^ β i) = 1
    simp only [inv_zpow, Finset.prod_inv_distrib]
    rw [show (∏ i, x i ^ β i) = 1 from hx', inv_one]

/-- Saturation of `AddSubgroup.closure R` in `ℤ^n`, defining the identity component `G_R^∘`. -/
def satClosure {n : ℕ} (R : Set (Fin n → ℤ)) : ConnectedSubtorus n where
  lattice :=
    { carrier := {β | ∃ k : ℤ, k ≠ 0 ∧ k • β ∈ AddSubgroup.closure R}
      add_mem' := by
        rintro β₁ β₂ ⟨k₁, hk₁, h₁⟩ ⟨k₂, hk₂, h₂⟩
        refine ⟨k₁ * k₂, mul_ne_zero hk₁ hk₂, ?_⟩
        rw [smul_add]
        refine AddSubgroup.add_mem _ ?_ ?_
        · rw [mul_comm k₁ k₂, mul_smul]
          exact AddSubgroup.zsmul_mem _ h₁ k₂
        · rw [mul_smul]
          exact AddSubgroup.zsmul_mem _ h₂ k₁
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro β ⟨k, hk, h⟩
        exact ⟨k, hk, by simpa [smul_neg] using AddSubgroup.neg_mem _ h⟩ }
  saturated k β hk := by
    rintro ⟨m, hm, h⟩
    exact ⟨m * k, mul_ne_zero hm hk, by rwa [mul_smul]⟩

/-- Open in-paper algebraic-geometry interface for Section 6 (encoding the conclusions of
Lemmas 6.1 and 6.4, which combine classical intersection theory `[Hei83]`, `[Mum70]`, `[Ful98]`
with in-paper projection and character-relation arguments): assigns projective degree `projDeg`
directly to subsets of `𝔾_{m,ℂ}^n` (so translate degrees depend only on the translate subset
`subtorusTranslate g H`). -/
structure ToricVarietyInterface (n : ℕ) where
  IsZariskiClosed : Set (ComplexTorus n) → Prop
  projDeg : Set (ComplexTorus n) → ℕ
  /-- Conclusion of Lemma 6.1 (open in-paper geometric step): a nonempty Zariski-closed
  `X ⊂ 𝔾_{m,ℂ}^n` with `projDeg X ≤ D` is cut out set-theoretically by `s ≤ M_{n,D}`
  polynomials supported on `ℳ_{n,D}`. -/
  eq_deg :
    ∀ (D : ℕ) (X : Set (ComplexTorus n)),
      1 ≤ D → IsZariskiClosed X → X.Nonempty → projDeg X ≤ D →
      ∃ (s : ℕ) (f : Fin s → (Fin n → ℕ) → ℂ),
        s ≤ Mbox n D ∧
        X = {y : ComplexTorus n | ∀ j : Fin s, evalBoxPoly (D := D) (f j) y = 0}
  /-- Conclusion of Lemma 6.4 (open in-paper geometric step): every maximal connected-subtorus
  translate `g H ⊆ X` satisfies `projDeg (subtorusTranslate g H) ≤ D^n`. -/
  max_deg :
    ∀ (D : ℕ) (X : Set (ComplexTorus n)) (g : ComplexTorus n) (H : ConnectedSubtorus n),
      1 ≤ D → IsZariskiClosed X → projDeg X ≤ D →
      IsMaximalTranslate X g H →
      projDeg (subtorusTranslate g H) ≤ D ^ n

/-- Pure classical Smith normal form minor-witness input (strictly separated from the
Hadamard numerical bounds `2^{n/2} D^n` and shifted-box `2^{n/2} (2 n D₀)^n`, which are
proved in Lean from `lemma_6_3_hadamard_minor_bound`):
for any finite relation set `R ⊂ ℤ^n`, there exist rank `ρ ≤ n`, a `ρ × ρ` submatrix `B₀`
extracted from rows of `R` (with `det = 1` when `ρ = 0`), and coset representatives for
`monomialKernel R / satClosure R` of cardinality at most `|B₀.det|`. -/
structure SmithMinorWitnessInput (n : ℕ) : Prop where
  minor_witness :
    ∀ (R : Finset (Fin n → ℤ)),
      ∃ (ρ : ℕ) (_ : ρ ≤ n) (rows : Fin ρ → Fin n → ℤ) (cols : Fin ρ ↪ Fin n)
        (cosetReps : Finset (ComplexTorus n)),
        (∀ i : Fin ρ, rows i ∈ R) ∧
        (cosetReps.card : ℝ) ≤
          |(Matrix.of (fun (i j : Fin ρ) => (rows i (cols j) : ℝ))).det| ∧
        (∀ x ∈ monomialKernel (R : Set (Fin n → ℤ)),
          ∃ c ∈ cosetReps, x ∈ subtorusTranslate c (satClosure (R : Set (Fin n → ℤ))))

end ToricUnitEquations
