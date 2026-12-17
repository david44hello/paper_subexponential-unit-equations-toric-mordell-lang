/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ToricUnitEquations.Defs.ToricML

/-!
# K-Basis Descent and Hadamard–Smith Monomial Kernel Bounds (Lemmas 6.2 & 6.3)

Pure Mathlib formalization matching `ToricUnitEquations.Defs.ToricML` and
`ToricUnitEquations.Paper.Statements`:
- Exact cardinality `card_monomialBox : (monomialBox n D).card = Mbox n D` (`C(n + D, n)`).
- **Lemma 6.2 (`lemma_6_2_K_basis_descent_proved`)**: `K`-basis descent of complex defining
  equations supported on `monomialBox n D`.
- **Hadamard's determinant inequality** over `ℝ` and `ℂ` via `gramSchmidtOrthonormalBasis_det`.
- **Lemma 6.3 (`lemma_6_3_hadamard_minor_bound_proved`)**: Row-norm bound `‖α - β‖_2^2 ≤ 2 D^2`
  and minor determinant bound `|det B₀| ≤ (√2 D)^ρ ≤ 2^{n/2} D^n`.
-/

namespace ToricUnitEquations

open scoped BigOperators InnerProductSpace
open Finset

/-! ## Exact cardinality `|ℳ_{n, D}| = M_{n, D} = C(n + D, n)` -/

lemma mem_monomialBox_iff {n D : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialBox n D ↔ ∑ i : Fin n, α i ≤ D := by
  simp only [monomialBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hi : α i ≤ ∑ j : Fin n, α j :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Stars-and-bars cardinality `|monomialBox n D| = Nat.choose (n + D) n = Mbox n D`. -/
theorem card_monomialBox (n D : ℕ) : (monomialBox n D).card = Mbox n D := by
  unfold Mbox
  induction n generalizing D with
  | zero =>
    have huniq : monomialBox 0 D = {Fin.elim0} := by
      ext α
      simp [mem_monomialBox_iff, Subsingleton.elim α Fin.elim0]
    rw [huniq, Finset.card_singleton]
    simp
  | succ n ihn =>
    induction D with
    | zero =>
      have huniq : monomialBox (n + 1) 0 = {fun _ => 0} := by
        ext α
        simp only [mem_monomialBox_iff, Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
          true_implies, Finset.mem_singleton]
        exact funext_iff.symm
      rw [huniq, Finset.card_singleton]
      simp
    | succ D ihD =>
      let S0 := (monomialBox (n + 1) (D + 1)).filter (fun α => α 0 = 0)
      let S1 := (monomialBox (n + 1) (D + 1)).filter (fun α => α 0 ≠ 0)
      have hsplit : (monomialBox (n + 1) (D + 1)).card = S0.card + S1.card := by
        simpa [S0, S1] using (Finset.card_filter_add_card_filter_not
          (s := monomialBox (n + 1) (D + 1)) (p := fun α => α 0 = 0)).symm
      have hS0 : S0.card = (monomialBox n (D + 1)).card := by
        refine Finset.card_bij (fun α _ => Fin.tail α) ?_ ?_ ?_
        · intro α hα
          rcases Finset.mem_filter.mp hα with ⟨hm, h0⟩
          rw [mem_monomialBox_iff, Fin.sum_univ_succ, h0, zero_add] at hm
          exact mem_monomialBox_iff.mpr hm
        · intro α₁ h₁ α₂ h₂ htail
          have h0₁ : α₁ 0 = 0 := (Finset.mem_filter.mp h₁).2
          have h0₂ : α₂ 0 = 0 := (Finset.mem_filter.mp h₂).2
          ext i
          refine Fin.cases ?_ ?_ i
          · exact h0₁.trans h0₂.symm
          · intro j; exact congrFun htail j
        · intro β hβ
          refine ⟨Fin.cons 0 β, ?_, by ext i; simp⟩
          rw [Finset.mem_filter]
          refine ⟨?_, rfl⟩
          rw [mem_monomialBox_iff, Fin.sum_univ_succ, Fin.cons_zero, zero_add]
          simpa [Fin.tail_cons] using mem_monomialBox_iff.mp hβ
      have hS1 : S1.card = (monomialBox (n + 1) D).card := by
        refine Finset.card_bij (fun α _ => Fin.cons (α 0 - 1) (Fin.tail α)) ?_ ?_ ?_
        · intro α hα
          rcases Finset.mem_filter.mp hα with ⟨hm, h0⟩
          rw [mem_monomialBox_iff, Fin.sum_univ_succ] at hm
          rw [mem_monomialBox_iff, Fin.sum_univ_succ, Fin.cons_zero]
          have : ∑ i : Fin n, Fin.cons (α 0 - 1) (Fin.tail α) i.succ = ∑ i : Fin n, α i.succ := by
            refine Finset.sum_congr rfl (fun i _ => by simp [Fin.tail])
          rw [this]
          omega
        · intro α₁ h₁ α₂ h₂ heq
          have h0₁ : α₁ 0 ≠ 0 := (Finset.mem_filter.mp h₁).2
          have h0₂ : α₂ 0 ≠ 0 := (Finset.mem_filter.mp h₂).2
          have hhead := congrFun heq 0
          simp only [Fin.cons_zero] at hhead
          ext i
          refine Fin.cases ?_ ?_ i
          · omega
          · intro j
            have hsucc := congrFun heq j.succ
            simpa [Fin.cons_succ, Fin.tail] using hsucc
        · intro β hβ
          refine ⟨Fin.cons (β 0 + 1) (Fin.tail β), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨?_, by simp⟩
            rw [mem_monomialBox_iff, Fin.sum_univ_succ] at hβ
            rw [mem_monomialBox_iff, Fin.sum_univ_succ, Fin.cons_zero]
            have : ∑ i : Fin n, Fin.cons (β 0 + 1) (Fin.tail β) i.succ = ∑ i : Fin n, β i.succ := by
              refine Finset.sum_congr rfl (fun i _ => by simp [Fin.tail])
            rw [this]
            omega
          · ext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j; simp [Fin.tail]
      rw [hsplit, hS0, hS1, ihn (D + 1), ihD]
      have h1 : n + 1 + (D + 1) = (n + D + 1) + 1 := by omega
      have h2 : n + (D + 1) = n + D + 1 := by omega
      have h3 : n + 1 + D = n + D + 1 := by omega
      rw [h1, h2, h3]
      exact (Nat.choose_succ_succ (n + D + 1) n).symm

/-! ## Lemma 6.2 (`lem:descent`): K-basis descent of complex defining equations -/

/-- **Lemma 6.2 (`lem:descent`):** `K`-basis descent of complex defining equations. -/
theorem lemma_6_2_K_basis_descent_proved {n D : ℕ} (K : Subfield ℂ)
    {s : ℕ} (hs : s ≤ Mbox n D) (f : Fin s → (Fin n → ℕ) → ℂ) :
    ∃ (Q : ℕ) (g : Fin Q → (Fin n → ℕ) → K),
      Q ≤ Mbox n D ^ 2 ∧
      (∀ y : ComplexTorus n,
        (∀ q : Fin Q, evalBoxPoly (D := D) (fun α => (g q α : ℂ)) y = 0) →
        (∀ j : Fin s, evalBoxPoly (D := D) (f j) y = 0)) ∧
      (∀ x : Fin n → Kˣ,
        (∀ q : Fin Q, evalBoxPoly (D := D) (fun α => (g q α : ℂ)) (embedTorus K x) = 0) ↔
        (∀ j : Fin s, evalBoxPoly (D := D) (f j) (embedTorus K x) = 0)) := by
  classical
  let S : Finset (Fin n → ℕ) := monomialBox n D
  have hScard : S.card = Mbox n D := card_monomialBox n D
  let W : Fin s → Submodule K ℂ := fun j => Submodule.span K (f j '' (S : Set (Fin n → ℕ)))
  have hW_fin : ∀ j : Fin s, Module.Finite K (W j) := fun j =>
    Module.Finite.span_of_finite K ((S.finite_toSet).image (f j))
  let t : Fin s → ℕ := fun j => Module.finrank K (W j)
  have ht_le : ∀ j : Fin s, t j ≤ Mbox n D := by
    intro j
    have : Module.Finite K (W j) := hW_fin j
    have h1 : Module.finrank K (W j) ≤ (S.image (f j)).card := by
      have hspan : W j = Submodule.span K ((S.image (f j) : Finset ℂ) : Set ℂ) := by
        simp [W, Finset.coe_image]
      rw [hspan]
      simpa using finrank_span_le_card (R := K) ((S.image (f j) : Finset ℂ) : Set ℂ)
    exact (h1.trans Finset.card_image_le).trans_eq hScard
  let e : ∀ j : Fin s, Module.Basis (Fin (t j)) K (W j) := fun j =>
    haveI : Module.Finite K (W j) := hW_fin j
    Module.finBasis K (W j)
  let a : ∀ j : Fin s, Fin (t j) → (Fin n → ℕ) → K := fun j u α =>
    if hα : α ∈ S then
      ((e j).repr ⟨f j α, Submodule.subset_span ⟨α, hα, rfl⟩⟩) u
    else 0
  have hf_decomp : ∀ (j : Fin s) (α : Fin n → ℕ), α ∈ S →
      f j α = ∑ u : Fin (t j), (a j u α : ℂ) * ((e j u : W j) : ℂ) := by
    intro j α hα
    have hsum := (e j).sum_repr ⟨f j α, Submodule.subset_span ⟨α, hα, rfl⟩⟩
    have hval := congrArg Subtype.val hsum
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def] at hval
    rw [← hval]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp only [a, hα, ↓reduceDIte]
    rfl
  let ι := Σ j : Fin s, Fin (t j)
  let Q : ℕ := Fintype.card ι
  let eqv : Fin Q ≃ ι := (Fintype.equivFin ι).symm
  let g : Fin Q → (Fin n → ℕ) → K := fun q => a (eqv q).1 (eqv q).2
  have hQ_le : Q ≤ Mbox n D ^ 2 := by
    have hcard : Q = ∑ j : Fin s, t j := by simp [Q, ι, Fintype.card_sigma]
    rw [hcard, sq]
    calc ∑ j : Fin s, t j
        ≤ ∑ _j : Fin s, Mbox n D := Finset.sum_le_sum (fun j _ => ht_le j)
      _ = s * Mbox n D := by simp
      _ ≤ Mbox n D * Mbox n D := Nat.mul_le_mul_right (Mbox n D) hs
  have heval_decomp : ∀ (j : Fin s) (y : ComplexTorus n),
      evalBoxPoly (D := D) (f j) y =
        ∑ u : Fin (t j), ((e j u : W j) : ℂ) *
          evalBoxPoly (D := D) (fun α => (a j u α : ℂ)) y := by
    intro j y
    unfold evalBoxPoly
    calc ∑ α ∈ S, f j α * evalMonomial α y
        = ∑ α ∈ S, (∑ u : Fin (t j), (a j u α : ℂ) * ((e j u : W j) : ℂ)) *
            evalMonomial α y :=
            Finset.sum_congr rfl (fun α hα => by rw [hf_decomp j α hα])
      _ = ∑ α ∈ S, ∑ u : Fin (t j),
            ((e j u : W j) : ℂ) * ((a j u α : ℂ) * evalMonomial α y) :=
            Finset.sum_congr rfl (fun α _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun u _ => by ring))
      _ = ∑ u : Fin (t j), ∑ α ∈ S,
            ((e j u : W j) : ℂ) * ((a j u α : ℂ) * evalMonomial α y) := Finset.sum_comm
      _ = ∑ u : Fin (t j), ((e j u : W j) : ℂ) *
            ∑ α ∈ S, (a j u α : ℂ) * evalMonomial α y :=
            Finset.sum_congr rfl (fun u _ => by rw [Finset.mul_sum])
  -- Evaluating K-polynomial on embedTorus K x lands in K
  let evalK : ((Fin n → ℕ) → K) → (Fin n → Kˣ) → K :=
    fun c x => ∑ α ∈ S, c α * ∏ i : Fin n, ((x i : K) ^ (α i))
  have heval_embed : ∀ (c : (Fin n → ℕ) → K) (x : Fin n → Kˣ),
      evalBoxPoly (D := D) (fun α => (c α : ℂ)) (embedTorus K x) = (evalK c x : ℂ) := by
    intro c x
    simp [evalBoxPoly, evalMonomial, evalK, embedTorus, S]
  have hga : ∀ (j : Fin s) (u : Fin (t j)), g (eqv.symm ⟨j, u⟩) = a j u := by
    intro j u
    show a (eqv (eqv.symm ⟨j, u⟩)).1 (eqv (eqv.symm ⟨j, u⟩)).2 = a j u
    rw [Equiv.apply_symm_apply]
  refine ⟨Q, g, hQ_le, ?_, ?_⟩
  · -- X_K ⊆ X
    intro y hg j
    rw [heval_decomp j y]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    have hq := hg (eqv.symm ⟨j, u⟩)
    rw [hga j u] at hq
    rw [hq, mul_zero]
  · -- X_K ∩ (Kˣ)^n = X ∩ (Kˣ)^n
    intro x
    constructor
    · intro hg j
      rw [heval_decomp j (embedTorus K x)]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      have hq := hg (eqv.symm ⟨j, u⟩)
      rw [hga j u] at hq
      rw [hq, mul_zero]
    · intro hf q
      generalize hpair : eqv q = p
      rcases p with ⟨j, u⟩
      have hgq : g q = a j u := by
        show a (eqv q).1 (eqv q).2 = a j u
        rw [hpair]
      rw [hgq, heval_embed]
      have hfj := hf j
      rw [heval_decomp j (embedTorus K x)] at hfj
      have hsum_W : ∑ v : Fin (t j), evalK (a j v) x • (e j v) = (0 : W j) := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def,
          ZeroMemClass.coe_zero]
        rw [← hfj]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [heval_embed, mul_comm]
        rfl
      have hlin := (Fintype.linearIndependent_iff.mp (e j).linearIndependent)
        (fun v => evalK (a j v) x) hsum_W
      rw [hlin u]
      rfl

/-! ## Hadamard's determinant inequality over `ℝ` and `ℂ` -/

/-- **Hadamard's determinant inequality** over `𝕜` (`ℝ` or `ℂ`):
for any square matrix `A : Matrix (Fin m) (Fin m) 𝕜`,
`‖A.det‖ ≤ ∏ j, ‖col_j(A)‖₂`. -/
theorem hadamard_det_norm_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) 𝕜) :
    ‖A.det‖ ≤ ∏ j : Fin m, ‖(WithLp.toLp 2 (fun i => A i j) : EuclideanSpace 𝕜 (Fin m))‖ := by
  let f : Fin m → EuclideanSpace 𝕜 (Fin m) := fun j => WithLp.toLp 2 (fun i => A i j)
  have hdim : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) := by
    simp [finrank_euclideanSpace]
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  let e := EuclideanSpace.basisFun (Fin m) 𝕜
  have hdet_eq : ‖b.toBasis.det f‖ = ‖A.det‖ := by
    have h1 : b.toBasis.det f = (b.toBasis.det e.toBasis) * (e.toBasis.det f) := by
      simp only [Module.Basis.det_apply]
      rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix]
    have hunit : ‖b.toBasis.det e.toBasis‖ = 1 := by
      let M : Matrix (Fin m) (Fin m) 𝕜 := b.toBasis.toMatrix e.toBasis
      have hM_mul : M * M.conjTranspose = 1 := by
        ext i j
        simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
        have hterm : ∀ k : Fin m, ⟪b i, e k⟫_𝕜 * star ⟪b j, e k⟫_𝕜 = ⟪b i, e k⟫_𝕜 * ⟪e k, b j⟫_𝕜 := by
          intro k
          rw [RCLike.star_def, inner_conj_symm]
        simp_rw [hterm]
        rw [e.sum_inner_mul_inner (b i) (b j)]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
          simp
        · simp only [hij, ↓reduceIte]
          exact b.orthonormal.2 hij
      have hmul : M.det * star M.det = 1 := by
        rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hM_mul, Matrix.det_one]
      have hnorm_sq : ‖M.det‖ * ‖M.det‖ = 1 := by
        have := congrArg (fun z : 𝕜 => ‖z‖) hmul
        simpa [norm_mul, norm_star] using this
      have hdet_u : ‖M.det‖ = 1 := by
        nlinarith [norm_nonneg M.det]
      simpa [M, Module.Basis.det_apply] using hdet_u
    have he_det : e.toBasis.det f = A.det := by
      rw [Module.Basis.det_apply]
      congr 1
    rw [h1, norm_mul, hunit, one_mul, he_det]
  rw [← hdet_eq, InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod]
  have hprod_le : ∀ (s : Finset (Fin m)) (u v : Fin m → ℝ),
      (∀ i ∈ s, 0 ≤ u i) → (∀ i ∈ s, u i ≤ v i) → ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := by
    intro s u v hu huv
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (huv a (Finset.mem_insert_self a s))
        (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
            (fun i hi => huv i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg (fun i hi => hu i (Finset.mem_insert_of_mem hi)))
        (le_trans (hu a (Finset.mem_insert_self a s)) (huv a (Finset.mem_insert_self a s)))
  refine hprod_le Finset.univ _ _ (fun j _ => norm_nonneg _) (fun j _ => ?_)
  calc ‖⟪b j, f j⟫_𝕜‖
      ≤ ‖b j‖ * ‖f j‖ := norm_inner_le_norm (b j) (f j)
    _ = 1 * ‖f j‖ := by rw [b.orthonormal.1 j]
    _ = ‖f j‖ := one_mul _

/-- Squared column-norm version of Hadamard's inequality over `ℝ` or `ℂ`. -/
theorem hadamard_det_sq_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) 𝕜) :
    ‖A.det‖ ^ 2 ≤ ∏ j : Fin m, ∑ i : Fin m, ‖A i j‖ ^ 2 := by
  have h := hadamard_det_norm_le A
  have hsq : ‖A.det‖ ^ 2 ≤
      (∏ j : Fin m, ‖(WithLp.toLp 2 (fun i => A i j) : EuclideanSpace 𝕜 (Fin m))‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← Finset.prod_pow] at hsq
  refine hsq.trans_eq ?_
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [EuclideanSpace.norm_sq_eq]

/-- Row-norm version of Hadamard's inequality over `ℝ`:
`|A.det| ^ 2 ≤ ∏ i, ∑ j, (A i j) ^ 2`. -/
theorem hadamard_det_sq_le_rows_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    |A.det| ^ 2 ≤ ∏ i : Fin m, ∑ j : Fin m, (A i j) ^ 2 := by
  have h := hadamard_det_sq_le A.transpose
  rw [Matrix.det_transpose] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-! ## Lemma 6.3 (`lem:smith`): Hadamard Row-Norm & Minor Determinant Bound -/

/-- Row-norm bound for difference of two exponent vectors in `monomialBox n D`:
`∑ k, ((α k : ℝ) - (β k : ℝ)) ^ 2 ≤ 2 * (D : ℝ) ^ 2`. -/
theorem diff_row_norm_sq_le {n D : ℕ} {α β : Fin n → ℕ}
    (hα : α ∈ monomialBox n D) (hβ : β ∈ monomialBox n D) :
    ∑ k : Fin n, ((α k : ℝ) - (β k : ℝ)) ^ 2 ≤ 2 * (D : ℝ) ^ 2 := by
  have hsum_sq_le : ∀ γ : Fin n → ℕ, ∑ k : Fin n, (γ k : ℝ) ^ 2 ≤ (∑ k : Fin n, (γ k : ℝ)) ^ 2 := by
    intro γ
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => Nat.cast_nonneg _)
  have hα_sum : ∑ k : Fin n, (α k : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (mem_monomialBox_iff.mp hα)
  have hβ_sum : ∑ k : Fin n, (β k : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (mem_monomialBox_iff.mp hβ)
  have hstep1 : ∑ k : Fin n, ((α k : ℝ) - (β k : ℝ)) ^ 2 ≤
      ∑ k : Fin n, ((α k : ℝ) ^ 2 + (β k : ℝ) ^ 2) := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hprod : (0 : ℝ) ≤ (α k : ℝ) * (β k : ℝ) := by positivity
    nlinarith
  have hα_sq : (∑ k : Fin n, (α k : ℝ)) ^ 2 ≤ (D : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _)) hα_sum 2
  have hβ_sq : (∑ k : Fin n, (β k : ℝ)) ^ 2 ≤ (D : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _)) hβ_sum 2
  calc ∑ k : Fin n, ((α k : ℝ) - (β k : ℝ)) ^ 2
      ≤ ∑ k : Fin n, ((α k : ℝ) ^ 2 + (β k : ℝ) ^ 2) := hstep1
    _ = (∑ k : Fin n, (α k : ℝ) ^ 2) + (∑ k : Fin n, (β k : ℝ) ^ 2) := Finset.sum_add_distrib
    _ ≤ (∑ k : Fin n, (α k : ℝ)) ^ 2 + (∑ k : Fin n, (β k : ℝ)) ^ 2 :=
        add_le_add (hsum_sq_le α) (hsum_sq_le β)
    _ ≤ (D : ℝ) ^ 2 + (D : ℝ) ^ 2 := add_le_add hα_sq hβ_sq
    _ = 2 * (D : ℝ) ^ 2 := by ring

/-- **Lemma 6.3 (`lem:smith`), Hadamard Row-Norm & Minor Determinant Bound**:
Every `ρ × ρ` submatrix `B₀` (`ρ ≤ n`) whose rows have the form `α - β` with
`α, β ∈ ℳ_{n,D}` satisfies `|det B₀| ≤ (√2 D)^ρ ≤ 2^{n/2} D^n`. -/
theorem lemma_6_3_hadamard_minor_bound_proved {n D ρ : ℕ} (hD : 1 ≤ D) (hρ : ρ ≤ n)
    (B₀ : Matrix (Fin ρ) (Fin ρ) ℝ)
    (hrows : ∀ i : Fin ρ, ∃ α ∈ monomialBox n D, ∃ β ∈ monomialBox n D,
      ∃ cols : Fin ρ ↪ Fin n, ∀ j : Fin ρ, B₀ i j = (α (cols j) : ℝ) - (β (cols j) : ℝ)) :
    |B₀.det| ≤ (Real.sqrt 2 * (D : ℝ)) ^ ρ ∧
    |B₀.det| ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * (D : ℝ) ^ n := by
  have hhad := hadamard_det_sq_le_rows_real B₀
  have hrow_le : ∀ i : Fin ρ, ∑ j : Fin ρ, (B₀ i j) ^ 2 ≤ 2 * (D : ℝ) ^ 2 := by
    intro i
    rcases hrows i with ⟨α, hα, β, hβ, cols, hrow⟩
    have hsub : ∑ j : Fin ρ, (B₀ i j) ^ 2 ≤ ∑ k : Fin n, ((α k : ℝ) - (β k : ℝ)) ^ 2 := by
      have hterm : ∀ j : Fin ρ, (B₀ i j) ^ 2 = ((α (cols j) : ℝ) - (β (cols j) : ℝ)) ^ 2 :=
        fun j => by rw [hrow j]
      simp_rw [hterm]
      rw [← Finset.sum_image (f := fun k : Fin n => ((α k : ℝ) - (β k : ℝ)) ^ 2)
        (fun a _ b _ h => cols.injective h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
    exact hsub.trans (diff_row_norm_sq_le hα hβ)
  have hprod_le : ∀ (s : Finset (Fin ρ)) (u v : Fin ρ → ℝ),
      (∀ i ∈ s, 0 ≤ u i) → (∀ i ∈ s, u i ≤ v i) → ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := by
    intro s u v hu huv
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (huv a (Finset.mem_insert_self a s))
        (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
            (fun i hi => huv i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg (fun i hi => hu i (Finset.mem_insert_of_mem hi)))
        (le_trans (hu a (Finset.mem_insert_self a s)) (huv a (Finset.mem_insert_self a s)))
  have hsq : |B₀.det| ^ 2 ≤ (2 * (D : ℝ) ^ 2) ^ ρ := by
    calc |B₀.det| ^ 2
        ≤ ∏ i : Fin ρ, ∑ j : Fin ρ, (B₀ i j) ^ 2 := hhad
      _ ≤ ∏ _i : Fin ρ, (2 * (D : ℝ) ^ 2) :=
          hprod_le Finset.univ _ _ (fun i _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
            (fun i _ => hrow_le i)
      _ = (2 * (D : ℝ) ^ 2) ^ ρ := by simp
  have hbound1 : |B₀.det| ≤ (Real.sqrt 2 * (D : ℝ)) ^ ρ := by
    have hsq1 : ((Real.sqrt 2 * (D : ℝ)) ^ ρ) ^ 2 = (2 * (D : ℝ) ^ 2) ^ ρ := by
      rw [← pow_mul, mul_comm ρ 2, pow_mul, mul_pow, Real.sq_sqrt (by norm_num)]
    have hnn1 : 0 ≤ (Real.sqrt 2 * (D : ℝ)) ^ ρ := by positivity
    nlinarith [abs_nonneg B₀.det]
  have hbound2 : |B₀.det| ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * (D : ℝ) ^ n := by
    have h2D2_ge1 : (1 : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      nlinarith
    have hsq_n : |B₀.det| ^ 2 ≤ (2 * (D : ℝ) ^ 2) ^ n :=
      hsq.trans (pow_le_pow_right₀ h2D2_ge1 hρ)
    have hrhs_sq : ((2 : ℝ) ^ ((n : ℝ) / 2) * (D : ℝ) ^ n) ^ 2 = (2 * (D : ℝ) ^ 2) ^ n := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
      have hdiv : ((n : ℝ) / 2) * (2 : ℕ) = (n : ℝ) := by push_cast; ring
      rw [hdiv, Real.rpow_natCast, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    have hrhs_nonneg : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * (D : ℝ) ^ n := by positivity
    nlinarith [abs_nonneg B₀.det]
  exact ⟨hbound1, hbound2⟩

end ToricUnitEquations
