import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Dimension.Finrank
import ToricUnitEquations.Defs.CoreEngine

/-!
# Proofs of Theorem 3.1 Steps 1 & 3 (Relative Wronskian Cofactors & 3-Regime Pole Cancellation)
-/

noncomputable section

namespace ToricUnitEquations.Proofs

open ToricUnitEquations Matrix

/-- Helper: cofactor expansion along row 0 of the `(n+1) × (n+1)` matrix obtained by
prepending row `v` on top of an `n × (n+1)` matrix `Q`. -/
private lemma det_cons_row_eq_dot_cofactor {P : Type*} [Field P] {n : ℕ}
    (Q : Matrix (Fin n) (Fin (n + 1)) P) (v : Fin (n + 1) → P) :
    (Matrix.of (Fin.cons v (fun i => Q i))).det =
      ∑ j : Fin (n + 1), v j * (((-1 : P) ^ (j : ℕ)) * (Q.submatrix id j.succAbove).det) := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : (Matrix.of (Fin.cons v (fun i => Q i))).submatrix Fin.succ j.succAbove =
      Q.submatrix id j.succAbove := by
    ext i k
    simp [Matrix.submatrix, Matrix.of_apply]
  rw [hsub]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

/-- **Theorem 3.1, Step 1 (Cofactor proportionality):**
For any `n × (n + 1)` matrix `Q` over a field `P` with linearly independent rows and
`Q u = 0` (`u ≠ 0`), the signed maximal minors `c_j = (-1)^j det(Q_{\hat j})` satisfy
`∃ λ ≠ 0, ∀ j, c_j = λ * u j`. -/
theorem theorem_3_1_cofactor_proportionality_proved {P : Type*} [Field P] {n : ℕ}
    (Q : Matrix (Fin n) (Fin (n + 1)) P)
    (hQ : LinearIndependent P Q)
    (u : Fin (n + 1) → P) (hu : u ≠ 0) (hQu : Q.mulVec u = 0) :
    ∃ lam : P, lam ≠ 0 ∧
      ∀ j : Fin (n + 1),
        ((-1 : P) ^ (j : ℕ)) * (Q.submatrix id j.succAbove).det = lam * u j := by
  let c : Fin (n + 1) → P := fun j => ((-1 : P) ^ (j : ℕ)) * (Q.submatrix id j.succAbove).det
  -- Step 1: Q * c = 0 (since prepending row Q i to Q yields a matrix with two equal rows, det = 0).
  have hQc : Q.mulVec c = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hdet0 : (Matrix.of (Fin.cons (Q i) (fun r => Q r))).det = 0 := by
      apply Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
      ext k
      simp [Matrix.of_apply]
    rw [← det_cons_row_eq_dot_cofactor Q (Q i)]
    exact hdet0
  -- Step 2: c ≠ 0 (since the n rows of Q are linearly independent, some row v completes them to
  -- a basis of P^{n+1}, giving det(cons v Q) ≠ 0, hence dotProduct v c ≠ 0).
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hspan_top : Submodule.span P (Set.range Q) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      by_contra hv
      have hli : LinearIndependent P (Fin.cons v (fun i => Q i)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hsum
        have hg0 : g 0 = 0 := by
          by_contra hg0
          rw [Fin.sum_univ_succ] at hsum
          simp only [Fin.cons_zero, Fin.cons_succ] at hsum
          have hv_eq : v = -((g 0)⁻¹ • ∑ j : Fin n, g j.succ • Q j) := by
            have h1 : g 0 • v = -∑ j : Fin n, g j.succ • Q j :=
              eq_neg_of_add_eq_zero_left hsum
            have h2 := congrArg ((g 0)⁻¹ • ·) h1
            simp only [inv_smul_smul₀ hg0, smul_neg] at h2
            exact h2
          apply hv
          rw [hv_eq]
          apply Submodule.neg_mem
          apply Submodule.smul_mem
          apply Submodule.sum_mem
          intro j _
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hsumQ : ∑ j : Fin n, g j.succ • Q j = 0 := by
          rw [Fin.sum_univ_succ] at hsum
          simp only [Fin.cons_zero, Fin.cons_succ, hg0, zero_smul, zero_add] at hsum
          exact hsum
        have hgsucc : ∀ j : Fin n, g j.succ = 0 :=
          (Fintype.linearIndependent_iff.mp hQ) (fun j => g j.succ) hsumQ
        intro i
        refine Fin.cases hg0 hgsucc i
      have hdet_ne : (Matrix.of (Fin.cons v (fun i => Q i))).det ≠ 0 := by
        intro hdet
        have hdetT : (Matrix.of (Fin.cons v (fun i => Q i)))ᵀ.det = 0 := by
          rw [Matrix.det_transpose]; exact hdet
        obtain ⟨g, hg_ne, hMg⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
        let Mrow : Fin (n + 1) → (Fin (n + 1) → P) := Fin.cons v (fun r => Q r)
        have hsum0 : ∑ i : Fin (n + 1), g i • Mrow i = 0 := by
          ext k
          have hk := congrFun hMg k
          simpa [Mrow, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            mul_comm, Matrix.transpose_apply, Matrix.of_apply] using hk
        have hg0 := (Fintype.linearIndependent_iff.mp hli) g hsum0
        exact hg_ne (funext hg0)
      have hdet0 : (Matrix.of (Fin.cons v (fun i => Q i))).det = 0 := by
        rw [det_cons_row_eq_dot_cofactor]
        have : ∀ j : Fin (n + 1), ((-1 : P) ^ (j : ℕ)) * (Q.submatrix id j.succAbove).det = 0 :=
          fun j => congrFun hc0 j
        simp [this]
      exact hdet_ne hdet0
    -- Wait: finrank (span (range Q)) = n < n + 1 = finrank (Fin (n+1) → P), contradiction!
    have hrank_eq : Module.finrank P (Submodule.span P (Set.range Q)) = n := by
      rw [finrank_span_eq_card hQ, Fintype.card_fin]
    have htop_rank : Module.finrank P (⊤ : Submodule P (Fin (n + 1) → P)) = n + 1 := by
      rw [finrank_top, Module.finrank_fin_fun]
    rw [hspan_top] at hrank_eq
    omega
  -- Step 3: dim(ker (Q.mulVecLin)) = 1, so since u ≠ 0 and c ∈ ker, c = lam • u with lam ≠ 0.
  have hker_rank : Module.finrank P (LinearMap.ker Q.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    -- range Q.mulVecLin = ⊤ because rows of Q are linearly independent (surjective)
    have hrange : Module.finrank P (LinearMap.range Q.mulVecLin) = n := by
      -- rank(Q) = rank(Qᵀ) = finrank (span (range Q)) = n
      have hQ_range : LinearMap.range Qᵀ.mulVecLin = Submodule.span P (Set.range Q) := by
        rw [Matrix.range_mulVecLin]; rfl
      have hrankT : Qᵀ.rank = n := by
        unfold Matrix.rank
        rw [hQ_range, finrank_span_eq_card hQ, Fintype.card_fin]
      have hrankQ : Q.rank = n := by
        rw [← Matrix.rank_transpose, hrankT]
      exact hrankQ
    omega
  have hu_mem : u ∈ LinearMap.ker Q.mulVecLin := hQu
  have hc_mem : c ∈ LinearMap.ker Q.mulVecLin := hQc
  have hspan_u : Submodule.span P ({⟨u, hu_mem⟩} : Set (LinearMap.ker Q.mulVecLin)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hu_ne_ker : (⟨u, hu_mem⟩ : LinearMap.ker Q.mulVecLin) ≠ 0 := by
      intro h
      exact hu (congrArg Subtype.val h)
    rw [finrank_span_singleton hu_ne_ker, hker_rank]
  have hc_in : (⟨c, hc_mem⟩ : LinearMap.ker Q.mulVecLin) ∈
      Submodule.span P ({⟨u, hu_mem⟩} : Set (LinearMap.ker Q.mulVecLin)) := by
    rw [hspan_u]; trivial
  rw [Submodule.mem_span_singleton] at hc_in
  obtain ⟨lam, hlam⟩ := hc_in
  have hlam_eq : ∀ j, c j = lam * u j := by
    intro j
    have := congrArg (fun z : LinearMap.ker Q.mulVecLin => z.1 j) hlam
    simpa [Pi.smul_apply, smul_eq_mul] using this.symm
  have hlam_ne : lam ≠ 0 := by
    intro h0
    apply hc_ne
    ext j
    simp [hlam_eq j, h0]
  exact ⟨lam, hlam_ne, hlam_eq⟩

/-- **Theorem 3.1, Step 3:** Uniform 3-regime pole-order cancellation at `M = 2 n^2`. -/
theorem theorem_3_1_pole_cancellation_proved {n N : ℕ} (regime : WronskianRegime)
    (eP a : Fin N → ℤ) (heP : ∀ i, 1 ≤ eP i) (ha : ∀ i, 0 ≤ a i)
    (b_v e_k : ℤ) (hbv : 0 ≤ b_v)
    (hreg2 : regime = .interiorBaseNontrivial → 1 ≤ e_k ∧ e_k ≤ b_v)
    (v_c : Fin N → ℤ)
    (hvc : ∀ i,
      match regime with
      | .boundary | .interiorBaseNontrivial => -(n : ℤ) * ((n : ℤ) - 1) * eP i * a i ≤ v_c i
      | .interiorBaseTrivial => -2 * (n : ℤ) * ((n : ℤ) - 1) * eP i * a i ≤ v_c i)
    (ord_omega_L : ℤ)
    (hord : match regime with
      | .boundary | .interiorBaseTrivial =>
          b_v + ∑ i : Fin N, eP i * a i ≤ ord_omega_L
      | .interiorBaseNontrivial =>
          (b_v - 1) + ∑ i : Fin N, eP i * a i ≤ ord_omega_L) :
    let M : ℤ := 2 * (n : ℤ) ^ 2
    (∑ i : Fin N, eP i * a i ≤ ord_omega_L) ∧
    (0 ≤ (M - 2 * (n : ℤ) * ((n : ℤ) - 1)) * ∑ i : Fin N, eP i * a i) ∧
    ((M - 2 * (n : ℤ) * ((n : ℤ) - 1)) * ∑ i : Fin N, eP i * a i ≤
      M * ord_omega_L + ∑ i : Fin N, v_c i) ∧
    (0 ≤ M * ord_omega_L + ∑ i : Fin N, v_c i) := by
  intro M
  have hsum_nonneg : 0 ≤ ∑ i : Fin N, eP i * a i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (by linarith [heP i]) (ha i))
  have hM_diff : 0 ≤ M - 2 * (n : ℤ) * ((n : ℤ) - 1) := by
    have : M - 2 * (n : ℤ) * ((n : ℤ) - 1) = 2 * (n : ℤ) := by
      simp only [M]; ring
    rw [this]
    omega
  have hord_ge : ∑ i : Fin N, eP i * a i ≤ ord_omega_L := by
    cases regime with
    | boundary => linarith
    | interiorBaseTrivial => linarith
    | interiorBaseNontrivial =>
      obtain ⟨hek1, hekb⟩ := hreg2 rfl
      linarith
  have hvc_sum : -2 * (n : ℤ) * ((n : ℤ) - 1) * ∑ i : Fin N, eP i * a i ≤ ∑ i : Fin N, v_c i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hprod_nonneg : 0 ≤ eP i * a i := mul_nonneg (by linarith [heP i]) (ha i)
    have hnn1 : 0 ≤ (n : ℤ) * ((n : ℤ) - 1) := by
      cases n with
      | zero => norm_num
      | succ k => exact mul_nonneg (by omega) (by omega)
    cases regime with
    | boundary =>
      have hi := hvc i
      nlinarith
    | interiorBaseNontrivial =>
      have hi := hvc i
      nlinarith
    | interiorBaseTrivial =>
      have hi := hvc i
      nlinarith
  have hM_nonneg : 0 ≤ M := by simp only [M]; positivity
  have hmid : (M - 2 * (n : ℤ) * ((n : ℤ) - 1)) * ∑ i : Fin N, eP i * a i ≤
      M * ord_omega_L + ∑ i : Fin N, v_c i := by
    have h1 : M * ∑ i : Fin N, eP i * a i ≤ M * ord_omega_L :=
      mul_le_mul_of_nonneg_left hord_ge hM_nonneg
    nlinarith
  exact ⟨hord_ge, mul_nonneg hM_diff hsum_nonneg, hmid, le_trans (mul_nonneg hM_diff hsum_nonneg) hmid⟩

end ToricUnitEquations.Proofs
