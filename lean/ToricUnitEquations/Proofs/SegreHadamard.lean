import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Adjoin.Basic
import ToricUnitEquations.Defs.CoreEngine

/-!
# Proofs of Lemma 2.3 (Segre Cancellation), Lemma 2.4 (Hadamard Core),
and Proposition 4.2(1) (Base-Boundary Charge Inequality)
-/

noncomputable section

namespace ToricUnitEquations.Proofs

open ToricUnitEquations Finset

/-- Helper: supremum of a product over a product finset equals product of suprema. -/
private lemma sup'_segre_mul {m₁ m₂ : ℕ}
    (a : Fin (m₁ + 1) → ℝ) (b : Fin (m₂ + 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (m₁ + 1) × Fin (m₂ + 1) => a p.1 * b p.2) =
    (Finset.univ.sup' Finset.univ_nonempty a) * (Finset.univ.sup' Finset.univ_nonempty b) := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro p _
    exact mul_le_mul (Finset.le_sup' a (Finset.mem_univ p.1))
      (Finset.le_sup' b (Finset.mem_univ p.2)) (hb p.2)
      (le_trans (ha p.1) (Finset.le_sup' a (Finset.mem_univ p.1)))
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty b
    rw [hi₀, hj₀]
    exact Finset.le_sup' (f := fun p : Fin (m₁ + 1) × Fin (m₂ + 1) => a p.1 * b p.2)
      (Finset.mem_univ (i₀, j₀))

/-- **Lemma 2.3, Part 1:** Exact Segre height additivity `h(Seg(f₁, f₂)) = h(f₁) + h(f₂)`. -/
theorem lemma_2_3_segre_add_proved {M : Type*} [Fintype M] (W : PlaceWeightSystem M)
    {m₁ m₂ : ℕ} (f₁ : M → Fin (m₁ + 1) → ℝ) (f₂ : M → Fin (m₂ + 1) → ℝ)
    (hf₁ : ∀ v j, 0 ≤ f₁ v j) (hf₂ : ∀ v j, 0 ≤ f₂ v j)
    (hpos₁ : ∀ v, 0 < Finset.univ.sup' Finset.univ_nonempty (f₁ v))
    (hpos₂ : ∀ v, 0 < Finset.univ.sup' Finset.univ_nonempty (f₂ v)) :
    (1 / W.deg) * ∑ v : M, W.mult v *
      Real.log (Finset.univ.sup' Finset.univ_nonempty (segreNorm f₁ f₂ v)) =
    weightedHeight W f₁ + weightedHeight W f₂ := by
  unfold weightedHeight segreNorm
  have hterm : ∀ v : M,
      W.mult v * Real.log (Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (m₁ + 1) × Fin (m₂ + 1) => f₁ v p.1 * f₂ v p.2)) =
      W.mult v * Real.log (Finset.univ.sup' Finset.univ_nonempty (f₁ v)) +
      W.mult v * Real.log (Finset.univ.sup' Finset.univ_nonempty (f₂ v)) := by
    intro v
    rw [sup'_segre_mul (f₁ v) (f₂ v) (hf₁ v) (hf₂ v)]
    rw [Real.log_mul (ne_of_gt (hpos₁ v)) (ne_of_gt (hpos₂ v)), mul_add]
  simp_rw [hterm, Finset.sum_add_distrib, mul_add]

/-- **Lemma 2.3, Part 2:** Exact Segre height-presentation cancellation. -/
theorem lemma_2_3_exact_cancellation_proved
    {N : ℕ} (M : ℕ) (hM : 1 ≤ M)
    (hφ₁ hφ₂ hT : ℝ) (hπ : Fin N → ℝ)
    (hL hHN hA : ℝ)
    (hhL : hL = hφ₁ - hφ₂)
    (hhHN : hHN = ∑ i : Fin N, hπ i)
    (hhA : hA = (2 * (M : ℝ) * hφ₁ + hT) - (2 * (M : ℝ) * hφ₂ + hHN)) :
    hL - (1 / (2 * (M : ℝ))) * hA = ((∑ i : Fin N, hπ i) - hT) / (2 * (M : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  subst hhL hhHN hhA
  field_simp
  ring

/-- **Lemma 2.4, Step 1:** Monomials of degree `≤ m - 1` span `F = ℚ(x₁, ..., xₙ)` over `ℚ`
when `[F : ℚ] = m ≥ 1`. -/
theorem lemma_2_4_monomial_span_proved {F : Type*} [Field F] [Algebra ℚ F]
    {n m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank ℚ F = m)
    (x : Fin n → F) (hgen : Algebra.adjoin ℚ (Set.range x) = ⊤) :
    Submodule.span ℚ
      {y : F | ∃ e : Fin n → ℕ, (∑ j : Fin n, e j) ≤ m - 1 ∧ y = ∏ j : Fin n, x j ^ e j} = ⊤ := by
  haveI : Module.Finite ℚ F := Module.finite_of_finrank_pos (by omega)
  let V : ℕ → Submodule ℚ F := fun k =>
    Submodule.span ℚ
      {y : F | ∃ e : Fin n → ℕ, (∑ j : Fin n, e j) ≤ k ∧ y = ∏ j : Fin n, x j ^ e j}
  have hmono : ∀ k, V k ≤ V (k + 1) := by
    intro k
    apply Submodule.span_mono
    rintro y ⟨e, he, rfl⟩
    exact ⟨e, by omega, rfl⟩
  have h1V0 : (1 : F) ∈ V 0 := by
    apply Submodule.subset_span
    refine ⟨0, by simp, ?_⟩
    simp
  have hV0_pos : 1 ≤ Module.finrank ℚ (V 0) := by
    have hne : (V 0 : Submodule ℚ F) ≠ ⊥ := by
      intro hbot
      have : (1 : F) = 0 := by
        have := h1V0
        rw [hbot] at this
        exact this
      exact one_ne_zero this
    exact Nat.pos_of_ne_zero (fun h => hne (Submodule.finrank_eq_zero.mp h))
  have hmul : ∀ k (j : Fin n) (y : F), y ∈ V k → x j * y ∈ V (k + 1) := by
    intro k j y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro z ⟨e, he, rfl⟩
      apply Submodule.subset_span
      refine ⟨Function.update e j (e j + 1), ?_, ?_⟩
      · have hsum : ∑ i : Fin n, Function.update e j (e j + 1) i = (∑ i : Fin n, e i) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ e (Finset.mem_univ j)]
          simp only [Function.update_self]
          have heq : ∑ i ∈ Finset.univ.erase j, Function.update e j (e j + 1) i =
              ∑ i ∈ Finset.univ.erase j, e i := by
            apply Finset.sum_congr rfl
            intro i hi
            exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [heq]; ring
        omega
      · rw [← Finset.mul_prod_erase _ (fun i => x i ^ Function.update e j (e j + 1) i) (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ (fun i => x i ^ e i) (Finset.mem_univ j)]
        simp only [Function.update_self, pow_succ']
        have hpeq : ∏ i ∈ Finset.univ.erase j, x i ^ Function.update e j (e j + 1) i =
            ∏ i ∈ Finset.univ.erase j, x i ^ e i := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hpeq, mul_assoc]
    · simp
    · intro a b _ _ ha hb
      rw [mul_add]
      exact (V (k + 1)).add_mem ha hb
    · intro c a _ ha
      rw [Algebra.mul_smul_comm]
      exact (V (k + 1)).smul_mem c ha
  have hstab : ∀ k, V (k + 1) = V k → V k = ⊤ := by
    intro k hk
    -- Every monomial lies in V k by induction on total degree
    have hall : ∀ d : ℕ, V d ≤ V k := by
      intro d
      induction d with
      | zero =>
        clear hk
        induction k with
        | zero => exact le_rfl
        | succ k' ih => exact le_trans ih (hmono k')
      | succ d ih =>
        rw [Submodule.span_le]
        rintro y ⟨e, he, rfl⟩
        by_cases h0 : ∑ j : Fin n, e j = 0
        · have he0 : ∀ j, e j = 0 := fun j =>
            Nat.eq_zero_of_le_zero (h0 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
          have hy1 : ∏ j : Fin n, x j ^ e j = 1 := by
            simp [he0]
          rw [hy1]
          have h0k : V 0 ≤ V k := by
            clear hk ih h0 he he0 hy1
            induction k with
            | zero => exact le_rfl
            | succ k' ih' => exact le_trans ih' (hmono k')
          exact h0k h1V0
        · obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, 0 < e j := by
            by_contra hnone
            push_neg at hnone
            apply h0
            exact Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hnone j (Finset.mem_univ j)))
          let e' := Function.update e j (e j - 1)
          have he'sum : ∑ i : Fin n, e' i ≤ d := by
            have hsum : (∑ i : Fin n, e' i) + 1 = ∑ i : Fin n, e i := by
              rw [← Finset.add_sum_erase _ e' (Finset.mem_univ j),
                  ← Finset.add_sum_erase _ e (Finset.mem_univ j)]
              simp only [e', Function.update_self]
              have heq : ∑ i ∈ Finset.univ.erase j, Function.update e j (e j - 1) i =
                  ∑ i ∈ Finset.univ.erase j, e i := by
                apply Finset.sum_congr rfl
                intro i hi
                exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
              rw [heq]; omega
            omega
          have hz : (∏ i : Fin n, x i ^ e' i) ∈ V d :=
            Submodule.subset_span ⟨e', he'sum, rfl⟩
          have hxz : x j * (∏ i : Fin n, x i ^ e' i) = ∏ i : Fin n, x i ^ e i := by
            rw [← Finset.mul_prod_erase _ (fun i => x i ^ e' i) (Finset.mem_univ j),
                ← Finset.mul_prod_erase _ (fun i => x i ^ e i) (Finset.mem_univ j)]
            simp only [e', Function.update_self]
            have hpeq : ∏ i ∈ Finset.univ.erase j, x i ^ Function.update e j (e j - 1) i =
                ∏ i ∈ Finset.univ.erase j, x i ^ e i := by
              apply Finset.prod_congr rfl
              intro i hi
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [hpeq, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj]
          rw [← hxz]
          have hmem : x j * (∏ i : Fin n, x i ^ e' i) ∈ V (k + 1) := hmul k j _ (ih hz)
          rwa [hk] at hmem
    -- V k is closed under multiplication by x j and contains 1, so it contains adjoin ℚ (range x) = ⊤
    have hVtop : (Algebra.adjoin ℚ (Set.range x)).toSubmodule ≤ V k := by
      have hsub : ∀ z ∈ Algebra.adjoin ℚ (Set.range x), z ∈ V k := by
        intro z hz
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨j, rfl⟩
          have h1 : x j ∈ V 1 := by
            have := hmul 0 j 1 h1V0
            simpa using this
          exact hall 1 h1
        · intro r
          have h0k : V 0 ≤ V k := hall 0
          have hr : algebraMap ℚ F r = r • (1 : F) := by simp [Algebra.smul_def]
          rw [hr]
          exact (V k).smul_mem r (h0k h1V0)
        · intro a b _ _ ha hb
          exact (V k).add_mem ha hb
        · intro a b _ _ ha hb
          -- Prove a * b ∈ V k using induction on b ∈ V k
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
          · rintro z ⟨e, _, rfl⟩
            -- Induct on ∑ e j to show a * ∏ x_j^{e_j} ∈ V k
            have hprod_mul : ∀ (s : ℕ) (e : Fin n → ℕ), ∑ j, e j = s →
                ∀ w ∈ V k, w * ∏ j : Fin n, x j ^ e j ∈ V k := by
              intro s
              induction s with
              | zero =>
                intro e hs w hw
                have he0 : ∀ j, e j = 0 := fun j =>
                  Nat.eq_zero_of_le_zero (hs ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
                simpa [he0] using hw
              | succ s ihs =>
                intro e hs w hw
                obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, 0 < e j := by
                  by_contra hnone
                  push_neg at hnone
                  have : ∑ j, e j = 0 :=
                    Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hnone j (Finset.mem_univ j)))
                  omega
                let e' := Function.update e j (e j - 1)
                have he's : ∑ i, e' i = s := by
                  have hsum : (∑ i : Fin n, e' i) + 1 = ∑ i : Fin n, e i := by
                    rw [← Finset.add_sum_erase _ e' (Finset.mem_univ j),
                        ← Finset.add_sum_erase _ e (Finset.mem_univ j)]
                    simp only [e', Function.update_self]
                    have heq : ∑ i ∈ Finset.univ.erase j, Function.update e j (e j - 1) i =
                        ∑ i ∈ Finset.univ.erase j, e i := by
                      apply Finset.sum_congr rfl
                      intro i hi
                      exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
                    rw [heq]; omega
                  omega
                have hxw : x j * w ∈ V k := by
                  rw [← hk]; exact hmul k j w hw
                have hprod_eq : w * ∏ i : Fin n, x i ^ e i =
                    (x j * w) * ∏ i : Fin n, x i ^ e' i := by
                  rw [← Finset.mul_prod_erase _ (fun i => x i ^ e' i) (Finset.mem_univ j),
                      ← Finset.mul_prod_erase _ (fun i => x i ^ e i) (Finset.mem_univ j)]
                  simp only [e', Function.update_self]
                  have hpeq : ∏ i ∈ Finset.univ.erase j, x i ^ Function.update e j (e j - 1) i =
                      ∏ i ∈ Finset.univ.erase j, x i ^ e i := by
                    apply Finset.prod_congr rfl
                    intro i hi
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
                  rw [hpeq]
                  have hpow : x j ^ e j = x j * x j ^ (e j - 1) := by
                    rw [← pow_succ', Nat.sub_add_cancel hj]
                  rw [hpow]; ring
                rw [hprod_eq]
                exact ihs e' he's (x j * w) hxw
            exact hprod_mul (∑ j, e j) e rfl a ha
          · simp
          · intro u v _ _ hu hv
            rw [mul_add]; exact (V k).add_mem hu hv
          · intro c u _ hu
            rw [Algebra.mul_smul_comm]; exact (V k).smul_mem c hu
      intro z hz
      exact hsub z hz
    rw [hgen] at hVtop
    exact top_le_iff.mp hVtop
  -- Either some step k < m - 1 stabilizes (so V k = ⊤ ≤ V (m - 1)), or finrank strictly increases
  -- at every step so finrank (V (m - 1)) ≥ 1 + (m - 1) = m = finrank F, forcing V (m - 1) = ⊤.
  by_cases hst : ∃ k < m - 1, V (k + 1) = V k
  · obtain ⟨k, hkm, hk⟩ := hst
    have hVk : V k = ⊤ := hstab k hk
    have hle : V k ≤ V (m - 1) := by
      have hgen_mono : ∀ a b, a ≤ b → V a ≤ V b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact le_trans ih (hmono _)
      exact hgen_mono k (m - 1) (le_of_lt hkm)
    rw [hVk] at hle
    exact top_le_iff.mp hle
  · push_neg at hst
    have hinc : ∀ k ≤ m - 1, k + 1 ≤ Module.finrank ℚ (V k) := by
      intro k
      induction k with
      | zero => intro _; exact hV0_pos
      | succ k ih =>
        intro hk
        have hlt : V k < V (k + 1) := lt_of_le_of_ne (hmono k) (Ne.symm (hst k (by omega)))
        have hfinlt : Module.finrank ℚ (V k) < Module.finrank ℚ (V (k + 1)) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have hge : m ≤ Module.finrank ℚ (V (m - 1)) := by
      have := hinc (m - 1) le_rfl
      omega
    have hle : Module.finrank ℚ (V (m - 1)) ≤ Module.finrank ℚ F := Submodule.finrank_le (V (m - 1))
    change V (m - 1) = ⊤
    exact Submodule.eq_top_of_finrank_eq (by omega)

/-- **Lemma 2.4, Step 2:** Discriminant logarithmic inequality `d(F) ≤ log m + 2(m-1) h ≤ 3 d (1 + h)`. -/
theorem lemma_2_4_discriminant_ineq_proved {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    (discF discLam normA hInf hFin : ℝ)
    (hdiscF : 1 ≤ discF) (hnormA : 0 < normA) (hhInf : 0 ≤ hInf) (hhFin : 0 ≤ hFin)
    (hlogA : Real.log normA = (m : ℝ) * hFin)
    (hlower : normA ^ (-(2 * ((m : ℤ) - 1))) * discF ≤ discLam)
    (hupper : discLam ≤ (m : ℝ) ^ m * Real.exp (2 * ((m : ℝ) - 1) * (m : ℝ) * hInf)) :
    Real.log discF / (m : ℝ) ≤ Real.log (m : ℝ) + 2 * ((m : ℝ) - 1) * (hInf + hFin) ∧
    Real.log discF / (m : ℝ) ≤ 3 * (d : ℝ) * (1 + (hInf + hFin)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiscF_pos : 0 < discF := by linarith
  have hpow_pos : 0 < normA ^ (2 * ((m : ℤ) - 1)) := zpow_pos hnormA _
  have hcomb : discF ≤ normA ^ (2 * ((m : ℤ) - 1)) *
      ((m : ℝ) ^ m * Real.exp (2 * ((m : ℝ) - 1) * (m : ℝ) * hInf)) := by
    have htrans := le_trans hlower hupper
    have hmul := mul_le_mul_of_nonneg_left htrans (le_of_lt hpow_pos)
    have hcancel : normA ^ (2 * ((m : ℤ) - 1)) * (normA ^ (-(2 * ((m : ℤ) - 1))) * discF) = discF := by
      rw [← mul_assoc, ← zpow_add₀ (ne_of_gt hnormA)]
      simp
    rwa [hcancel] at hmul
  have hlog : Real.log discF ≤
      (2 * ((m : ℝ) - 1)) * Real.log normA +
      ((m : ℝ) * Real.log (m : ℝ) + 2 * ((m : ℝ) - 1) * (m : ℝ) * hInf) := by
    have hrhs_pos : 0 < normA ^ (2 * ((m : ℤ) - 1)) *
        ((m : ℝ) ^ m * Real.exp (2 * ((m : ℝ) - 1) * (m : ℝ) * hInf)) :=
      mul_pos hpow_pos (mul_pos (pow_pos hm_pos m) (Real.exp_pos _))
    have h1 := Real.log_le_log hdiscF_pos hcomb
    rw [Real.log_mul (ne_of_gt hpow_pos) (ne_of_gt (mul_pos (pow_pos hm_pos m) (Real.exp_pos _))),
        Real.log_mul (ne_of_gt (pow_pos hm_pos m)) (ne_of_gt (Real.exp_pos _)),
        Real.log_zpow, Real.log_pow, Real.log_exp] at h1
    push_cast at h1
    linarith
  rw [hlogA] at hlog
  have hpart1 : Real.log discF / (m : ℝ) ≤ Real.log (m : ℝ) + 2 * ((m : ℝ) - 1) * (hInf + hFin) := by
    rw [div_le_iff₀ hm_pos]
    linarith
  refine ⟨hpart1, ?_⟩
  have hlog_m : Real.log (m : ℝ) ≤ (m : ℝ) := by
    have := Real.log_le_sub_one_of_pos hm_pos
    linarith
  have hmdR : (m : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hmd
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have h2m : 2 * ((m : ℝ) - 1) * (hInf + hFin) ≤ 3 * (d : ℝ) * (hInf + hFin) := by
    nlinarith
  nlinarith

/-- **Proposition 4.2(1):** Base-boundary charge inequality from the product formula. -/
theorem proposition_4_2_base_charge_ineq_proved
    {MInf MFin : Type*} [Fintype MInf] [Fintype MFin] [DecidableEq MFin]
    (deg : ℝ) (hdeg : 0 < deg)
    (nInf : MInf → ℝ) (hnInf : ∀ v, 0 ≤ nInf v)
    (hSumInf : (∑ v : MInf, nInf v) = deg)
    (logK : MFin → ℝ) (hlogK : ∀ v, 0 ≤ logK v)
    (bad : Finset MFin)
    (normXiInf maxZInf : MInf → ℝ) (normXiFin maxZFin : MFin → ℝ)
    (hposXiInf : ∀ v, 0 < normXiInf v) (hposMaxInf : ∀ v, 0 < maxZInf v)
    (hposXiFin : ∀ v, 0 < normXiFin v) (hposMaxFin : ∀ v, 0 < maxZFin v)
    (δ_α normG C₂ : ℝ) (hδ : 0 ≤ δ_α) (hG : 1 ≤ normG) (hC₂ : δ_α + normG ≤ C₂)
    (hprod : (∑ v : MInf, nInf v * Real.log (normXiInf v)) +
      (∑ v : MFin, Real.log (normXiFin v)) = 0)
    (harch : ∀ v : MInf, normXiInf v ≤ normG * (maxZInf v) ^ δ_α)
    (hfin : ∀ v : MFin, normXiFin v ≤ (maxZFin v) ^ δ_α)
    (hbad : ∀ v ∈ bad,
      logK v ≤ -(Real.log (normXiFin v) - δ_α * Real.log (maxZFin v)))
    (hhb_nonneg : 0 ≤ (1 / deg) * ((∑ v : MInf, nInf v * Real.log (maxZInf v)) +
      (∑ v : MFin, Real.log (maxZFin v)))) :
    let hb : ℝ := (1 / deg) * ((∑ v : MInf, nInf v * Real.log (maxZInf v)) +
      (∑ v : MFin, Real.log (maxZFin v)))
    (1 / deg) * (∑ v ∈ bad, logK v) ≤ C₂ * (1 + hb) := by
  intro hb
  have hfin_log : ∀ v : MFin, 0 ≤ -(Real.log (normXiFin v) - δ_α * Real.log (maxZFin v)) := by
    intro v
    have h1 := Real.log_le_log (hposXiFin v) (hfin v)
    rw [Real.log_rpow (hposMaxFin v)] at h1
    linarith
  have hbad_sum : ∑ v ∈ bad, logK v ≤
      ∑ v : MFin, -(Real.log (normXiFin v) - δ_α * Real.log (maxZFin v)) := by
    calc ∑ v ∈ bad, logK v
        ≤ ∑ v ∈ bad, -(Real.log (normXiFin v) - δ_α * Real.log (maxZFin v)) :=
          Finset.sum_le_sum hbad
      _ ≤ ∑ v : MFin, -(Real.log (normXiFin v) - δ_α * Real.log (maxZFin v)) :=
          Finset.sum_le_univ_sum_of_nonneg hfin_log
  have harch_log : ∀ v : MInf,
      nInf v * Real.log (normXiInf v) ≤
        nInf v * (Real.log normG + δ_α * Real.log (maxZInf v)) := by
    intro v
    have h1 := Real.log_le_log (hposXiInf v) (harch v)
    rw [Real.log_mul (by linarith) (ne_of_gt (Real.rpow_pos_of_pos (hposMaxInf v) _)),
        Real.log_rpow (hposMaxInf v)] at h1
    exact mul_le_mul_of_nonneg_left h1 (hnInf v)
  have hsum_arch : ∑ v : MInf, nInf v * Real.log (normXiInf v) ≤
      deg * Real.log normG + δ_α * ∑ v : MInf, nInf v * Real.log (maxZInf v) := by
    calc ∑ v : MInf, nInf v * Real.log (normXiInf v)
        ≤ ∑ v : MInf, nInf v * (Real.log normG + δ_α * Real.log (maxZInf v)) :=
          Finset.sum_le_sum (fun v _ => harch_log v)
      _ = (∑ v : MInf, nInf v) * Real.log normG +
          δ_α * ∑ v : MInf, nInf v * Real.log (maxZInf v) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_assoc,
            mul_comm _ δ_α, mul_assoc, ← Finset.mul_sum]
      _ = deg * Real.log normG + δ_α * ∑ v : MInf, nInf v * Real.log (maxZInf v) := by
          rw [hSumInf]
  have hsum_fin_eq :
      ∑ v : MFin, -(Real.log (normXiFin v) - δ_α * Real.log (maxZFin v)) =
      -(∑ v : MFin, Real.log (normXiFin v)) + δ_α * ∑ v : MFin, Real.log (maxZFin v) := by
    simp_rw [neg_sub, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    ring
  have hlogG : Real.log normG ≤ normG := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < normG)
    linarith
  have hsum_bound : ∑ v ∈ bad, logK v ≤
      deg * normG + δ_α * ((∑ v : MInf, nInf v * Real.log (maxZInf v)) +
        (∑ v : MFin, Real.log (maxZFin v))) := by
    have h1 : -(∑ v : MFin, Real.log (normXiFin v)) = ∑ v : MInf, nInf v * Real.log (normXiInf v) := by
      linarith
    have h2 : ∑ v ∈ bad, logK v ≤
        deg * Real.log normG + δ_α * ((∑ v : MInf, nInf v * Real.log (maxZInf v)) +
          (∑ v : MFin, Real.log (maxZFin v))) := by
      linarith [hbad_sum, hsum_fin_eq, hsum_arch]
    nlinarith
  have hdiv : (1 / deg) * ∑ v ∈ bad, logK v ≤ normG + δ_α * hb := by
    have hinv : 0 ≤ 1 / deg := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_bound hinv
    have hrhs : (1 / deg) * (deg * normG + δ_α * ((∑ v : MInf, nInf v * Real.log (maxZInf v)) +
        (∑ v : MFin, Real.log (maxZFin v)))) = normG + δ_α * hb := by
      simp only [hb]
      have hdeg0 : deg ≠ 0 := ne_of_gt hdeg
      field_simp
    linarith
  have hfinal : normG + δ_α * hb ≤ C₂ * (1 + hb) := by
    nlinarith
  exact le_trans hdiv hfinal

end ToricUnitEquations.Proofs
