/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ToricUnitEquations.Defs.CoreEngine

/-!
# Deterministic Rank-Based Contact Compression (Lemma 2.5 & Remark 2.7)

Pure Mathlib formalization matching `ToricUnitEquations.Defs.CoreEngine` and
`ToricUnitEquations.Paper.Statements`:
- **Lemma 2.5 (`lemma_2_5_contact_compression`)**: Deterministic rank-based contact compression
  (rare-block pruning + exact index height cut).
- **Remark 2.7 (`remark_2_7_delta_budget`)**: `log (1 - δ) ≥ -2 δ` for `δ ∈ (0, 1/2)` and
  `(1 - δ) ^ (-(r + 1)) ≤ exp ((ε / 2) * (r + 1))` when `δ ≤ ε / 4`.
-/

namespace ToricUnitEquations

open scoped BigOperators
open Finset

namespace CompressionAux

lemma mem_blockSupp_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {b : Ω → ℕ}
    {v : (ω : Ω) → Fin (b ω) → ℚ} {ω : Ω} :
    ω ∈ blockSupp v ↔ v ω ≠ 0 := by
  simp only [blockSupp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff,
    Pi.zero_apply, not_forall]

lemma mem_suppUnion_iff {α Ω : Type*} [Fintype Ω] [DecidableEq Ω] {b : Ω → ℕ}
    {v : α → (ω : Ω) → Fin (b ω) → ℚ} {S : Finset α} {ω : Ω} :
    ω ∈ suppUnion v S ↔ ∃ P ∈ S, v P ω ≠ 0 := by
  simp [suppUnion, mem_blockSupp_iff]

lemma suppUnion_mono {α Ω : Type*} [Fintype Ω] [DecidableEq Ω] {b : Ω → ℕ}
    {v : α → (ω : Ω) → Fin (b ω) → ℚ} {S T : Finset α} (hST : S ⊆ T) :
    suppUnion v S ⊆ suppUnion v T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hST

lemma span_apply_eq_zero_of_forall {α Ω : Type*} {b : Ω → ℕ}
    {v : α → (ω : Ω) → Fin (b ω) → ℚ} {Q : Finset α} {ω : Ω}
    (h0 : ∀ P ∈ Q, v P ω = 0) {x : (ω : Ω) → Fin (b ω) → ℚ}
    (hx : x ∈ Submodule.span ℚ (v '' (Q : Set α))) : x ω = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨P, hP, rfl⟩
    exact h0 P hP
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

/-- **Step 1 of Lemma 2.5 (Rare-block pruning)**. -/
lemma rare_block_pruning {α Ω : Type*} [Fintype Ω] [DecidableEq Ω] {b : Ω → ℕ}
    (v : α → (ω : Ω) → Fin (b ω) → ℚ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∀ (d : ℕ) (Pset : Finset α),
      Pset.Nonempty →
      Module.finrank ℚ (Submodule.span ℚ (v '' (Pset : Set α))) ≤ d →
      ∃ Q : Finset α, Q ⊆ Pset ∧ Q.Nonempty ∧
        (1 - δ) ^ d * (Pset.card : ℝ) ≤ (Q.card : ℝ) ∧
        ∀ ω ∈ suppUnion v Q,
          δ * (Q.card : ℝ) ≤ ((Q.filter (fun P => ω ∈ blockSupp (v P))).card : ℝ) := by
  classical
  intro d
  induction d with
  | zero =>
    intro Pset hP hdim
    refine ⟨Pset, Subset.rfl, hP, by simp, ?_⟩
    intro ω hω
    exfalso
    rcases mem_suppUnion_iff.mp hω with ⟨P, hPmem, hne⟩
    have hfin : Module.Finite ℚ (Submodule.span ℚ (v '' (Pset : Set α))) :=
      Module.Finite.span_of_finite ℚ ((Pset.finite_toSet).image v)
    have hbot : Submodule.span ℚ (v '' (Pset : Set α)) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)
    have hmem : v P ∈ Submodule.span ℚ (v '' (Pset : Set α)) :=
      Submodule.subset_span ⟨P, hPmem, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hne (by simpa using congrFun hmem ω)
  | succ d ih =>
    intro Pset hP hdim
    by_cases hdense : ∀ ω ∈ suppUnion v Pset,
        δ * (Pset.card : ℝ) ≤ ((Pset.filter (fun P => ω ∈ blockSupp (v P))).card : ℝ)
    · refine ⟨Pset, Subset.rfl, hP, ?_, hdense⟩
      have h1 : (1 - δ) ^ (d + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) Pset.card]
    · push Not at hdense
      rcases hdense with ⟨ω, hω, hlt⟩
      let P1 : Finset α := Pset.filter (fun P => ω ∉ blockSupp (v P))
      let Pbad : Finset α := Pset.filter (fun P => ω ∈ blockSupp (v P))
      have hcard_add : P1.card + Pbad.card = Pset.card := by
        simpa [P1, Pbad, add_comm] using
          Finset.card_filter_add_card_filter_not (s := Pset) (p := fun P => ω ∈ blockSupp (v P))
      have hcard_P1_gt : (1 - δ) * (Pset.card : ℝ) < (P1.card : ℝ) := by
        have hcast : (P1.card : ℝ) + (Pbad.card : ℝ) = (Pset.card : ℝ) := by
          exact_mod_cast hcard_add
        linarith
      have hPcard_pos : (0 : ℝ) < (Pset.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
      have hP1_pos : (0 : ℝ) < (P1.card : ℝ) := by nlinarith
      have hP1_ne : P1.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hP1_pos)
      have hP1_sub : P1 ⊆ Pset := Finset.filter_subset _ _
      have hspan_le : Submodule.span ℚ (v '' (P1 : Set α)) ≤
          Submodule.span ℚ (v '' (Pset : Set α)) :=
        Submodule.span_mono (Set.image_mono (by exact_mod_cast hP1_sub))
      rcases mem_suppUnion_iff.mp hω with ⟨Pstar, hPstar_mem, hPstar_ne⟩
      have hPstar_not_in : v Pstar ∉ Submodule.span ℚ (v '' (P1 : Set α)) := by
        intro hmem
        have hzero : v Pstar ω = 0 := span_apply_eq_zero_of_forall (fun P hP1 => by
          have hnot : ω ∉ blockSupp (v P) := (Finset.mem_filter.mp hP1).2
          by_contra hne
          exact hnot (mem_blockSupp_iff.mpr hne)) hmem
        exact hPstar_ne hzero
      have hfin_Pset : Module.Finite ℚ (Submodule.span ℚ (v '' (Pset : Set α))) :=
        Module.Finite.span_of_finite ℚ ((Pset.finite_toSet).image v)
      have hdim_lt : Module.finrank ℚ (Submodule.span ℚ (v '' (P1 : Set α))) <
          Module.finrank ℚ (Submodule.span ℚ (v '' (Pset : Set α))) := by
        let S_all := Submodule.span ℚ (v '' (Pset : Set α))
        let S_1 := Submodule.span ℚ (v '' (P1 : Set α))
        have hne_top : S_1.comap S_all.subtype ≠ ⊤ := by
          intro htop
          have hmem : (⟨v Pstar, Submodule.subset_span ⟨Pstar, hPstar_mem, rfl⟩⟩ : S_all) ∈
              S_1.comap S_all.subtype := by
            rw [htop]
            trivial
          exact hPstar_not_in hmem
        have heq_rank : Module.finrank ℚ (S_1.comap S_all.subtype) = Module.finrank ℚ S_1 :=
          (Submodule.comapSubtypeEquivOfLe hspan_le).finrank_eq
        rw [← heq_rank]
        exact Submodule.finrank_lt hne_top
      have hdim_P1 : Module.finrank ℚ (Submodule.span ℚ (v '' (P1 : Set α))) ≤ d := by
        omega
      rcases ih P1 hP1_ne hdim_P1 with ⟨Q, hQP1, hQne, hQcard, hQdense⟩
      refine ⟨Q, hQP1.trans hP1_sub, hQne, ?_, hQdense⟩
      have hpow_nonneg : 0 ≤ (1 - δ) ^ d := pow_nonneg (by linarith) d
      calc (1 - δ) ^ (d + 1) * (Pset.card : ℝ)
          = (1 - δ) ^ d * ((1 - δ) * (Pset.card : ℝ)) := by ring
        _ ≤ (1 - δ) ^ d * (P1.card : ℝ) :=
            mul_le_mul_of_nonneg_left (le_of_lt hcard_P1_gt) hpow_nonneg
        _ ≤ (Q.card : ℝ) := hQcard

end CompressionAux

/-- **Lemma 2.5 (`lem:compression`):** Deterministic rank-based contact compression. -/
theorem lemma_2_5_contact_compression_proved
    {α Ω : Type*} [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {b : Ω → ℕ} (Pset : Finset α) (hP : Pset.Nonempty)
    (w : Ω → ℝ) (hw : ∀ ω, 0 < w ω)
    (H : α → ℝ) (hH : ∀ P ∈ Pset, 1 ≤ H P)
    (v : α → (ω : Ω) → Fin (b ω) → ℚ)
    (R : ℕ) (hR : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun P : Pset => v P.1))) ≤ R)
    (C_supp : ℝ) (hC : 0 < C_supp)
    (hsupp : ∀ P ∈ Pset, ∑ ω ∈ blockSupp (v P), w ω ≤ C_supp * H P)
    (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    ∃ P' : Finset α, P' ⊆ Pset ∧ P'.Nonempty ∧
      (δ / 2) * (1 - δ) ^ R * (Pset.card : ℝ) ≤ (P'.card : ℝ) ∧
      ∀ Sset : Finset α, Sset ⊆ P' → Sset.Nonempty →
        ∀ P ∈ Sset, ∑ ω ∈ suppUnion v Sset, w ω ≤ (2 * C_supp / δ) * H P := by
  classical
  have hrange_eq : Set.range (fun P : Pset => v P.1) = v '' (Pset : Set α) := by
    ext x
    simp
  rw [hrange_eq] at hR
  -- Step 1: Rare-block pruning
  rcases CompressionAux.rare_block_pruning v δ hδ₀ hδ₁ R Pset hP hR with
    ⟨Q, hQP, hQne, hQcard, hQdense⟩
  -- Step 2: Sort Q by H and perform the exact index height cut
  set m : ℕ := Q.card with hm_def
  have hm_pos : 0 < m := hQne.card_pos
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let e0 : Fin m ≃ Q := (Q.equivFin).symm
  let f : Fin m → ℝ := fun i => H (e0 i).1
  let σ : Equiv.Perm (Fin m) := Tuple.sort f
  let g : Fin m ≃ Q := σ.trans e0
  have hg_mono : Monotone (fun i : Fin m => H (g i).1) := Tuple.monotone_sort f
  let r : ℕ := Nat.floor ((δ / 2) * (m : ℝ))
  have hr_le_real : (r : ℝ) ≤ (δ / 2) * (m : ℝ) := Nat.floor_le (by positivity)
  have hr_lt_real : (r : ℝ) < (m : ℝ) := by
    have : (δ / 2) * (m : ℝ) < (m : ℝ) := by nlinarith
    linarith
  have hr_lt : r < m := Nat.cast_lt.mp hr_lt_real
  let k0 : ℕ := m - 1 - r
  have hk0_lt : k0 < m := by omega
  let idx_le : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.1 ≤ k0)
  let idx_ge : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => k0 ≤ i.1)
  let idx_gt : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => k0 < i.1)
  let Q_le : Finset α := idx_le.image (fun i => (g i).1)
  let P' : Finset α := idx_ge.image (fun i => (g i).1)
  have hinj : Function.Injective (fun i : Fin m => (g i).1) :=
    Subtype.val_injective.comp g.injective
  have hQ_le_sub : Q_le ⊆ Q := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (g i).2
  have hP'_sub_Q : P' ⊆ Q := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (g i).2
  have hP'_sub : P' ⊆ Pset := hP'_sub_Q.trans hQP
  have hk0_mem_ge : (⟨k0, hk0_lt⟩ : Fin m) ∈ idx_ge := by simp [idx_ge]
  have hP'_ne : P'.Nonempty := ⟨(g ⟨k0, hk0_lt⟩).1, Finset.mem_image_of_mem _ hk0_mem_ge⟩
  have hcard_idx_ge : idx_ge.card = r + 1 := by
    have hbij : idx_ge.card = (Finset.Ico k0 m).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        simp only [idx_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩
        exact ⟨⟨a, h2⟩, by simp [idx_ge, h1], rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hcard_idx_gt : idx_gt.card = r := by
    have hbij : idx_gt.card = (Finset.Ico (k0 + 1) m).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        simp only [idx_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.mpr ⟨hi, i.2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro a ha
        rcases Finset.mem_Ico.mp ha with ⟨h1, h2⟩
        exact ⟨⟨a, h2⟩, by simp [idx_gt]; omega, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hP'_card : P'.card = r + 1 := by
    rw [Finset.card_image_of_injective _ hinj, hcard_idx_ge]
  have hP'_card_lb : (δ / 2) * (1 - δ) ^ R * (Pset.card : ℝ) ≤ (P'.card : ℝ) := by
    have hfloor_lt : (δ / 2) * (m : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have hP'_ge_Q : (δ / 2) * (m : ℝ) ≤ (P'.card : ℝ) := by
      rw [hP'_card]; push_cast; exact le_of_lt hfloor_lt
    calc (δ / 2) * (1 - δ) ^ R * (Pset.card : ℝ)
        = (δ / 2) * ((1 - δ) ^ R * (Pset.card : ℝ)) := by ring
      _ ≤ (δ / 2) * (m : ℝ) := mul_le_mul_of_nonneg_left hQcard (by positivity)
      _ ≤ (P'.card : ℝ) := hP'_ge_Q
  have hQ_eq_image : Q = Finset.univ.image (fun i : Fin m => (g i).1) := by
    ext x
    constructor
    · intro hx; exact Finset.mem_image.mpr ⟨g.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩
    · intro hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (g i).2
  have hQ_sdiff_eq : Q \ Q_le = idx_gt.image (fun i : Fin m => (g i).1) := by
    ext x
    simp only [Finset.mem_sdiff, hQ_eq_image, Q_le, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hnot⟩
      refine ⟨i, ?_, rfl⟩
      simp only [idx_gt, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hle; push Not at hle
      exact hnot ⟨i, by simp [idx_le, hle], rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rintro ⟨j, hj, hij⟩
      have hji : j = i := hinj hij
      subst hji
      simp only [idx_gt, idx_le, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      omega
  have hQ_sdiff_card : (Q \ Q_le).card = r := by
    rw [hQ_sdiff_eq, Finset.card_image_of_injective _ hinj, hcard_idx_gt]
  have hfreq_Q_le : ∀ ω ∈ suppUnion v P',
      (δ / 2) * (m : ℝ) ≤ ((Q_le.filter (fun P => ω ∈ blockSupp (v P))).card : ℝ) := by
    intro ω hω
    have hωQ : ω ∈ suppUnion v Q := CompressionAux.suppUnion_mono hP'_sub_Q hω
    have h1 := hQdense ω hωQ
    have hsub : Q.filter (fun P => ω ∈ blockSupp (v P)) ⊆
        Q_le.filter (fun P => ω ∈ blockSupp (v P)) ∪ (Q \ Q_le) := by
      intro P hPmem
      rcases Finset.mem_filter.mp hPmem with ⟨hPQ, hPω⟩
      by_cases hPle : P ∈ Q_le
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hPle, hPω⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hPQ, hPle⟩)
    have hcard_le : (Q.filter (fun P => ω ∈ blockSupp (v P))).card ≤
        (Q_le.filter (fun P => ω ∈ blockSupp (v P))).card + (Q \ Q_le).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard_le_real : ((Q.filter (fun P => ω ∈ blockSupp (v P))).card : ℝ) ≤
        ((Q_le.filter (fun P => ω ∈ blockSupp (v P))).card : ℝ) + (r : ℝ) := by
      rw [← hQ_sdiff_card]; exact_mod_cast hcard_le
    linarith
  let Pk : α := (g ⟨k0, hk0_lt⟩).1
  have hPk_H_ge1 : 1 ≤ H Pk := hH Pk (hP'_sub (Finset.mem_image_of_mem _ hk0_mem_ge))
  have hH_le_Pk : ∀ P ∈ Q_le, H P ≤ H Pk := by
    intro P hPmem
    rcases Finset.mem_image.mp hPmem with ⟨i, hi, rfl⟩
    simp only [idx_le, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hg_mono (show i ≤ ⟨k0, hk0_lt⟩ from hi)
  have hPk_le_P' : ∀ P ∈ P', H Pk ≤ H P := by
    intro P hPmem
    rcases Finset.mem_image.mp hPmem with ⟨i, hi, rfl⟩
    simp only [idx_ge, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hg_mono (show ⟨k0, hk0_lt⟩ ≤ i from hi)
  have hdouble : ((δ / 2) * (m : ℝ)) * ∑ ω ∈ suppUnion v P', w ω ≤
      (m : ℝ) * C_supp * H Pk := by
    calc ((δ / 2) * (m : ℝ)) * ∑ ω ∈ suppUnion v P', w ω
        = ∑ ω ∈ suppUnion v P', ((δ / 2) * (m : ℝ)) * w ω := by rw [Finset.mul_sum]
      _ ≤ ∑ ω ∈ suppUnion v P',
            ((Q_le.filter (fun P => ω ∈ blockSupp (v P))).card : ℝ) * w ω :=
            Finset.sum_le_sum (fun ω hω =>
              mul_le_mul_of_nonneg_right (hfreq_Q_le ω hω) (le_of_lt (hw ω)))
      _ = ∑ ω ∈ suppUnion v P', ∑ P ∈ Q_le, (if ω ∈ blockSupp (v P) then w ω else 0) :=
            Finset.sum_congr rfl (fun ω _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul])
      _ = ∑ P ∈ Q_le, ∑ ω ∈ suppUnion v P', (if ω ∈ blockSupp (v P) then w ω else 0) :=
            Finset.sum_comm
      _ ≤ ∑ P ∈ Q_le, ∑ ω ∈ blockSupp (v P), w ω := by
            refine Finset.sum_le_sum (fun P _ => ?_)
            rw [← Finset.sum_filter]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun ω hω => (Finset.mem_filter.mp hω).2) (fun ω _ _ => le_of_lt (hw ω))
      _ ≤ ∑ P ∈ Q_le, C_supp * H P :=
            Finset.sum_le_sum (fun P hPmem => hsupp P (hQP (hQ_le_sub hPmem)))
      _ ≤ ∑ P ∈ Q_le, C_supp * H Pk :=
            Finset.sum_le_sum (fun P hPmem =>
              mul_le_mul_of_nonneg_left (hH_le_Pk P hPmem) (le_of_lt hC))
      _ = (Q_le.card : ℝ) * (C_supp * H Pk) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (C_supp * H Pk) := by
            have hQle_le_m : (Q_le.card : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast Finset.card_le_card hQ_le_sub
            exact mul_le_mul_of_nonneg_right hQle_le_m (by nlinarith)
      _ = (m : ℝ) * C_supp * H Pk := by ring
  have hsum_P' : ∑ ω ∈ suppUnion v P', w ω ≤ (2 * C_supp / δ) * H Pk := by
    have hdenom_pos : 0 < (δ / 2) * (m : ℝ) := by positivity
    have hmul : ((δ / 2) * (m : ℝ)) * ∑ ω ∈ suppUnion v P', w ω ≤
        ((δ / 2) * (m : ℝ)) * ((2 * C_supp / δ) * H Pk) := by
      calc ((δ / 2) * (m : ℝ)) * ∑ ω ∈ suppUnion v P', w ω
          ≤ (m : ℝ) * C_supp * H Pk := hdouble
        _ = ((δ / 2) * (m : ℝ)) * ((2 * C_supp / δ) * H Pk) := by
            field_simp [ne_of_gt hδ₀]
    exact le_of_mul_le_mul_left hmul hdenom_pos
  refine ⟨P', hP'_sub, hP'_ne, hP'_card_lb, ?_⟩
  intro Sset hSP' _ P hPS
  have hsum_mono : ∑ ω ∈ suppUnion v Sset, w ω ≤ ∑ ω ∈ suppUnion v P', w ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (CompressionAux.suppUnion_mono hSP')
      (fun ω _ _ => le_of_lt (hw ω))
  calc ∑ ω ∈ suppUnion v Sset, w ω
      ≤ ∑ ω ∈ suppUnion v P', w ω := hsum_mono
    _ ≤ (2 * C_supp / δ) * H Pk := hsum_P'
    _ ≤ (2 * C_supp / δ) * H P :=
        mul_le_mul_of_nonneg_left (hPk_le_P' P (hSP' hPS)) (by positivity)

/-- **Remark 2.7 (`rem:delta`):** `log (1 - δ) ≥ -2 δ` for `δ ∈ (0, 1/2)` and
`(1 - δ)^{-(r + 1)} ≤ exp((ε / 2) * (r + 1))` when `δ ≤ ε / 4`. -/
theorem remark_2_7_delta_budget_proved (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    -2 * δ ≤ Real.log (1 - δ) ∧
    ∀ (ε : ℝ) (r : ℕ), 0 < ε → δ ≤ ε / 4 →
      ((1 - δ) ^ (r + 1))⁻¹ ≤ Real.exp ((ε / 2) * ((r : ℝ) + 1)) := by
  have h1 : 0 < 1 - δ := by linarith
  have hlog : -2 * δ ≤ Real.log (1 - δ) := by
    have h2 : Real.log (1 - δ)⁻¹ ≤ (1 - δ)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    rw [Real.log_inv] at h2
    have h3 : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
      have hinv : (1 - δ)⁻¹ < 2 := by
        rw [inv_lt_comm₀ h1 (by norm_num)]
        linarith
      have heq : (1 - δ)⁻¹ - 1 = δ * (1 - δ)⁻¹ := by
        field_simp [ne_of_gt h1]
        ring
      rw [heq]
      nlinarith
    linarith
  refine ⟨hlog, ?_⟩
  intro ε r _hε hδ_eps
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hpow_ge : Real.exp (-(ε / 2) * ((r : ℝ) + 1)) ≤ (1 - δ) ^ (r + 1) := by
    have heq : (1 - δ) ^ (r + 1) = Real.exp (((r + 1 : ℕ) : ℝ) * Real.log (1 - δ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos h1 _)]
    rw [heq]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  rw [inv_le_comm₀ (pow_pos h1 _) (Real.exp_pos _), ← Real.exp_neg]
  convert hpow_ge using 2
  ring

/-- **Proposition 2.6 (`prop:global-prep`):** Global solution-set preparation combining
subfield pigeonholing, Hadamard discriminant bound, and Lemma 2.5 (`lem:compression`). -/
theorem proposition_2_6_global_prep_proved {n : ℕ} (hn : 2 ≤ n) (ant : GlobalPrepANTInput n)
    {d : ℕ} (hd : 1 ≤ d) {δ : ℚ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    {K : Type} [Field K] [NumberField K] (hKd : Module.finrank ℚ K ≤ d)
    (Γ : Subgroup (Fin n → Kˣ)) (hΓ : FiniteMultRank Γ)
    (a : Fin n → Kˣ) (T₀ : Finset (Fin n → Kˣ))
    (hT₀_ne : T₀.Nonempty) (hT₀_sub : ∀ y ∈ T₀, y ∈ cosetSolSet Γ a) :
    ∃ (F : Subfield K) (P' : Finset (Fin n → Kˣ)),
      P' ⊆ T₀ ∧ P'.Nonempty ∧
      (∀ y ∈ P', ant.coordField y = F) ∧
      ((δ : ℝ) / (2 * (d : ℝ) ^ d)) * (1 - (δ : ℝ)) ^ (multRank Γ + 1) * (T₀.card : ℝ) ≤
        (P'.card : ℝ) ∧
      ∀ Ssub : Finset (Fin n → Kˣ), Ssub ⊆ P' → Ssub.Nonempty →
        ∀ y ∈ Ssub, ant.rootDisc F + ant.suppWeight F Ssub ≤
          ((3 * (d : ℚ) + 4 * (n : ℚ) / δ : ℚ) : ℝ) * ant.H y := by
  classical
  -- Step 1: Subfield pigeonholing (≤ d^d subfields)
  rcases ant.subfield_pigeonhole d hd hKd T₀ hT₀_ne with
    ⟨F, P, hPT₀, hPne, hPfield, hPcard⟩
  have hP_coset : ∀ y ∈ P, y ∈ unitCoset Γ a ∧ ant.coordField y = F := fun y hy =>
    ⟨(hT₀_sub y (hPT₀ hy)).1, hPfield y hy⟩
  -- Step 2: Valuation block map of rank ≤ r + 1 and support weight ≤ 2n H(y)
  rcases ant.valuation_block_data Γ hΓ a F P hPne hP_coset with
    ⟨Ω, hFinΩ, hDecΩ, w, v, hw, hR, hsupp, hweight⟩
  have hδ₀_real : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ₀
  have hδ₁_real : (δ : ℝ) < 1 / 2 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hδ₁
    simpa using this
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- Step 3: Apply Lemma 2.5 (contact compression) with R = multRank Γ + 1 and C_supp = 2n
  rcases lemma_2_5_contact_compression_proved (b := fun _ : Ω => n) P hPne w hw
      ant.H (fun y _ => ant.H_ge_one y) v (multRank Γ + 1) hR (2 * (n : ℝ)) h2n_pos hsupp
      (δ : ℝ) hδ₀_real hδ₁_real with
    ⟨P', hP'P, hP'ne, hP'card, hP'comp⟩
  refine ⟨F, P', hP'P.trans hPT₀, hP'ne, fun y hy => hPfield y (hP'P hy), ?_, ?_⟩
  · -- Cardinality bound combining d^{-d} and (δ/2)(1 - δ)^{r + 1}
    have hdd_pos : (0 : ℝ) < (d : ℝ) ^ d := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      positivity
    have hP_ge : (T₀.card : ℝ) / (d : ℝ) ^ d ≤ (P.card : ℝ) := by
      rw [div_le_iff₀ hdd_pos]
      linarith
    have hfac_nn : 0 ≤ ((δ : ℝ) / 2) * (1 - (δ : ℝ)) ^ (multRank Γ + 1) := by
      have : 0 ≤ 1 - (δ : ℝ) := by linarith
      positivity
    calc ((δ : ℝ) / (2 * (d : ℝ) ^ d)) * (1 - (δ : ℝ)) ^ (multRank Γ + 1) * (T₀.card : ℝ)
        = (((δ : ℝ) / 2) * (1 - (δ : ℝ)) ^ (multRank Γ + 1)) * ((T₀.card : ℝ) / (d : ℝ) ^ d) := by
            field_simp [ne_of_gt hdd_pos]
      _ ≤ (((δ : ℝ) / 2) * (1 - (δ : ℝ)) ^ (multRank Γ + 1)) * (P.card : ℝ) :=
            mul_le_mul_of_nonneg_left hP_ge hfac_nn
      _ = ((δ : ℝ) / 2) * (1 - (δ : ℝ)) ^ (multRank Γ + 1) * (P.card : ℝ) := by ring
      _ ≤ (P'.card : ℝ) := hP'card
  · -- Combined discriminant + support-weight bound: C₀ = 3d + 4n / δ
    intro Ssub hSsubP' hSsub_ne y hy
    have hw_le : ant.suppWeight F Ssub ≤ ∑ ω ∈ suppUnion v Ssub, w ω :=
      hweight Ssub (hSsubP'.trans hP'P)
    have hcomp_y : ∑ ω ∈ suppUnion v Ssub, w ω ≤ (2 * (2 * (n : ℝ)) / (δ : ℝ)) * ant.H y :=
      hP'comp Ssub hSsubP' hSsub_ne y hy
    have hdisc_y : ant.rootDisc F ≤ 3 * (d : ℝ) * ant.H y :=
      ant.disc_le_three_d_H d hd hKd F y (hPfield y (hP'P (hSsubP' hy)))
    have hcast : (((3 * (d : ℚ) + 4 * (n : ℚ) / δ : ℚ) : ℝ)) =
        3 * (d : ℝ) + 4 * (n : ℝ) / (δ : ℝ) := by
      push_cast; rfl
    rw [hcast]
    have hcoef : 2 * (2 * (n : ℝ)) / (δ : ℝ) = 4 * (n : ℝ) / (δ : ℝ) := by ring
    rw [hcoef] at hcomp_y
    linarith

end ToricUnitEquations
