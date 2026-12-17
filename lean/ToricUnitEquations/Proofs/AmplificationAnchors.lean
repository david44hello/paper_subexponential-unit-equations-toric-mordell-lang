import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import ToricUnitEquations.Defs.CoreEngine

/-!
# Proofs of Proposition 4.3 (Arithmetic Amplification Core) and
Proposition 4.4(2) / Corollary 4.5 (Height-Ordered Greedy Anchor Cuts)
-/

noncomputable section

namespace ToricUnitEquations.Proofs

open ToricUnitEquations Finset

/-- **Proposition 4.3, Arithmetic Amplification Core:** -/
theorem proposition_4_3_amplification_core_proved
    {n : ℕ} (hn : 1 ≤ n) (C₀ C₁ : ℚ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (C₂ C : ℕ) (hC₂ : 1 ≤ C₂) (hC : 1 ≤ C)
    (H_min : ℝ)
    (hH_thr : 2 * ((2 * n ^ 2 : ℕ) : ℝ) * (C : ℝ) +
      ((Int.toNat ⌊(2 * ((2 * n ^ 2 : ℕ) : ℚ) * (C₀ + (C₂ : ℚ) * C₁) + C₁ : ℚ)⌋ + 2 : ℕ) : ℝ) - 1 <
      H_min) :
    let M : ℕ := 2 * n ^ 2
    let N : ℕ := Int.toNat ⌊(2 * (M : ℚ) * (C₀ + (C₂ : ℚ) * C₁) + C₁ : ℚ)⌋ + 2
    ¬ ((1 / (2 * (M : ℝ))) * ((N : ℝ) * (H_min - 1) - ((C₁ : ℝ) * H_min - 1)) ≤
        ((C₀ : ℝ) + (C₂ : ℝ) * (C₁ : ℝ)) * H_min + (C : ℝ)) := by
  intro M N hineq
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    simp only [M]
    positivity
  have hM2_pos : (0 : ℝ) < 2 * (M : ℝ) := by linarith
  let Xq : ℚ := 2 * (M : ℚ) * (C₀ + (C₂ : ℚ) * C₁) + C₁
  have hXq_pos : 0 < Xq := by
    simp only [Xq, M]
    positivity
  have hfl_nonneg : 0 ≤ ⌊Xq⌋ := Int.floor_nonneg.mpr (le_of_lt hXq_pos)
  have hfl_lt : Xq < (⌊Xq⌋ : ℚ) + 1 := Int.lt_floor_add_one Xq
  have hN_gt_q : Xq + 1 < (N : ℚ) := by
    have hto : ((Int.toNat ⌊Xq⌋ : ℕ) : ℚ) = (⌊Xq⌋ : ℚ) := by
      have : ((Int.toNat ⌊Xq⌋ : ℕ) : ℤ) = ⌊Xq⌋ := Int.toNat_of_nonneg hfl_nonneg
      exact_mod_cast this
    have hNq : (N : ℚ) = (⌊Xq⌋ : ℚ) + 2 := by
      simp only [N]
      push_cast
      rw [show (Int.toNat ⌊2 * (M : ℚ) * (C₀ + (C₂ : ℚ) * C₁) + C₁⌋ : ℚ) = (⌊Xq⌋ : ℚ) from hto]
    linarith
  have hN_gt : 2 * (M : ℝ) * ((C₀ : ℝ) + (C₂ : ℝ) * (C₁ : ℝ)) + (C₁ : ℝ) + 1 < (N : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hN_gt_q
    simpa [Xq] using h
  have hmul : (N : ℝ) * (H_min - 1) - ((C₁ : ℝ) * H_min - 1) ≤
      2 * (M : ℝ) * (((C₀ : ℝ) + (C₂ : ℝ) * (C₁ : ℝ)) * H_min + (C : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hineq (le_of_lt hM2_pos)
    have h2M0 : (2 * (M : ℝ)) ≠ 0 := ne_of_gt hM2_pos
    field_simp [h2M0] at h1
    linarith
  have hH_pos : 0 < H_min := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
      have : 2 ≤ N := by simp [N]
      exact_mod_cast this
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC
    nlinarith
  have hlead_gt : 1 < (N : ℝ) - (C₁ : ℝ) - 2 * (M : ℝ) * ((C₀ : ℝ) + (C₂ : ℝ) * (C₁ : ℝ)) := by
    linarith
  have hrearr :
      ((N : ℝ) - (C₁ : ℝ) - 2 * (M : ℝ) * ((C₀ : ℝ) + (C₂ : ℝ) * (C₁ : ℝ))) * H_min ≤
      2 * (M : ℝ) * (C : ℝ) + (N : ℝ) - 1 := by
    linarith
  nlinarith

/-- **Proposition 4.4(2) & Corollary 4.5 (Height-Ordered Greedy Anchor Cuts):** -/
theorem proposition_4_4_greedy_anchor_cuts_proved
    {α : Type*} [DecidableEq α] {N : ℕ} (hN : 1 ≤ N)
    (S_hi : Finset α) (H : α → ℝ) (hH : ∀ u ∈ S_hi, 1 ≤ H u)
    (b_h C₁ : ℝ) (hbase : ∀ u ∈ S_hi, 1 + b_h ≤ C₁ * H u)
    (Z_b : Set (Fin N → α)) (hZ_prop : Z_b ≠ Set.univ)
    (hgrid : ∀ f : Fin N → α, (∀ i, f i ∈ S_hi) → f ∈ Z_b) :
    ∃ (t_max : ℕ) (ht : t_max < N) (a : Fin t_max → α)
      (R : Fin (t_max + 1) → Finset α),
      (∀ i, a i ∈ S_hi) ∧
      (∀ t, R t ⊆ S_hi) ∧
      (S_hi.card ≤ t_max + ∑ t : Fin (t_max + 1), (R t).card) ∧
      (∀ t : Fin (t_max + 1),
        let a_pref : Fin t.1 → α := fun ℓ => a ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp t.2)⟩
        IsProperPrefix Z_b t.1 a_pref ∧
        (∀ u ∈ R t, u ∈ prefixSlice Z_b t.1 (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp t.2) ht) a_pref) ∧
        (∀ u ∈ R t,
          1 + (b_h + ∑ ℓ : Fin t.1, (H (a_pref ℓ) - 1)) ≤ (C₁ + (N : ℝ) - 1) * H u)) := by
  -- Step 1: Sort S_hi into a list L in non-decreasing H order.
  have hsorted_exists : ∃ L : List α,
      (∀ x, x ∈ L ↔ x ∈ S_hi) ∧ L.Pairwise (fun x y => H x ≤ H y) := by
    suffices hgen : ∀ (k : ℕ) (T : Finset α), T.card = k →
        ∃ L : List α, (∀ x, x ∈ L ↔ x ∈ T) ∧ L.Pairwise (fun x y => H x ≤ H y) from
      hgen S_hi.card S_hi rfl
    intro k
    induction k with
    | zero =>
      intro T hT
      rw [Finset.card_eq_zero] at hT
      subst hT
      exact ⟨[], by simp, List.Pairwise.nil⟩
    | succ k ih =>
      intro T hT
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT, hmmin⟩ := Finset.exists_min_image T H hTne
      have hcard' : (T.erase m).card = k := by
        rw [Finset.card_erase_of_mem hmT]; omega
      obtain ⟨L', hmem', hpw'⟩ := ih (T.erase m) hcard'
      refine ⟨m :: L', ?_, ?_⟩
      · intro x
        simp only [List.mem_cons, hmem', Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨_, hx⟩)
          · exact hmT
          · exact hx
        · intro hx
          by_cases hxm : x = m
          · left; exact hxm
          · right; exact ⟨hxm, hx⟩
      · rw [List.pairwise_cons]
        exact ⟨fun y hy => hmmin y (Finset.mem_of_mem_erase ((hmem' y).mp hy)), hpw'⟩
  obtain ⟨L, hL_mem, hL_pw⟩ := hsorted_exists
  -- Step 2: Initial proper prefix at t = 0 from Z_b ≠ Set.univ.
  have hprop0 : IsProperPrefix Z_b 0 Fin.elim0 := by
    have hex : ∃ f : Fin N → α, f ∉ Z_b := by
      by_contra hall
      push_neg at hall
      apply hZ_prop
      ext f
      simp [hall f]
    obtain ⟨f, hf⟩ := hex
    exact ⟨f, fun i => Fin.elim0 i, hf⟩
  -- Step 3: Greedy sweep over L, tracking coverage of both previously covered elements and L_rem.
  have hsweep : ∀ (L_rem : List α),
      (∀ x ∈ L_rem, x ∈ S_hi) →
      L_rem.Pairwise (fun x y => H x ≤ H y) →
      ∀ (t₀ : ℕ) (ht₀ : t₀ < N) (a₀ : Fin t₀ → α) (R₀ : Fin (t₀ + 1) → Finset α),
        (∀ i, a₀ i ∈ S_hi) →
        (∀ i, ∀ u ∈ L_rem, H (a₀ i) ≤ H u) →
        (∀ t, R₀ t ⊆ S_hi) →
        (∀ t : Fin (t₀ + 1),
          let a_pref : Fin t.1 → α := fun ℓ => a₀ ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp t.2)⟩
          IsProperPrefix Z_b t.1 a_pref ∧
          (∀ u ∈ R₀ t, u ∈ prefixSlice Z_b t.1 (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp t.2) ht₀) a_pref) ∧
          (∀ u ∈ R₀ t, ∀ ℓ : Fin t.1, H (a_pref ℓ) ≤ H u)) →
      ∃ (t_max : ℕ) (ht : t_max < N) (a : Fin t_max → α) (R : Fin (t_max + 1) → Finset α),
        (∀ i, a i ∈ S_hi) ∧
        (∀ t, R t ⊆ S_hi) ∧
        (∀ i : Fin t₀, ∃ j : Fin t_max, a j = a₀ i) ∧
        (∀ t : Fin (t₀ + 1), ∀ x ∈ R₀ t, ∃ t' : Fin (t_max + 1), x ∈ R t') ∧
        (∀ x ∈ L_rem, (∃ i, a i = x) ∨ (∃ t, x ∈ R t)) ∧
        (∀ t : Fin (t_max + 1),
          let a_pref : Fin t.1 → α := fun ℓ => a ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp t.2)⟩
          IsProperPrefix Z_b t.1 a_pref ∧
          (∀ u ∈ R t, u ∈ prefixSlice Z_b t.1 (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp t.2) ht) a_pref) ∧
          (∀ u ∈ R t, ∀ ℓ : Fin t.1, H (a_pref ℓ) ≤ H u)) := by
    intro L_rem
    induction L_rem with
    | nil =>
      intro _ _ t₀ ht₀ a₀ R₀ ha₀ _ hR₀ hinv
      exact ⟨t₀, ht₀, a₀, R₀, ha₀, hR₀, fun i => ⟨i, rfl⟩, fun t x hx => ⟨t, hx⟩, by simp, hinv⟩
    | cons u rest ih =>
      intro hmem hpw t₀ ht₀ a₀ R₀ ha₀ hle_rem hR₀ hinv
      have huS : u ∈ S_hi := hmem u (by simp)
      have hrestS : ∀ x ∈ rest, x ∈ S_hi := fun x hx => hmem x (by simp [hx])
      rw [List.pairwise_cons] at hpw
      obtain ⟨hu_le_rest, hpw_rest⟩ := hpw
      by_cases hsl : u ∈ prefixSlice Z_b t₀ ht₀ a₀
      · -- Case 1: u falls in prefixSlice at t₀ -> insert u into R₀ (Fin.last t₀)
        let R₁ : Fin (t₀ + 1) → Finset α :=
          fun t => if t = Fin.last t₀ then insert u (R₀ t) else R₀ t
        have hR₁_sub : ∀ t, R₁ t ⊆ S_hi := by
          intro t
          simp only [R₁]
          split_ifs
          · exact Finset.insert_subset huS (hR₀ t)
          · exact hR₀ t
        have hinv₁ : ∀ t : Fin (t₀ + 1),
            let a_pref : Fin t.1 → α := fun ℓ => a₀ ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp t.2)⟩
            IsProperPrefix Z_b t.1 a_pref ∧
            (∀ y ∈ R₁ t, y ∈ prefixSlice Z_b t.1 (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp t.2) ht₀) a_pref) ∧
            (∀ y ∈ R₁ t, ∀ ℓ : Fin t.1, H (a_pref ℓ) ≤ H y) := by
          intro t
          obtain ⟨hpr, hsl_old, hle_old⟩ := hinv t
          refine ⟨hpr, ?_, ?_⟩
          · intro y hy
            simp only [R₁] at hy
            split_ifs at hy with htl
            · rw [Finset.mem_insert] at hy
              rcases hy with rfl | hy'
              · subst htl
                exact hsl
              · exact hsl_old y hy'
            · exact hsl_old y hy
          · intro y hy ℓ
            simp only [R₁] at hy
            split_ifs at hy with htl
            · rw [Finset.mem_insert] at hy
              rcases hy with rfl | hy'
              · exact hle_rem ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp t.2)⟩ y (by simp)
              · exact hle_old y hy' ℓ
            · exact hle_old y hy ℓ
        obtain ⟨t_max, ht, a, R, ha, hR, ha_cov, hR_cov, hrest_cov, hinv_f⟩ :=
          ih hrestS hpw_rest t₀ ht₀ a₀ R₁ ha₀ (fun i y hy => hle_rem i y (by simp [hy])) hR₁_sub hinv₁
        refine ⟨t_max, ht, a, R, ha, hR, ha_cov, ?_, ?_, hinv_f⟩
        · intro t x hx
          have hx1 : x ∈ R₁ t := by
            simp only [R₁]
            split_ifs
            · exact Finset.mem_insert_of_mem hx
            · exact hx
          exact hR_cov t x hx1
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx_rest
          · right
            have hu1 : x ∈ R₁ (Fin.last t₀) := by simp [R₁]
            exact hR_cov (Fin.last t₀) x hu1
          · exact hrest_cov x hx_rest
      · -- Case 2: u ∉ prefixSlice Z_b t₀ ht₀ a₀ -> promote u to anchor a₁ (Fin.last t₀)
        -- First show t₀ + 1 < N (if t₀ + 1 = N then a₀ extended by u is an N-tuple in S_hi^N ⊆ Z_b, contradiction!)
        simp only [prefixSlice, Set.mem_setOf_eq] at hsl
        push_neg at hsl
        obtain ⟨f_wit, hf_pref, hf_t0, hf_notZ⟩ := hsl
        have ht₁ : t₀ + 1 < N := by
          by_contra hge
          have hEq : t₀ + 1 = N := by omega
          have hall_in : ∀ i : Fin N, f_wit i ∈ S_hi := by
            intro i
            by_cases hi : i.1 < t₀
            · have := hf_pref ⟨i.1, hi⟩ i.2
              simp only at this
              rw [this]
              exact ha₀ ⟨i.1, hi⟩
            · have hi2 : i.1 < N := i.2
              have hieq : i = ⟨t₀, ht₀⟩ := Fin.ext (by show i.1 = t₀; omega)
              rw [hieq, hf_t0]
              exact huS
          exact hf_notZ (hgrid f_wit hall_in)
        let a₁ : Fin (t₀ + 1) → α := Fin.snoc a₀ u
        let R₁ : Fin (t₀ + 2) → Finset α := Fin.snoc R₀ ∅
        have ha₁ : ∀ i : Fin (t₀ + 1), a₁ i ∈ S_hi := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simp [a₁, huS]
          · intro j; simp [a₁, ha₀ j]
        have hle_rem₁ : ∀ i : Fin (t₀ + 1), ∀ y ∈ rest, H (a₁ i) ≤ H y := by
          intro i y hy
          refine Fin.lastCases ?_ ?_ i
          · simpa [a₁] using hu_le_rest y hy
          · intro j; simpa [a₁] using hle_rem j y (by simp [hy])
        have hR₁_sub : ∀ t : Fin (t₀ + 2), R₁ t ⊆ S_hi := by
          intro t
          refine Fin.lastCases ?_ ?_ t
          · simp [R₁]
          · intro j; simpa [R₁] using hR₀ j
        have hprop_next : IsProperPrefix Z_b (t₀ + 1) a₁ := by
          refine ⟨f_wit, ?_, hf_notZ⟩
          intro i
          refine Fin.lastCases ?_ ?_ i
          · intro hi
            simp only [a₁, Fin.snoc_last, Fin.val_last]
            exact hf_t0
          · intro j hi
            simp only [a₁, Fin.snoc_castSucc, Fin.val_castSucc]
            exact hf_pref j hi
        have hinv₁ : ∀ t : Fin (t₀ + 2),
            let a_pref : Fin t.1 → α := fun ℓ => a₁ ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp t.2)⟩
            IsProperPrefix Z_b t.1 a_pref ∧
            (∀ y ∈ R₁ t, y ∈ prefixSlice Z_b t.1 (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp t.2) ht₁) a_pref) ∧
            (∀ y ∈ R₁ t, ∀ ℓ : Fin t.1, H (a_pref ℓ) ≤ H y) := by
          intro t
          refine Fin.lastCases ?_ ?_ t
          · refine ⟨?_, ?_, ?_⟩
            · obtain ⟨f, hf, hfZ⟩ := hprop_next
              exact ⟨f, fun ℓ hℓ => hf ⟨ℓ.1, ℓ.2⟩ hℓ, hfZ⟩
            · intro y hy; simp [R₁] at hy
            · intro y hy; simp [R₁] at hy
          · intro j
            have hpref_val : ∀ (ℓ : Fin j.1),
                a₁ ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp j.castSucc.2)⟩ =
                a₀ ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp j.2)⟩ := by
              intro ℓ
              have hlt : ℓ.1 < t₀ := Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp j.2)
              simp [a₁, Fin.snoc, hlt]
            obtain ⟨hpr, hsl_old, hle_old⟩ := hinv j
            refine ⟨?_, ?_, ?_⟩
            · obtain ⟨f, hf, hfZ⟩ := hpr
              refine ⟨f, ?_, hfZ⟩
              intro ℓ hℓ
              dsimp only
              rw [hpref_val ℓ]
              exact hf ℓ hℓ
            · intro y hy
              simp only [R₁, Fin.snoc_castSucc] at hy
              intro f hf1 hf2
              refine hsl_old y hy f ?_ hf2
              intro ℓ hℓ
              have h1 := hf1 ℓ hℓ
              dsimp only at h1 ⊢
              rw [hpref_val ℓ] at h1
              exact h1
            · intro y hy ℓ
              simp only [R₁, Fin.snoc_castSucc] at hy
              dsimp only
              rw [hpref_val ℓ]
              exact hle_old y hy ℓ
        obtain ⟨t_max, ht, a, R, ha, hR, ha_cov, hR_cov, hrest_cov, hinv_f⟩ :=
          ih hrestS hpw_rest (t₀ + 1) ht₁ a₁ R₁ ha₁ hle_rem₁ hR₁_sub hinv₁
        refine ⟨t_max, ht, a, R, ha, hR, ?_, ?_, ?_, hinv_f⟩
        · intro i
          obtain ⟨j, hj⟩ := ha_cov i.castSucc
          exact ⟨j, by simpa [a₁] using hj⟩
        · intro t x hx
          exact hR_cov t.castSucc x (by simpa [R₁] using hx)
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx_rest
          · left
            obtain ⟨j, hj⟩ := ha_cov (Fin.last t₀)
            exact ⟨j, by simpa [a₁] using hj⟩
          · exact hrest_cov x hx_rest
  -- Apply hsweep to L starting from t₀ = 0, a₀ = Fin.elim0, R₀ = fun _ => ∅
  obtain ⟨t_max, ht, a, R, ha, hR, _, _, hL_cov, hinv⟩ :=
    hsweep L (fun x hx => (hL_mem x).mp hx) hL_pw 0 (by omega) Fin.elim0 (fun _ => ∅)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun _ => Finset.empty_subset _)
      (fun t => by
        have ht0 : t.1 = 0 := by omega
        refine ⟨?_, by simp, by simp⟩
        obtain ⟨f, _, hfZ⟩ := hprop0
        exact ⟨f, fun ℓ => by exfalso; have := ℓ.2; omega, hfZ⟩)
  -- Derive S_hi.card ≤ t_max + ∑ t, (R t).card from coverage
  have hcard : S_hi.card ≤ t_max + ∑ t : Fin (t_max + 1), (R t).card := by
    have hsub : S_hi ⊆ (Finset.univ.image a) ∪ (Finset.univ.biUnion R) := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
      rcases hL_cov x ((hL_mem x).mpr hx) with ⟨i, hi⟩ | ⟨t, ht'⟩
      · left; exact ⟨i, Finset.mem_univ i, hi⟩
      · right; exact ⟨t, Finset.mem_univ t, ht'⟩
    calc S_hi.card
        ≤ ((Finset.univ.image a) ∪ (Finset.univ.biUnion R)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.image a).card + (Finset.univ.biUnion R).card := Finset.card_union_le _ _
      _ ≤ Finset.univ.card + ∑ t : Fin (t_max + 1), (R t).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le
      _ = t_max + ∑ t : Fin (t_max + 1), (R t).card := by simp
  refine ⟨t_max, ht, a, R, ha, hR, hcard, ?_⟩
  intro t
  obtain ⟨hpr, hsl, hle⟩ := hinv t
  refine ⟨hpr, hsl, ?_⟩
  intro u hu
  have huS : u ∈ S_hi := hR t hu
  have h1 := hbase u huS
  have hsum : ∑ ℓ : Fin t.1, (H (a ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp t.2)⟩) - 1) ≤
      (t.1 : ℝ) * H u := by
    calc ∑ ℓ : Fin t.1, (H (a ⟨ℓ.1, Nat.lt_of_lt_of_le ℓ.2 (Nat.lt_succ_iff.mp t.2)⟩) - 1)
        ≤ ∑ _ℓ : Fin t.1, H u := by
          apply Finset.sum_le_sum
          intro ℓ _
          have := hle u hu ℓ
          linarith
      _ = (t.1 : ℝ) * H u := by simp
  have ht_le : (t.1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : t.1 + 1 ≤ N := by omega
    have hcast : (t.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hHu_nonneg : 0 ≤ H u := by linarith [hH u huS]
  nlinarith

end ToricUnitEquations.Proofs
